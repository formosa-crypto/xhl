(* -------------------------------------------------------------------- *)
From Stdlib             Require Import Setoid Morphisms.
From mathcomp           Require Import boot order algebra.
From mathcomp.reals     Require Import reals.
From mathcomp.classical Require Import boolp.
From mathcomp.classical Require Import unstable.
From mathcomp.analysis  Require Import subpmf.
From xhl.pwhile         Require Import notations inhabited mem pwhile psemantic
  passn range.
From xhl                Require Import misc.

Set   Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Import GRing.Theory Num.Theory Order.Theory.

Local Open Scope ring_scope.
Local Open Scope syn_scope.
Local Open Scope sem_scope.
Local Open Scope mem_scope.
Local Open Scope subpmf_scope.

(* -------------------------------------------------------------------- *)
Section Couplings.
Context {R : realType}.

Local Notation Distr T := R.-pmf T%type.

Context {A B : choiceType} (μ1 : Distr A) (μ2 : Distr B).

Definition iscoupling (ν : Distr (A * B)) :=
  pmf1 ν = μ1 /\ pmf2 ν = μ2.
End Couplings.

(* -------------------------------------------------------------------- *)
Section CouplingsTheory.
Context {R : realType}.

Local Notation Distr T := R.-pmf T%type.

Context {A B C D : choiceType}.

Lemma iscoupling_eq (μ1 μ2 μ1' μ2' : Distr _) (ν : Distr (A * B)) :
  μ1 =1 μ1' -> μ2 =1 μ2' -> iscoupling μ1 μ2 ν -> iscoupling μ1' μ2' ν.
Proof.  by do 2! move=> /subpmf_eqP->. Qed.

Lemma iscoupling_prod (μ : Distr (A * B)) :
  iscoupling (pmf1 μ) (pmf2 μ) μ.
Proof. by []. Qed.

Lemma iscoupling_dnull : @iscoupling R A B pmf_zero pmf_zero pmf_zero.
Proof. by split; rewrite /pmf_margin dlet_null. Qed.

Lemma iscoupling_dunit a b :
  @iscoupling R A B (pmf_ret a) (pmf_ret b) (pmf_ret (a, b)).
Proof. by split; rewrite /pmf_margin dlet_unit. Qed.

Lemma iscoupling_swap (μ1 μ2 : Distr A) (ν : Distr (A * A)) :
  iscoupling μ1 μ2 ν -> iscoupling μ2 μ1 (pmf_swap ν).
Proof.
case=> <- <-; split; apply/subpmf_eqP => m;
by rewrite (pmf1_swap, pmf2_swap).
Qed.

Lemma iscoupling_dlet
  (μ1 μ2 : Distr _) (ν : Distr (A * B))
  (θ1 θ2 : _ -> Distr _) (ν' : _ -> Distr (C * D)) :

     iscoupling μ1 μ2 ν
  -> (forall x, x \in supp ν ->
        iscoupling (θ1 x.1) (θ2 x.2) (ν' x))
  -> iscoupling
       (\bind_(x <- μ1) (θ1 x))
       (\bind_(x <- μ2) (θ2 x))
       (\bind_(x <- ν ) (ν' x)).
Proof.
move=> [eq1 eq2] hC; split; rewrite !dmargin_dlet; subst μ1 μ2.
+ by rewrite dlet_dmargin; apply/eq_in_dlet => // x /hC [<- _].
+ by rewrite dlet_dmargin; apply/eq_in_dlet => // x /hC [_ <-].
Qed.

Lemma iscoupling_dlim
  (μ1 μ2 : nat -> Distr _) (ν : nat -> Distr (A * B)) :

     (forall n, iscoupling (μ1 n) (μ2 n) (ν n))
  -> (forall n m, (n <= m)%N -> ν n <=1 ν m)
  -> iscoupling (\lim_(n) μ1 n) (\lim_(n) μ2 n) (\lim_(n) ν n).
Proof.
move=> hC mono; rewrite /iscoupling !/pmf_margin !dlet_lim.
+ by move => ????; exact: mono.
+ by move => ????; exact: mono.
by split; apply/eq_dlim => n; case: (hC n).
Qed.
End CouplingsTheory.

(* -------------------------------------------------------------------- *)
Section prhl.
Context {Rl : realType} {A B : codeType} {X Xg Y : eqType}
        {M : memType A B X Xg}.

Local Notation Distr T := Rl.-pmf T%type.
Local Notation rmem  := (rmem A B X Xg M).
Local Notation vars  := (vars_ X).
Local Notation expr  := (@expr_ A B X Xg M).
Local Notation dexpr T := (expr (Distr T)).
Local Notation cmd   := (@cmd_ Rl A B X Xg M Y).
Local Notation assn  := (pred M).
Local Notation rassn := (pred rmem).

Implicit Types P Q S I : rassn.
Implicit Types c       : cmd.

Definition psi := Y -> (@cmd_ Rl A B X Xg M Y).

Definition prhl_  (ps: psi) P c1 c2 Q  :=
  forall m : rmem, P m ->
    exists2 ν,
        iscoupling (ssem_ ps c1 m.1) (ssem_ ps c2 m.2) ν
      & range Q ν.

Section Logic.

Inductive derivable : pred rmem -> cmd -> cmd -> pred rmem -> Prop :=
| H_Skip : forall P, derivable P skip skip P
| H_abort P c1 c2 Q : derivable P abort abort Q
| H_case P Pa c1 c2 Q :
     derivable (P /\   Pa)%A c1 c2 Q
  -> derivable (P /\ ~ Pa)%A c1 c2 Q
  -> derivable P c1 c2 Q
| H_swap P c1 c2 Q :
  derivable (pswap P) c2 c1 (pswap Q) -> derivable P c1 c2 Q
| H_conseq P P' c1 c2 Q Q' :
     (forall m, P' m -> P  m)
  -> (forall m, Q  m -> Q' m)
  -> derivable P  c1 c2 Q
  -> derivable P' c1 c2 Q'
| H_assignL {t : A} (x : vars t) (e : expr t) Q :
  derivable [pred m : rmem | Q m.[~1 x <- `[{ e }] m.1]] (x <<- e) skip Q
| H_rndL {t : A} P (x : vars t) (d : dexpr t) Q :
     P =1 [pred m : rmem
       |  dweight (`[{ d }] m.1) == 1
       & `[< range [pred v | Q m.[~1 x <- v]] (`[{ d }] m.1) >]]
     -> derivable P (x <$- d) skip Q
| H_if P e1 e2 c1 c'1 c2 c'2 Q :
     derivable (P /\ `[{    e1#'1 &&    e2#'2 }])%A c1  c2  Q
  -> derivable (P /\ `[{ ~~ e1#'1 && ~~ e2#'2 }])%A c'1 c'2 Q
  -> derivable (P /\ `[{ e1#'1 =b e2#'2 }])%A
       (If e1 then c1 else c'1)
       (If e2 then c2 else c'2)
       Q
| H_ifL P e c1 c2 c Q :
     derivable (P /\ `[{    e#'1 }])%A c1 c Q
  -> derivable (P /\ `[{ ~~ e#'1 }])%A c2 c Q
  -> derivable P (If e then c1 else c2) c Q
| H_seq R P c1 c1' c2 c2' Q :
     derivable P c1  c2  R
  -> derivable R c1' c2' Q
  -> derivable P (c1 ;; c1') (c2 ;; c2') Q
| H_while I e1 e2 c1 c2 :
     (forall m : rmem, I m -> `[{ e1#'1 =b e2#'2 }] m)
  -> (derivable (I /\ `[{ e1#'1 && e2#'2 }])%A c1 c2 I)
  ->  derivable
    I
      (While e1 Do c1)
      (While e2 Do c2)
    (I /\ `[{ ~~ e1#'1}] /\ `[{ ~~ e2#'2 }])%A.

Scheme derivable_min := Minimality for derivable Sort Prop.

End Logic.

Section Sound.
Section Rules.
Context {ps: psi}.

Notation prhl   := (prhl_ ps).

(* -------------------------------------------------------------------- *)
Lemma prhlw P c1 c2 Q m :
  prhl P c1 c2 Q -> P m ->
    { ν | iscoupling (ssem_ ps c1 m.1) (ssem_ ps c2 m.2) ν & range Q ν }.
Proof. move=> h Pm.
have: exists ν, iscoupling (ssem_ ps c1 m.1) (ssem_ ps c2 m.2) ν /\ range Q ν.
+ by case: (h _ Pm) => ν h1 h2; exists ν; split.
by case/cid=> ν [h1 h2]; exists ν.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_sem P c1 c2 c'1 c'2 Q :
     (forall m, P m -> ssem_ ps c1 m.1 = ssem_ ps c'1 m.1)
  -> (forall m, P m -> ssem_ ps c2 m.2 = ssem_ ps c'2 m.2)
  -> prhl P c1  c2  Q
  -> prhl P c'1 c'2 Q.
Proof.
move=> eq1 eq2 h m Pm; case: (h _ Pm) => [ν hC hR].
by exists ν => //; rewrite -!(eq1, eq2).
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_conseq P P' c1 c2 Q Q' :
     (forall m, P' m -> P  m)
  -> (forall m, Q  m -> Q' m)
  -> prhl P  c1 c2 Q
  -> prhl P' c1 c2 Q'.
Proof.
move=> hP hQ h m /hP /h [ν hC hR]; exists ν => //.
by apply/range_weaken/hQ: hR.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_swap P c1 c2 Q :
  prhl P c2 c1 Q <-> prhl (pswap P) c1 c2 (pswap Q).
Proof.
move: P Q c1 c2 => [:hG] P Q c1 c2; split; last first.
+ move: P Q c1 c2; abstract: hG => P Q c1 c2 h -[m1 m2] Pm.
  case: (h (m2, m1))=> //= ν [hC1 hC2] hR; exists (pmf_swap ν) => /=.
  * by apply/iscoupling_swap.
  * by move/range_pswap: hR; apply/range_weaken; case.
+ by move=> h; apply/hG; apply/prhl_conseq: h; case.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_lepr P c1 c2 (E1 E2 : assn) m:
     P m
  -> prhl P c1 c2 [pred m | E1 m.1 ==> E2 m.2]
  -> \P_[ssem_ ps c1 m.1] E1 <= \P_[ssem_ ps c2 m.2] E2.
Proof.
case: m => /= m1 m2 Pm h; case/h: Pm => {h} /= ν [<- <-] h.
by rewrite !pmf_prob_margin le_mem_pmf_prob //= => m /h /implyP.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_eqpr P c1 c2 (E1 E2 : assn) m:
     P m
  -> prhl P c1 c2 [pred m | E1 m.1 == E2 m.2]
  -> \P_[ssem_ ps c1 m.1] E1 = \P_[ssem_ ps c2 m.2] E2.
Proof.
case: m => [m1 m2] Pm h; rewrite (rwP eqP) eq_le (@prhl_lepr P) //=.
+ apply/prhl_conseq: h => // {m1 m2 Pm} -[m1 m2] /=.
  by move/eqP=> ->; apply/implyP.
apply/(prhl_lepr (P := pswap P) (m := (m2, m1))) => //.
move/prhl_swap: h; apply/prhl_conseq=> // {m1 m2 Pm} -[m1 m2] /=.
by move/eqP=> ->; apply/implyP.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_exfalso c1 c2 Q : prhl pred0 c1 c2 Q.
Proof. by []. Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_abort P c1 c2 Q : prhl P abort abort Q.
Proof.
move=> m _; exists pmf_zero; last by apply/range_dnull.
by rewrite !ssemE; split; rewrite /pmf_margin dlet_null.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_case P Pa c1 c2 Q :
     prhl (P /\   Pa)%A c1 c2 Q
  -> prhl (P /\ ~ Pa)%A c1 c2 Q
  -> prhl P c1 c2 Q.
Proof.
move=> hA hNA m Pm; case/boolP: (Pa m) => [Am | NAm].
+ by apply/hA; rewrite -(rwP andP).
+ by apply/hNA; rewrite -(rwP andP).
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_skip P : prhl P skip skip P.
Proof.
move=> m Pm; exists (pmf_ret m); last by apply/range_dunit.
by rewrite !ssemE -!dmargin_dunit; apply/iscoupling_prod.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_assignL {t : A} (x : vars t) (e : expr t) Q :
  prhl [pred m : rmem | Q m.[~1 x <- `[{ e }] m.1]] (x <<- e) skip Q.
Proof.
move=> m /= Qmxe; exists (pmf_ret (m.[~1 x <- `[{ e }] m.1])); last first.
+ by apply/range_dunit.
rewrite !ssemE; apply/(iscoupling_eq _ _ (iscoupling_prod _)).
+ by apply/subpmf_eqP; rewrite dmargin_dunit -/(mselect '1 _) mselect_mset.
+ by apply/subpmf_eqP; rewrite dmargin_dunit -/(mselect '2 _) mselect_mset.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_rndL {t : A} P (x : vars t) (d : dexpr t) Q :
     P =1 [pred m : rmem
       |  dweight (`[{ d }] m.1) == 1
       & `[< range [pred v | Q m.[~1 x <- v]] (`[{ d }] m.1) >]]
  -> prhl P (x <$- d) skip Q.
Proof.
move=> PE -[m1 m2] /=; rewrite {}PE => /andP[/= /eqP wgt1] /asboolP hrg.
rewrite !ssemE; set μ := `[{ d }] m1.
pose ν := \bind_(v <- μ) pmf_ret (m1.[x <- v], m2); exists ν.
+ apply/(iscoupling_eq _ _ (iscoupling_prod _)).
  * apply/subpmf_eqP; rewrite dmargin_dlet; apply/eq_in_dlet=> //=.
    by move=> v _; rewrite dmargin_dunit.
  * move=> m; rewrite pmf_margin_bind -[RHS]mul1r -wgt1 -pmf_bindC.
    apply/subpmf_eqP: m; apply/eq_in_dlet => // v _.
    by rewrite dmargin_dunit.
+ case=> m'1 m'2 /supp_pmf_bind[v vμ]; rewrite pmf_retE.
  rewrite pnatr_eq0 eqb0 negbK; case/eqP=> <- <-.
  by move/(_ v vμ): hrg => /= {vμ}; case: {ν} x v.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_if P e1 e2 c1 c'1 c2 c'2 Q :
     prhl (P /\ `[{    e1#'1 &&    e2#'2 }])%A c1  c2  Q
  -> prhl (P /\ `[{ ~~ e1#'1 && ~~ e2#'2 }])%A c'1 c'2 Q
  -> prhl (P /\ `[{ e1#'1 =b e2#'2 }])%A
       (If e1 then c1 else c'1)
       (If e2 then c2 else c'2)
     Q.
Proof.
move=> h1 h2 m /andP[/= Pm /eqP]; rewrite !ssemE => eqe.
rewrite -eqe; case: ifPn => hc.
+ by apply/h1 => /=; rewrite Pm !ssemE -eqe hc.
+ by apply/h2 => /=; rewrite Pm !ssemE -eqe hc.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_ifL P e c1 c2 c Q :
     prhl (P /\ `[{    e#'1 }])%A c1 c Q
  -> prhl (P /\ `[{ ~~ e#'1 }])%A c2 c Q
  -> prhl P (If e then c1 else c2) c Q.
Proof.
move=> h1 h2 m Pm; rewrite !ssemE; case: ifPn => he.
+ by apply/h1 => /=; rewrite ssemE Pm.
+ by apply/h2 => /=; rewrite ssemE Pm.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_seq R P c1 c1' c2 c2' Q :
     prhl P c1  c2  R
  -> prhl R c1' c2' Q
  -> prhl P (c1 ;; c1') (c2 ;; c2') Q.
Proof.
move=> h1 h2 m Pm; case: (h1 _ Pm) => ν hC hR.
pose ν' m :=
  if @idP (m \in supp ν) is ReflectT Rm then
    tag (prhlw h2 (hR _ Rm))
  else pmf_zero.
exists (\bind_(m <- ν) ν' m); last first.
+ apply/(range_dlet hR) => m' Rm'; rewrite /ν'.
  case: {-}_ / idP; first by move=> p; case: prhlw.
  by move=> _ x /mem_suppP; rewrite pmf_zeroE.
rewrite !ssemE; apply/iscoupling_dlet => //.
move=> m' hm'; rewrite /ν'; case: {-}_ / idP => //.
by move=> p; case: prhlw.
Qed.

(* -------------------------------------------------------------------- *)
Lemma prhl_while I e1 e2 c1 c2 :
     (forall m : rmem, I m -> `[{ e1#'1 =b e2#'2 }] m)
  -> (prhl (I /\ `[{ e1#'1 && e2#'2 }])%A c1 c2 I)
  ->  prhl
    I
      (While e1 Do c1)
      (While e2 Do c2)
    (I /\ `[{ ~~ e1#'1}] /\ `[{ ~~ e2#'2 }])%A.
Proof. set J := (I /\ _)%A => hs h.
pose ν1 m := if @idP (J m) is ReflectT Rm then tag (prhlw h Rm) else pmf_ret m.
pose νn := fix νn n m {struct n} :=
  if n is n.+1 then \bind_(m' <- νn n m) ν1 m' else pmf_ret m.
pose νe n m := \bind_(m' <- νn n m) if esem e1 m'.1 then pmf_zero else pmf_ret m'.
move=> m Im; pose ν n := νe n m.
have rg_νn: forall n, range I (νn n m).
+ elim=> [|n ih] /=; first by apply/range_dunit.
  apply/(range_dlet ih) => {Im ν ih} m Im; rewrite /ν1.
  case: {-}_ / idP; first by move=> p; case: prhlw.
  by move=> _; apply/range_dunit.
have mono_ν n : ν n <=1 ν n.+1.
+ move=> m'; rewrite /ν /νe /νn pmf_bind_pmf_bind. rewrite  -/(νn _ _).
  apply/supp_le_pmf_bind2; first by [].
  move => {}m' Im' m''.
  case: ifPn => [he1|hNe1]; first by apply/lef_pmf_zero.
  rewrite pmf_retE; case: eqP => [<-|_]; last by apply/subpmf_ge0.
  have /subpmf_eqP ->: ν1 m' =1 pmf_ret m'.
  * rewrite /ν1; case: {-}_ / idP => // p; move: {-}p.
    by rewrite /J /= ssemE (negbTE hNe1) andbF.
  by rewrite dlet_unit (negbTE hNe1) pmf_retE eqxx.
exists (pmf_lim ν).
+ rewrite !ssemE;
    rewrite -(iffLR (subpmf_eqP _ _) (pmf_lim_bump (fun _ => _ m.1)));
    rewrite -(iffLR (subpmf_eqP _ _) (pmf_lim_bump (fun _ => _ m.2))).
  apply/iscoupling_dlim => [n|n k le_nk]; last first.
  * move=> m'; rewrite -[k](subnK le_nk); elim: (_ - _)%N => //.
     by  move=> n' ihn'; rewrite addSn; apply/(le_trans ihn'); exact: mono_ν.
  rewrite !whilen_iterc !ssemE; apply/iscoupling_dlet => /=; last first.
  * move=> m' Im'; rewrite !ssemE; move/rg_νn/hs: Im'.
    rewrite !ssemE => /eqP <-; case: ifPn => _.
    - by apply/iscoupling_dnull.
    - by case: m' => a b; apply/iscoupling_dunit.
  elim: n => [|n ihn]; rewrite !(iterc0, itercSr) !ssemE.
  * by case: {+}m => a b; apply/iscoupling_dunit.
  apply/iscoupling_dlet => //= m' /rg_νn Im'; move/hs: (Im').
  rewrite !ssemE => /eqP eqe; rewrite -eqe /ν1.
  case: {-}_ / idP => /= [p|]; first case/and3P: {+}p.
  * by rewrite !ssemE => _ -> _; case: prhlw.
  rewrite !ssemE -eqe Im' /= andbb => /negP/negbTE => ->/=.
  by case: {+}m' => a b; apply/iscoupling_dunit.
+ apply/range_dlim => n; apply/(range_dlet (rg_νn n)) => m' Im'.
  case: ifPn => [he1|hNe1]; first by apply/range_dnull.
  apply/range_dunit=> /=; rewrite Im' /= !ssemE.
  by move: (hs _ Im'); rewrite !ssemE => /eqP <-; rewrite hNe1.
Qed.
End Rules.

Hint Resolve prhl_skip             : prhl.
Hint Resolve prhl_abort            : prhl.
Hint Resolve prhl_case             : prhl.
Hint Resolve prhl_swap             : prhl.
Hint Resolve prhl_conseq           : prhl.
Hint Resolve prhl_assignL          : prhl.
Hint Resolve prhl_rndL             : prhl.
Hint Resolve prhl_if               : prhl.
Hint Resolve prhl_ifL              : prhl.
Hint Resolve prhl_seq              : prhl.
Hint Resolve prhl_while            : prhl.

Lemma soundness :
  (forall ps P c1 c2 Q,
      derivable P c1 c2 Q ->
       prhl_ ps P c1 c2 Q).
Proof.
intros ps.
apply: derivable_min.
+ eauto 2 with prhl.
+ eauto 2 with prhl.
+ eauto 2 with prhl.
+ intros ??????;  apply prhl_swap; auto.
+ eauto 2 with prhl.
+ eauto 2 with prhl.
+ eauto 2 with prhl.
+ eauto 2 with prhl.
+ eauto 2 with prhl.
+ eauto 2 with prhl.
+ eauto 2 with prhl.
Qed.

End Sound.
End prhl.
