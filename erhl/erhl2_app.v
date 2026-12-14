(* -------------------------------------------------------------------- *)
(* Applications of erhl2 completeness (paper Section 5), with recursive  *)
(* procedures: pRHL characterisation (Thm 5.3), program equivalence      *)
(* (Cor 5.4), total variation (Cor 5.6), differential privacy (Cor 5.8). *)
(* -------------------------------------------------------------------- *)
From HB                 Require Import structures.
From mathcomp           Require Import boot order algebra.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.classical Require Import unstable.
From mathcomp.reals     Require Import reals constructive_ereal.
From mathcomp.analysis  Require Import esum ereal subpmf
  probability_measure random_variable.
From mathcomp.analysis  Require Import sequences exp.
From mathcomp           Require finmap.
From xhl                Require Import misc subpmf_ext.
From xhl.pwhile         Require Import notations inhabited mem pwhile psemantic passn range.
From xhl.prhl           Require Import prhl.
From xhl.ehl            Require Import ehl_stmt.
From xhl.erhl           Require Import erhl_mem erhl_stmt star erhl erhl_stmt2 erhl2.

Import GRing.Theory Order.Theory Num.Theory.

Local Open Scope syn_scope.
Local Open Scope mem_scope.
Local Open Scope sem_scope.
Local Open Scope subpmf_scope.

Local Open Scope ereal_dual_scope.

#[local] Open Scope order_scope.
#[local] Open Scope ring_scope.

(* -------------------------------------------------------------------- *)
Section erhl2_app.
Context {R : realType} {A B : codeType} {X Xg Y : eqType}
        {M : erhlMemType A B X Xg}.

Local Notation cmd     := (@cmd_ R A B X Xg M Y).
Local Notation rcond   := (@rcond R A B X Xg M).
Local Notation psi     := (@psi  R A B X Xg Y M).
Local Notation Distr T := R.-pmf T%type.
Local Notation rmem    := (rmem A B X Xg M).

Implicit Types (f g : rcond) (c d : cmd).

(* ==================================================================== *)
(* Distribution lemmas                                                   *)
(* ==================================================================== *)

Lemma ge0_ind (b : bool) : (0 <= (b%:R)%:E :> \bar R)%E.
Proof. by rewrite lee_fin ler0n. Qed.

Lemma ge0_kind (k : R) (b : bool) : 0 <= k -> (0 <= ((k * b%:R)%:E) :> \bar R)%E.
Proof. by move=> hk; rewrite lee_fin mulr_ge0 ?ler0n. Qed.

Lemma ge0_ind2 (b1 b2 : bool) : (0 <= ((b1%:R + b2%:R)%:E) :> \bar R)%E.
Proof. by rewrite lee_fin addr_ge0 ?ler0n. Qed.

Lemma supp_margin {T U : choiceType} (h : T -> U) (mu : Distr T) y :
  y \in supp (pmf_margin h mu) -> exists2 x, x \in supp mu & h x = y.
Proof.
move=> hy; apply: contrapT => hn; move: hy.
have h0 : \P_[mu] [pred x | h x \in pred1 y] = 0.
+ apply: pmf_prob_eq0 => x hx; rewrite !inE; apply/eqP => hxy.
  by apply: hn; exists x.
by rewrite mem_supp -(pmf_prob_pred1 (pmf_margin h mu) y) pmf_prob_margin h0 eqxx.
Qed.

Lemma dstar_full_margin (d : Distr M) :
  dweight d = 1 -> dstar d = pmf_margin Some d.
Proof.
move=> w; apply/subpmf_eqP => -[a|].
+ rewrite dstar_someE -[RHS]pmf_prob_pred1 pmf_prob_margin.
  rewrite -(pmf_prob_pred1 d a); apply: eq_pmf_prob => x.
  by rewrite !inE.
rewrite dstar_noneE w subrr -[RHS]pmf_prob_pred1 pmf_prob_margin.
by rewrite pmf_prob_eq0 // => x _; rewrite !inE.
Qed.

(* A star-coupling of full distributions is a coupling.                 *)
Lemma scoupling_coupling (D1 D2 : Distr M) nu (x1 x2 : M) :
  dweight D1 = 1 -> dweight D2 = 1 -> scoupling D1 D2 nu ->
  iscoupling D1 D2
    (pmf_margin (fun q : option M * option M => (odflt x1 q.1, odflt x2 q.2)) nu).
Proof.
move=> w1 w2 [h1 h2]; split; rewrite dmargin_comp.
+ rewrite (eq_dmargin (k' := odflt x1 \o fst)); first by move=> q.
  rewrite -dmargin_comp h1 (dstar_full_margin _ w1) dmargin_comp.
  by rewrite (eq_dmargin (k' := idfun)) ?dmargin_id.
rewrite (eq_dmargin (k' := odflt x2 \o snd)); first by move=> q.
rewrite -dmargin_comp h2 (dstar_full_margin _ w2) dmargin_comp.
by rewrite (eq_dmargin (k' := idfun)) ?dmargin_id.
Qed.

(* ==================================================================== *)
Section App.
Context (ps : psi).

(* -------------------------------------------------------------------- *)
(* Completeness for indicator posts [1_{Rl^c}], via [H_Strassen]       *)

Theorem erhl2_complete_rel cl (Rl : rel M) f c d :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  erhl_ ps f c d (fun m' : rmem => ((~~ Rl m'.1 m'.2)%:R)%:E) ->
  derivable ps cl f c d (fun m' : rmem => ((~~ Rl m'.1 m'.2)%:R)%:E).
Proof.
move=> hc hd hv; apply: H_Strassen => // P.
have h3 : forall m : rmem,
    (\E_(ssem_ ps c m.1) [fun a => ((P a)%:R)%:E]
     + \E_(ssem_ ps d m.2) [fun b => ((~~ rimage Rl P b)%:R)%:E] <= 1 + f m)%E.
+ move=> m; case: (erhl_strassenInv ps Rl f c d P hv m) => nu hnu hle.
  rewrite -(espe_full_sum _ _ _ _ _ (hc m.1 isT) (hd m.2 isT)
              (fun _ => ge0_ind _) (fun _ => ge0_ind _) hnu).
  apply: (le_trans _ hle); apply: expectation_le => -[[a|] [b|]];
    rewrite /rstar /= ?EFinD; exact: lexx.
apply: (H_Weaken ps _ _ _ _
          (fun m' : rmem => (((P m'.1)%:R)%:E + ((~~ rimage Rl P m'.2)%:R)%:E)%E)
          _ _ (fun m' => ge0_ind2 _ _)
          (erhl2_complete_sum ps rcl2_empty c d _ _ _ hc hd
             (fun _ => ge0_ind _) (fun _ => ge0_ind _) h3)) => m.
+ exact: lexx.
by rewrite EFinD; exact: lexx.
Qed.

(* -------------------------------------------------------------------- *)
(* Converse of the semantic embedding of pRHL (paper Lemma 5.2)         *)

Lemma erhl_prhl (P Q : pred rmem) c d :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  erhl_ ps (fun m => ((~~ P m)%:R)%:E) c d (fun m' => ((~~ Q m')%:R)%:E) ->
  prhl_ ps ps P c d Q.
Proof.
move=> hc hd hv m hP; case: (hv m) => nu hnu hle.
have w1 := hc m.1 isT; have w2 := hd m.2 isT.
exists (pmf_margin (fun q : option M * option M => (odflt m.1 q.1, odflt m.2 q.2)) nu).
+ exact: scoupling_coupling.
pose T : pred (option M * option M) :=
  [pred q | if q is (Some a, Some b) then ~~ Q (a, b) else false].
have hT : \E_(nu) [rstar (fun m' : rmem => ((~~ Q m')%:R)%:E)] = (\P_[nu] T)%:E.
+ rewrite -(expectation_pmf_prob nu T); apply: expectation_eq.
  by case=> [[a|] [b|]]; rewrite /rstar.
have hT0 : \P_[nu] T <= 0.
+ by rewrite -lee_fin -hT; move: hle; rewrite hP; exact: id.
move=> y /supp_margin [q hq <-].
have := scoupling_full_supp _ _ _ w1 w2 hnu q hq.
case: q hq => -[a|] [b|] hq //= _.
case/boolP: (Q (a, b)) => // hnQ; exfalso.
have hle0 : nu (Some a, Some b) <= 0.
+ apply: le_trans hT0; rewrite -(pmf_prob_pred1 nu (Some a, Some b)).
  by apply: subset_pmf_prob => q; rewrite !inE => /eqP ->.
by move: hq; rewrite mem_supp eq_le hle0 subpmf_ge0.
Qed.

(* -------------------------------------------------------------------- *)
(* Paper Thm 5.3: characterisation of pRHL judgments                    *)

Theorem thm_5_3 (P Q : pred rmem) c d :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  prhl_ ps ps P c d Q <->
  derivable ps rcl2_empty (fun m => ((~~ P m)%:R)%:E) c d
    (fun m' => ((~~ Q m')%:R)%:E).
Proof.
move=> hc hd; split=> h.
+ have hv := prhl_erhl ps P Q c d h.
  have hv' : erhl_ ps (fun m => ((~~ P m)%:R)%:E) c d
               (fun m' : rmem => ((~~ (fun a b => Q (a, b)) m'.1 m'.2)%:R)%:E).
  - by apply: (erhl_post_le _ _ _ _ _ _ hv) => -[a b]; exact: lexx.
  apply: (H_Weaken ps _ _ _ _ _ _ _ (fun m' => ge0_ind _)
            (erhl2_complete_rel rcl2_empty (fun a b => Q (a, b)) _ _ _ hc hd hv'))
    => m.
  + exact: lexx.
  by case: m => a b; exact: lexx.
apply: erhl_prhl => //.
exact: (erhl2_sound0 ps _ _ _ _ (fun m' => ge0_ind _) h).
Qed.

(* -------------------------------------------------------------------- *)
(* Thm 4.7 as a single equivalence (derivable <-> pointwise bound)      *)

Lemma thm_4_7_iff c d f (psi chi : M -> \bar R) :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  (forall a, (0 <= psi a)%E) -> (forall b, (0 <= chi b)%E) ->
  derivable ps rcl2_empty f c d (fun m' : rmem => (psi m'.1 + chi m'.2)%E) <->
  (forall m : rmem,
     (\E_(ssem_ ps c m.1) [psi] + \E_(ssem_ ps d m.2) [chi] <= f m)%E).
Proof.
move=> hc hd hp hq; have [h12 h23] := thm_4_7 ps c d f psi chi hc hd hp hq.
exact: (iff_trans h12 h23).
Qed.

Lemma full_le_eq (D1 D2 : Distr M) :
  dweight D1 = 1 -> dweight D2 = 1 -> (forall a, D1 a <= D2 a) -> D1 = D2.
Proof.
move=> w1 w2 hle; apply/subpmf_eqP => a; apply/eqP; rewrite eq_le hle /=.
have hC : \P_[D1] (predC (pred1 a)) <= \P_[D2] (predC (pred1 a)).
+ by apply: le_pmf_prob => x _ _; exact: hle.
by move: hC; rewrite !pmf_prob_predC w1 w2 !pmf_prob_pred1 lerD2l lerN2.
Qed.

Lemma expectation_scale_ind (D : Distr M) (k : R) (E : pred M) :
  0 <= k -> \E_(D) [fun y => (k * (E y)%:R)%:E] = (k * \P_[D] E)%:E.
Proof.
move=> hk; rewrite expectation_pmfE.
under eq_esum do rewrite EFinM -muleA.
rewrite esumZ; first by move=> y _; rewrite mule_ge0 // lee_fin ?ler0n ?subpmf_ge0.
by rewrite -expectation_pmfE expectation_pmf_prob EFinM.
Qed.

Local Notation rlift := (@ehl_stmt.lift R A B _ _ rmem).

(* -------------------------------------------------------------------- *)
(* Paper Cor 5.4: program equivalence                                    *)

Theorem cor_5_4 (P : pred rmem) c d :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  (forall a : M,
     derivable ps rcl2_empty (rlift P (fun _ => 1%:E)) c d
       (fun m' : rmem => (((m'.1 == a)%:R)%:E + ((m'.2 != a)%:R)%:E)%E))
  <-> (forall m : rmem, P m -> ssem_ ps c m.1 = ssem_ ps d m.2).
Proof.
move=> hc hd.
have key a := thm_4_7_iff c d (rlift P (fun _ => 1%:E))
  (fun x => ((x == a)%:R)%:E) (fun y => ((y != a)%:R)%:E)
  hc hd (fun _ => ge0_ind _) (fun _ => ge0_ind _).
have hexp : forall (D : Distr M) a, dweight D = 1 ->
    \E_(D) [fun x => ((x == a)%:R)%:E] = (D a)%:E /\
    \E_(D) [fun y => ((y != a)%:R)%:E] = (1 - D a)%:E.
+ move=> D a w; split.
  - by rewrite (expectation_pmf_prob D (pred1 a)) pmf_prob_pred1.
  by rewrite (expectation_pmf_prob D (predC (pred1 a))) pmf_prob_predC w pmf_prob_pred1.
split=> h.
- move=> m hP; apply: full_le_eq (hc m.1 isT) (hd m.2 isT) _ => a.
  have := iffLR (key a) (h a) m; rewrite /ehl_stmt.lift hP /=.
  have [-> _] := hexp _ a (hc m.1 isT); have [_ ->] := hexp _ a (hd m.2 isT).
  by rewrite -EFinD lee_fin addrCA gerDl subr_le0.
move=> a; apply/(key a) => m; rewrite /ehl_stmt.lift.
case hP: (P m); last exact: leey.
rewrite (h m hP).
have [-> _] := hexp _ a (hd m.2 isT); have [_ ->] := hexp _ a (hd m.2 isT).
by rewrite -EFinD lee_fin addrCA subrr addr0 lexx.
Qed.

(* -------------------------------------------------------------------- *)
(* Paper Cor 5.6: total variation distance                              *)

(* For full distributions, [sup_E (d1 E - d2 E)] is the total variation. *)
Definition tvd (d1 d2 : Distr M) : \bar R :=
  ereal_sup [set x : \bar R | exists E : pred M, x = (\P_[d1] E - \P_[d2] E)%:E].

Lemma rimage_eq (D : Distr M) (p : pred M) :
  \P_[D] (rimage (fun a b : M => a == b) p) = \P_[D] p.
Proof.
apply: eq_pmf_prob => b; rewrite !inE.
by apply/asboolP/idP => [[a /andP[ha /eqP <-]] //|hb]; exists b; rewrite eqxx andbT.
Qed.

Lemma espe_ind_sum (D1 D2 : Distr M) nu (E1 E2 : pred M) :
  dweight D1 = 1 -> dweight D2 = 1 -> scoupling D1 D2 nu ->
  \E_(nu) [rstar (fun m' : rmem => ((E1 m'.1)%:R + (E2 m'.2)%:R)%:E)]
  = (\P_[D1] E1 + \P_[D2] E2)%:E.
Proof.
move=> w1 w2 hnu; rewrite EFinD -!expectation_pmf_prob.
rewrite -(espe_full_sum _ _ _ _ _ w1 w2 (fun _ => ge0_ind _) (fun _ => ge0_ind _) hnu).
by apply: expectation_eq => -[[a|] [b|]]; rewrite /rstar //= EFinD.
Qed.

Lemma erhl_tvd (P : pred rmem) (phi : rcond) c d :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  erhl_ ps (rlift P phi) c d (fun m' : rmem => ((m'.1 != m'.2)%:R)%:E) <->
  (forall m : rmem, P m -> (tvd (ssem_ ps c m.1) (ssem_ ps d m.2) <= phi m)%E).
Proof.
move=> hc hd; split=> [hv m hP|h m].
- (* easy direction of the fundamental lemma of couplings *)
  have w1 := hc m.1 isT; have w2 := hd m.2 isT.
  apply: ge_ereal_sup => _ [E ->].
  case: (erhl_strassenInv ps (fun a b => a == b) _ c d E hv m) => nu hnu hle.
  rewrite (espe_ind_sum _ _ _ E (predC (rimage (fun a b : M => a == b) E))
             w1 w2 hnu) /ehl_stmt.lift hP in hle.
  have e2 : \P_[ssem_ ps d m.2] (predC (rimage (fun a b : M => a == b) E))
          = 1 - \P_[ssem_ ps d m.2] E.
  + by rewrite pmf_prob_predC w2 rimage_eq.
  by move: hle; rewrite e2 addrCA EFinD leeD2lE.
(* hard direction: Strassen's theorem with deficiency *)
rewrite /ehl_stmt.lift; case hP: (P m); last first.
+ have [nu hnu] := exists_scoupling (ssem_ ps c m.1) (ssem_ ps d m.2).
  by exists nu => //; exact: leey.
have w1 := hc m.1 isT; have w2 := hd m.2 isT.
have hsup : forall E : pred M,
    ((\P_[ssem_ ps c m.1] E - \P_[ssem_ ps d m.2] E)%:E <= phi m)%E.
+ by move=> E; apply: le_trans (h m hP); apply: ereal_sup_ubound; exists E.
have hf0 : (0 <= phi m)%E.
+ by have := hsup pred0; rewrite !pmf_prob_pred0 subrr.
case: (eqVneq (phi m) (+oo)%E) => [hoo|hnoo].
+ have [nu hnu] := exists_scoupling (ssem_ ps c m.1) (ssem_ ps d m.2).
  by exists nu => //; rewrite hoo leey.
have [delta hdE] : exists delta : R, phi m = delta%:E.
+ by exists (fine (phi m)); rewrite fineK // ge0_fin_numE // ltey.
have hd0 : 0 <= delta by rewrite -lee_fin -hdE.
rewrite hdE; apply: strassen_deficiency => // p.
by rewrite rimage_eq -lerBlDl -lee_fin -hdE; exact: hsup.
Qed.

Theorem cor_5_6 (P : pred rmem) (phi : rcond) c d :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  derivable ps rcl2_empty (rlift P phi) c d
    (fun m' : rmem => ((m'.1 != m'.2)%:R)%:E) <->
  (forall m : rmem, P m -> (tvd (ssem_ ps c m.1) (ssem_ ps d m.2) <= phi m)%E).
Proof.
move=> hc hd; split=> h.
- apply/(erhl_tvd P phi c d hc hd).
  exact: (erhl2_sound0 ps _ _ _ _ (fun m' => ge0_ind _) h).
apply: (erhl2_complete_rel rcl2_empty (fun a b => a == b) _ _ _ hc hd).
exact/(erhl_tvd P phi c d hc hd).
Qed.

(* -------------------------------------------------------------------- *)
(* Paper Cor 5.8: differential privacy                                   *)

Definition dp (eps delta : R) (P : pred rmem) c :=
  forall m : rmem, P m -> forall E : pred M,
    \P_[ssem_ ps c m.1] E <= expR eps * \P_[ssem_ ps c m.2] E + delta.

Theorem cor_5_8 (eps delta : R) (P : pred rmem) c :
  lossless_ps ps predT c ->
  (forall E : pred M,
     derivable ps rcl2_empty (rlift P (fun _ => (delta + expR eps)%:E)) c c
       (fun m' : rmem => (((E m'.1)%:R)%:E + (expR eps * (~~ E m'.2)%:R)%:E)%E))
  <-> dp eps delta P c.
Proof.
move=> hc.
have he : 0 <= expR eps by exact: expR_ge0.
have key (E : pred M) := thm_4_7_iff c c (rlift P (fun _ => (delta + expR eps)%:E))
  (fun x => ((E x)%:R)%:E) (fun y => (expR eps * (~~ E y)%:R)%:E)
  hc hc (fun _ => ge0_ind _)
  (fun _ => ge0_kind _ _ he).
have hexp : forall (m : rmem) (E : pred M),
    (\E_(ssem_ ps c m.1) [fun x => ((E x)%:R)%:E]
     + \E_(ssem_ ps c m.2) [fun y => (expR eps * (~~ E y)%:R)%:E])%E
    = (\P_[ssem_ ps c m.1] E + (expR eps - expR eps * \P_[ssem_ ps c m.2] E))%:E.
+ move=> m E; rewrite expectation_pmf_prob.
  rewrite (expectation_scale_ind _ _ (predC E) he) pmf_prob_predC (hc m.2 isT).
  by rewrite mulrBr mulr1 EFinD.
have arith : forall a b e d : R, (a + (e - b) <= d + e) = (a <= b + d).
+ by move=> a b e d; rewrite addrCA [d + e]addrC lerD2l lerBlDl.
split=> h.
- move=> m hP E; have := iffLR (key E) (h E) m.
  by rewrite /ehl_stmt.lift hP /= hexp lee_fin arith.
move=> E; apply/(key E) => m; rewrite /ehl_stmt.lift.
case hP: (P m); last exact: leey.
by rewrite hexp lee_fin arith; exact: h.
Qed.

End App.

End erhl2_app.
