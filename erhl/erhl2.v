(* -------------------------------------------------------------------- *)
(* erhl2: eRHL with mass-observing contracts (relational analogue of     *)
(* ehl/ehl2.v).  Soundness is proved per unfolding level of recursive    *)
(* procedures; the rule lemmas of erhl.v are reused at the truncated     *)
(* environments [k_inliner_ps1 n ps].                                    *)
(* -------------------------------------------------------------------- *)
From HB                 Require Import structures.
From mathcomp           Require Import boot order algebra.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.classical Require Import unstable.
From mathcomp.reals     Require Import reals constructive_ereal.
From mathcomp.analysis  Require Import esum ereal subpmf
  probability_measure random_variable.
From mathcomp           Require finmap.
From xhl                Require Import misc subpmf_ext.
From xhl.pwhile         Require Import notations inhabited mem pwhile psemantic passn range.
From xhl.prhl           Require Import prhl.
From xhl.ehl            Require Import ehl_stmt.
From xhl.ehl            Require ehl.
From xhl.hl             Require hl.
From xhl.erhl          Require Import erhl_mem erhl_stmt star erhl erhl_stmt2.

Import GRing.Theory Order.Theory Num.Theory.

Local Open Scope syn_scope.
Local Open Scope mem_scope.
Local Open Scope sem_scope.
Local Open Scope subpmf_scope.

Local Open Scope ereal_dual_scope.

#[local] Open Scope order_scope.
#[local] Open Scope ring_scope.

(* -------------------------------------------------------------------- *)
Section erhl2.
Context {R : realType} {A B : codeType} {X Xg Y : eqType}
        {M : erhlMemType A B X Xg}.

Local Notation cmd     := (@cmd_ R A B X Xg M Y).
Local Notation rcond   := (@rcond R A B X Xg M).
Local Notation rcond2m := (@rcond2m R A B X Xg M).
Local Notation rphi2   := (@rphi2 R A B X Xg Y M).
Local Notation psi     := (@psi  R A B X Xg Y M).
Local Notation vars    := (vars_ X).
Local Notation gvars   := (vars_ Xg).
Local Notation expr    := (@expr_ A B X Xg M).
Local Notation bexpr   := (@expr_ A B X Xg M bool).
Local Notation Distr T := R.-pmf T%type.
Local Notation dexpr T := (expr (Distr T)).
Local Notation rmem    := (rmem A B X Xg M).

Local Notation rlift := (@ehl_stmt.lift R A B _ _ rmem).

Implicit Types (f g h : rcond) (c d : cmd) (cl : rphi2).

(* ==================================================================== *)
Section Logic.
Context (ps : psi).

Inductive derivable : rphi2 -> rcond -> cmd -> cmd -> rcond -> Prop :=
(* ---------------------------------------------------------------- *)
(* Two-sided rules.                                                  *)
(* ---------------------------------------------------------------- *)

| H_Abort : forall f g c cl,
    (forall m, (0 <= f m)%E) ->
    derivable cl f abort c g

| H_Skip : forall f cl,
    derivable cl f skip skip f

| H_Asgn : forall {T1 T2 : A}
    (x : vars T1) (e1 : expr T1) (y : vars T2) (e2 : expr T2) f cl,
    derivable cl
      (fun m : rmem => f (m.[~1 x <- `[{e1}] m.1]).[~2 y <- `[{e2}] m.2])
      (x <<- e1) (y <<- e2) f

| H_GAsgn : forall {T1 T2 : B}
    (x : gvars T1) (e1 : expr T1) (y : gvars T2) (e2 : expr T2) f cl,
    derivable cl
      (fun m : rmem => f (m.{x#g'1 <- `[{e1}] m.1}).{y#g'2 <- `[{e2}] m.2})
      (G x <<- e1) (G y <<- e2) f

| H_Sample : forall {T1 T2 : A}
    (x : vars T1) (d1 : dexpr T1) (y : vars T2) (d2 : dexpr T2)
    (nu : rmem -> Distr (T1 * T2)%type) f cl,
    (forall m, (0 <= f m)%E) ->
    (forall m : rmem, iscoupling (`[{d1}] m.1) (`[{d2}] m.2) (nu m)) ->
    let g := fun m : rmem =>
      \E_(\bind_(v <- nu m) pmf_ret (m.[~1 x <- v.1]).[~2 y <- v.2]) [f] in
    derivable cl g (x <$- d1) (y <$- d2) f

| H_Block : forall f g bs1 c rs1 bs2 d rs2 cl,
    (forall m, (0 <= g m)%E) ->
    (forall m : rmem,
       derivable cl
         (bound (fun _ => f m) (minit m.1 bs1, minit m.2 bs2)) c d
         (fun m'' : rmem => g (mret m.1 m''.1 rs1, mret m.2 m''.2 rs2))) ->
    derivable cl f (Block bs1 Do c Return rs1) (Block bs2 Do d Return rs2) g

| H_If : forall f g (e1 e2 : bexpr) c1 c2 d1 d2 cl,
    derivable cl (rlift `[{    e1#'1 &&    e2#'2 }] f) c1 d1 g ->
    derivable cl (rlift `[{ ~~ e1#'1 && ~~ e2#'2 }] f) c2 d2 g ->
    derivable cl (rlift `[{ e1#'1 =b e2#'2 }] f)
      (If e1 then c1 else c2) (If e2 then d1 else d2) g

| H_While : forall f (e1 e2 : bexpr) c d cl,
    (forall m, (0 <= f m)%E) ->
    derivable cl (rlift `[{ e1#'1 && e2#'2 }] f) c d
                 (rlift `[{ e1#'1 =b e2#'2 }] f) ->
    derivable cl (rlift `[{ e1#'1 =b e2#'2 }] f)
      (While e1 Do c) (While e2 Do d)
      (rlift `[{ ~~ e1#'1 && ~~ e2#'2 }] f)

| H_Seq : forall f g h c1 c2 d1 d2 cl,
    (forall m, (0 <= g m)%E) ->
    derivable cl h c2 d2 g ->
    derivable cl f c1 d1 h ->
    derivable cl f (c1 ;; c2) (d1 ;; d2) g

(* ---------------------------------------------------------------- *)
(* One-sided rules.                                                  *)
(* ---------------------------------------------------------------- *)

| H_AsgnL : forall {T : A} (x : vars T) (e : expr T) f cl,
    derivable cl (fun m : rmem => f m.[~1 x <- `[{e}] m.1])
      (x <<- e) skip f

| H_GAsgnL : forall {T : B} (x : gvars T) (e : expr T) f cl,
    derivable cl (fun m : rmem => f m.{x#g'1 <- `[{e}] m.1})
      (G x <<- e) skip f

| H_SampleL : forall {T : A} (x : vars T) (d : dexpr T) f cl,
    (forall m, (0 <= f m)%E) ->
    let g := fun m : rmem =>
      \E_(\bind_(v <- `[{d}] m.1) pmf_ret m.[~1 x <- v]) [f] in
    derivable cl g (x <$- d) skip f

| H_BlockL : forall f g bs c rs d cl,
    (forall m, (0 <= g m)%E) ->
    (forall m : rmem,
       derivable cl (bound (fun _ => f m) (minit m.1 bs, m.2)) c d
         (fun m'' : rmem => g (mret m.1 m''.1 rs, m''.2))) ->
    derivable cl f (Block bs Do c Return rs) d g

| H_IfL : forall f g (e : bexpr) c1 c2 d cl,
    derivable cl (rlift `[{    e#'1 }] f) c1 d g ->
    derivable cl (rlift `[{ ~~ e#'1 }] f) c2 d g ->
    derivable cl f (If e then c1 else c2) d g

| H_WhileL : forall f (e : bexpr) c cl,
    (forall m, (0 <= f m)%E) ->
    derivable cl (rlift `[{ e#'1 }] f) c skip f ->
    derivable cl f (While e Do c) skip (rlift `[{ ~~ e#'1 }] f)

(* The empty program is a unit of sequencing (paper: [C ⨾ ε = C]).    *)
| H_SeqL : forall f g h c1 c2 d cl,
    (forall m, (0 <= g m)%E) ->
    derivable cl f c1 d h ->
    derivable cl h c2 skip g ->
    derivable cl f (c1 ;; c2) d g

| H_SeqLR : forall f g h c d cl,
    (forall m, (0 <= g m)%E) ->
    derivable cl f c skip h ->
    derivable cl h skip d g ->
    derivable cl f c d g

(* ---------------------------------------------------------------- *)
(* Logical rules.                                                    *)
(* ---------------------------------------------------------------- *)
| H_Swap : forall f g c d cl,
    (forall m, (0 <= g m)%E) ->
    derivable (rphi2_swap cl) (rswap f) d c (rswap g) ->
    derivable cl f c d g

| H_Consequence : forall f f' g g' c d cl,
    (forall m, (0 <= g m)%E) ->
    derivable cl f' c d g' ->
    (forall (m : rmem) (mu1 mu2 : Distr M),
       (psharp g' mu1 mu2 <= f' m)%E -> (psharp g mu1 mu2 <= f m)%E) ->
    derivable cl f c d g

| H_NmodL : forall {T : A} (x : vars T) f g c d cl,
    nocall c ->
    (Tagged vars x) \notin hl.mod c ->
    (forall v : T,
       derivable cl (rlift (fun m : rmem => `[< (m.1.[x])%M = v >]) f) c d
         (fun m' : rmem => g m'.[~1 x <- v])) ->
    derivable cl f c d g

(* Strassen: AST under the actual environment; the premises are closed *)
(* (derived in the empty contract environment, possibly using H_rec).  *)
| H_Strassen : forall (Rl : rel M) f c d cl,
    lossless_ps ps predT c -> lossless_ps ps predT d ->
    (forall P : pred M,
       derivable rcl2_empty (fun m : rmem => (1 + f m)%E) c d
         (fun m' : rmem => ((P m'.1)%:R + (~~ rimage Rl P m'.2)%:R)%:E)) ->
    derivable cl f c d (fun m' : rmem => ((~~ Rl m'.1 m'.2)%:R)%:E)

| H_StrassenInv : forall (Rl : rel M) f c d cl (P : pred M),
    derivable cl f c d (fun m' : rmem => ((~~ Rl m'.1 m'.2)%:R)%:E) ->
    derivable cl (fun m : rmem => (1 + f m)%E) c d
      (fun m' : rmem => ((P m'.1)%:R + (~~ rimage Rl P m'.2)%:R)%:E)

| H_krhl : forall f g c d cl,
    derivable2 cl f c d (fun _ _ _ => g) -> derivable cl f c d g

with derivable2 : rphi2 -> rcond -> cmd -> cmd -> rcond2m -> Prop :=

| H_rhl : forall f (g : rcond2m) c d cl,
    rcond2_pos g -> rcond2_mono g ->
    (forall s0 : rmem, derivable cl (bound f s0) c d (rmass ps c d g s0)) ->
    derivable2 cl f c d g

| H_call : forall cl (o1 o2 : option Y),
    derivable2 cl
      (get_pre2 (cl o1 o2)) (ocmd o1) (ocmd o2) (get_post2 (cl o1 o2))

| H_rec : forall f (g : rcond2m) c d cl cl',
    rcl2_pre_pos cl -> rcl2_post_pos cl -> rcl2_skip_valid cl ->
    (forall o1 o2,
       derivable2 cl (get_pre2 (cl o1 o2))
         (obody ps o1) (obody ps o2) (get_post2 (cl o1 o2))) ->
    derivable2 cl f c d g ->
    derivable2 cl' f c d g

| H_adapt : forall (f1 f2 : rcond) (g1 g2 : rcond2m) c d cl,
    rcond2_pos g1 ->
    derivable2 cl f2 c d g2 ->
    (forall (m : rmem) (mu1 mu2 : Distr M),
       (psharp (fun m' => g2 m (mu1 m'.1)%:E (mu2 m'.2)%:E m') mu1 mu2 <= f2 m)%E ->
       (psharp (fun m' => g1 m (mu1 m'.1)%:E (mu2 m'.2)%:E m') mu1 mu2 <= f1 m)%E) ->
    derivable2 cl f1 c d g1.

Scheme derivable_min := Minimality for derivable Sort Prop
  with derivable2_min := Minimality for derivable2 Sort Prop.
Combined Scheme derivable_mut from derivable_min, derivable2_min.

End Logic.

(* ==================================================================== *)
Section Sound.
Context (ps : psi).

Local Notation psn n := (k_inliner_ps1 n ps).

(* -------------------------------------------------------------------- *)
(* Auxiliary semantic lemmas                                             *)

Lemma erhl_post_le (ps' : psi) f c d (g g' : rcond) :
  erhl_ ps' f c d g' -> (forall m, (g m <= g' m)%E) -> erhl_ ps' f c d g.
Proof.
move=> h hle m; case: (h m) => nu hnu hE; exists nu => //.
apply: le_trans hE; apply: expectation_le.
case=> [[a|] [b|]]; rewrite /rstar /=; [exact: hle | exact: lexx..].
Qed.

Lemma erhl_eqcmd (ps' : psi) f c c' d d' (g : rcond) :
  (forall m, ssem_ ps' c m = ssem_ ps' c' m) ->
  (forall m, ssem_ ps' d m = ssem_ ps' d' m) ->
  erhl_ ps' f c d g -> erhl_ ps' f c' d' g.
Proof.
by move=> hc hd h m; case: (h m) => nu hnu hle; exists nu; rewrite -?hc -?hd.
Qed.

Lemma ssem_level_le n c (m : M) : ssem_ (psn n) c m <=1 ssem_ ps c m.
Proof.
rewrite -ssem_aux_ssem_ ssem_pmf_lim_ubnf.
by apply: pmf_lim_ub => ????; apply: mono_ssem_aux; exact: homo_ubnf.
Qed.

Lemma kerhl2_swap (ps' : psi) f (g : rcond2m) c d :
  rcond2_pos g ->
  kerhl2_ ps' f d c g -> kerhl2_ ps' (rswap f) c d (rswap2m g).
Proof.
move=> hg h m; case: (h (m.2, m.1)) => nu hnu hle.
exists (pmf_swap nu); first by apply: scoupling_swap; exact: hnu.
rewrite (espe_dswap _ _ (fun m' => hg _ _ _ _)).
have -> : \E_(nu) [rstar (rswap (rmass ps' c d (rswap2m g) m))]
        = \E_(nu) [rstar (rmass ps' d c g (m.2, m.1))].
+ by apply: expectation_eq; case=> [[a|] [b|]];
     rewrite /rstar /rswap /rswap2m /rmass //= -!surjective_pairing.
by rewrite /rswap; exact: hle.
Qed.

(* -------------------------------------------------------------------- *)
(* Validity of a contract environment at unfolding level [n]            *)

Definition valid_cl_n n cl :=
  rcl2_post_pos cl /\
  forall o1 o2, kerhl2_ (psn n) (get_pre2 (cl o1 o2))
                  (ocmd o1) (ocmd o2) (get_post2 (cl o1 o2)).

Lemma valid_cl_n_swap n cl : valid_cl_n n cl -> valid_cl_n n (rphi2_swap cl).
Proof.
case=> hpos hv; split; first exact: rcl2_post_pos_swap.
by move=> o1 o2; rewrite /rphi2_swap /=; apply: kerhl2_swap; [exact: hpos | exact: hv].
Qed.

Lemma valid_cl_n_empty n : valid_cl_n n rcl2_empty.
Proof.
split=> [|o1 o2 m]; first exact: rcl2_post_pos_empty.
have [nu hnu] := exists_scoupling (ssem_ (psn n) (ocmd o1) m.1)
                                  (ssem_ (psn n) (ocmd o2) m.2).
by exists nu => //; exact: leey.
Qed.

(* Contracts whose bodies are valid one level down are valid at every  *)
(* level.                                                                *)
Lemma cl_calls cl :
  rcl2_pre_pos cl -> rcl2_post_pos cl -> rcl2_skip_valid cl ->
  (forall o1 o2 n, valid_cl_n n cl ->
     kerhl2_ (psn n) (get_pre2 (cl o1 o2))
       (obody ps o1) (obody ps o2) (get_post2 (cl o1 o2))) ->
  forall n, valid_cl_n n cl.
Proof.
move=> hpre hpos hNN hbody; elim=> [|n IH]; split=> // q1 q2 s.
+ case: q1 => [p1|]; case: q2 => [p2|].
  * exists (pmf_ret (@None M, @None M)).
    - by split; rewrite dmargin_dunit ssem_false_ps dstar_dnull.
    by rewrite expectation_pmf_ret /rstar; exact: hpre.
  * exists (pmf_ret (@None M, Some s.2)).
    - split; rewrite dmargin_dunit /=.
      + by rewrite ssem_false_ps dstar_dnull.
      by rewrite ssemE dstar_dunit.
    by rewrite expectation_pmf_ret /rstar; exact: hpre.
  * exists (pmf_ret (Some s.1, @None M)).
    - split; rewrite dmargin_dunit /=.
      + by rewrite ssemE dstar_dunit.
      by rewrite ssem_false_ps dstar_dnull.
    by rewrite expectation_pmf_ret /rstar; exact: hpre.
  exists (pmf_ret (Some s.1, Some s.2)).
  - by rewrite !ssemE; apply: scoupling_dunit.
  rewrite expectation_pmf_ret /rstar /rmass /= !ssemE !pmf_retxx.
  by rewrite -surjective_pairing; exact: hNN.
have hstep : forall q,
  ssem_ (psn n.+1) (ocmd q) =1 ssem_ (psn n) (obody ps q).
+ by case=> [p|] s0; rewrite -add1n (inline2_split n 1).
have := hbody q1 q2 n IH s.
by rewrite /rmass (hstep q1 s.1) (hstep q2 s.2).
Qed.

(* -------------------------------------------------------------------- *)
(* From every level to the limit                                         *)

Lemma erhl_lim f c d (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  (forall n, erhl_ (psn n) f c d g) -> erhl_ ps f c d g.
Proof.
move=> hg h m; apply/(erhl_ierhl_pt _ _ _ _ hg).
rewrite !ssem_pmf_lim_ubnf; apply: psharp_dlim => //.
+ by move=> ????; apply: mono_ssem_aux; exact: homo_ubnf.
+ by move=> ????; apply: mono_ssem_aux; exact: homo_ubnf.
move=> n; apply: erhl_ierhl_ptL.
by rewrite !ssem_aux_ssem_; exact: (h n m).
Qed.

(* -------------------------------------------------------------------- *)
(* Monotonicity of [psharp] in the post and in the distributions        *)

Lemma psharp_le (d1 d2 : Distr M) (g g' : rcond) :
  (forall m, (g m <= g' m)%E) -> (psharp g d1 d2 <= psharp g' d1 d2)%E.
Proof.
move=> hle; rewrite [X in (_ <= X)%E]/psharp.
apply: le_ereal_inf => _ [nu hnu <-].
apply: (le_trans (psharp_lbound _ _ _ _ hnu)); apply: expectation_le.
by case=> [[a|] [b|]]; rewrite /rstar /=; [exact: hle | exact: lexx..].
Qed.

(* [pthin r a]: the point [a] kept with probability [r].                *)
Definition pthin (r : R) (a : M) : Distr M :=
  \bind_(b <- pmf_flip r) (if b then pmf_ret a else pmf_zero).

Lemma pthin_neq r a x : a != x -> pthin r a x = 0.
Proof.
move=> hax; rewrite /pthin -pmf_prob_pred1 pmf_prob_bind.
have -> : (fun b : bool => \P_[if b then pmf_ret a else @pmf_zero R M] (pred1 x))
        = (fun=> 0).
+ by apply/funext => -[] /=; rewrite ?pmf_prob_ret /= ?(negbTE hax) ?pmf_prob_zero.
exact: pmf_expectation0.
Qed.

Lemma pthin_eq r a : 0 <= r <= 1 -> pthin r a a = r.
Proof.
move=> hr; rewrite /pthin -pmf_prob_pred1 pmf_prob_bind.
have -> : (fun b : bool => \P_[if b then pmf_ret a else @pmf_zero R M] (pred1 a))
        = (fun b : bool => ((pred1 true b)%:R : R)).
+ by apply/funext => -[] /=; rewrite ?pmf_prob_ret /= ?eqxx ?pmf_prob_zero.
by rewrite -pmf_prob_expectation pmf_prob_pred1 pmf_flipE (@minmax_clamp _ 0 1 r hr).
Qed.

Lemma ratio_bound (x y : R) : 0 <= x <= y -> 0 <= x / y <= 1.
Proof.
case/andP=> hx hxy; rewrite divr_ge0 ?(le_trans hx hxy) //=.
have [->|hy] := eqVneq y 0; first by rewrite invr0 mulr0 ler01.
have hy0 : 0 < y by rewrite lt_def hy (le_trans hx hxy).
by rewrite ler_pdivrMr // mul1r.
Qed.

(* Thinning [D] pointwise by the ratio [mu / D] gives back [mu].        *)
Lemma bind_pthin (D mu : Distr M) :
  mu <=1 D -> \bind_(a <- D) pthin (mu a / D a) a =1 mu.
Proof.
move=> hle x; rewrite -pmf_prob_pred1 pmf_prob_bind.
have -> : (fun a => \P_[pthin (mu a / D a) a] (pred1 x))
        = (fun a => (mu x / D x) * (pred1 x a)%:R).
+ apply/funext => a; rewrite pmf_prob_pred1.
  have [<-|hax] := eqVneq a x.
  - have hr : 0 <= mu a / D a <= 1.
    + by apply: ratio_bound; rewrite subpmf_ge0 /=; exact: hle.
    have -> : pred1 a a = true := eqxx a.
    by rewrite pthin_eq // mulr1n mulr1.
  have -> : pred1 x a = false := negbTE hax.
  by rewrite pthin_neq // mulr0n mulr0.
rewrite pmf_expectationZ; first by move=> a; rewrite ler0n.
rewrite -pmf_prob_expectation pmf_prob_pred1.
have [hD|hD] := eqVneq (D x) 0; last by rewrite divfK.
rewrite hD invr0 !mulr0; apply/esym/eqP.
by rewrite eq_le subpmf_ge0 andbT -hD; exact: hle.
Qed.

(* Domination monotonicity: thin an optimal star-coupling of [D1, D2]   *)
(* independently on each side by the ratios [mui / Di].                 *)
Lemma psharp_dom_mono (mu1 mu2 D1 D2 : Distr M) (h : rcond) :
  (forall m, (0 <= h m)%E) -> mu1 <=1 D1 -> mu2 <=1 D2 ->
  (psharp h mu1 mu2 <= psharp h D1 D2)%E.
Proof.
move=> hh le1 le2.
have [nu hnu <-] := psharp_attained D1 D2 h hh.
pose t1 a := pthin (mu1 a / D1 a) a.
pose t2 b := pthin (mu2 b / D2 b) b.
pose k (q : option M * option M) := dprod (ostar t1 q.1) (ostar t2 q.2).
have wost : forall (t : M -> Distr M) o, dweight (ostar t o) = 1.
+ by move=> t [a|] /=; [exact: dweight_dstar | rewrite pmf_prob_ret].
have hk : scoupling mu1 mu2 (\bind_(q <- nu) k q).
+ apply: (scoupling_eq _ _ _ _ _ (bind_pthin _ _ le1) (bind_pthin _ _ le2)).
  by apply: scoupling_dlet => // q; [exact: dfst_dprod | exact: dsnd_dprod].
have osupp : forall (mu D : Distr M) (o o' : option M),
    ostar (fun a => pthin (mu a / D a) a) o o' != 0 -> o' = o \/ o' = None.
+ move=> mu D [a|] [x|] hx; [| by right | | by right].
  - case: (eqVneq a x) => [<-|hax]; first by left.
    by move: hx; rewrite /= dstar_someE pthin_neq // eqxx.
  by move: hx; rewrite /= pmf_retE /= mulr0n eqxx.
have rmono : forall q q' : option M * option M,
    (q'.1 = q.1 \/ q'.1 = None) -> (q'.2 = q.2 \/ q'.2 = None) ->
    (rstar h q' <= rstar h q)%E.
+ move=> [o1 o2] [o1' o2'] /= [e1|e1] [e2|e2]; subst o1' o2';
    by case: o1 o2 => [a|] [b|]; rewrite /rstar /=; first [exact: lexx | exact: hh].
have hrs : forall q, (0 <= rstar h q)%E by move=> q; exact: ge0_rstar.
apply: (le_trans (psharp_lbound _ _ _ _ hk)).
rewrite expectation_pmf_bind //; apply: expectation_le => q.
have wk : dweight (k q) = 1 by rewrite -dweight_dfst dfst_dprod.
have := expectation_pmf_cst (k q) (rstar h q); rewrite wk mul1e => hc.
rewrite -[X in (_ <= X)%E]hc !expectation_pmfE; apply: le_esum => q' _.
have [->|hq'] := eqVneq (k q q') 0; first by rewrite !mule0; exact: lexx.
apply: lee_wpmul2r; first by rewrite lee_fin subpmf_ge0.
have s1 : ostar t1 q.1 q'.1 != 0.
+ apply: contra hq' => /eqP h0; rewrite eq_le subpmf_ge0 andbT.
  by have := le_dfst (k q) q'; rewrite dfst_dprod // h0.
have s2 : ostar t2 q.2 q'.2 != 0.
+ apply: contra hq' => /eqP h0; rewrite eq_le subpmf_ge0 andbT.
  by have := le_dsnd (k q) q'; rewrite dsnd_dprod // h0.
by apply: rmono; [exact: (osupp _ _ _ _ s1) | exact: (osupp _ _ _ _ s2)].
Qed.

(* -------------------------------------------------------------------- *)
(* Strassen at a truncation level: the premises hold at every level,    *)
(* hence at the limit, where AST gives the conclusion; it transfers to  *)
(* the (dominated) level-n distributions by [psharp_dom_mono].          *)
Lemma strassen_level (Rl : rel M) f c d n :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  (forall (P : pred M) k,
     erhl_ (psn k) (fun m : rmem => (1 + f m)%E) c d
       (fun m' : rmem => ((P m'.1)%:R + (~~ rimage Rl P m'.2)%:R)%:E)) ->
  erhl_ (psn n) f c d (fun m' : rmem => ((~~ Rl m'.1 m'.2)%:R)%:E).
Proof.
move=> hc hd hlev m.
have hb : forall b : bool, (0 <= (b%:R)%:E :> \bar R)%E.
+ by move=> b; rewrite lee_fin ler0n.
have hlim : erhl_ ps f c d (fun m' : rmem => ((~~ Rl m'.1 m'.2)%:R)%:E).
+ apply: erhl_strassen => // P; apply: erhl_lim => [m'|k]; last exact: hlev.
  by rewrite lee_fin addr_ge0 ?ler0n.
apply/(erhl_ierhl_pt _ _ _ _ (fun m' => hb _)).
apply: (le_trans (psharp_dom_mono _ _ _ _ _ (fun m' => hb _) (ssem_level_le _ _ _)
                                   (ssem_level_le _ _ _))).
exact: (erhl_ierhl_ptL _ _ _ _ (hlim m)).
Qed.

(* -------------------------------------------------------------------- *)
(* Soundness, per unfolding level                                        *)

Lemma soundness_n :
  (forall cl f c d g, derivable ps cl f c d g ->
     forall n, valid_cl_n n cl -> erhl_ (psn n) f c d g) /\
  (forall cl f c d (g : rcond2m), derivable2 ps cl f c d g ->
     forall n, valid_cl_n n cl -> kerhl2_ (psn n) f c d g).
Proof.
apply: derivable_mut.
- (* H_Abort *) by move=> f g c cl hf n _; apply: erhl_abort.
- (* H_Skip *) by move=> f cl n _; apply: erhl_skip => m; exact: lexx.
- (* H_Asgn *) by move=> *; exact: erhl_assign.
- (* H_GAsgn *) by move=> *; exact: erhl_gassign.
- (* H_Sample *) by move=> *; apply: erhl_sample.
- (* H_Block *)
  by move=> f g bs1 c rs1 bs2 d rs2 cl hg _ IH n hv;
     apply: erhl_block => // m; exact: IH.
- (* H_If *)
  by move=> f g e1 e2 c1 c2 d1 d2 cl _ IH1 _ IH2 n hv;
     apply: erhl_if; [exact: IH1 | exact: IH2].
- (* H_While *)
  by move=> f e1 e2 c d cl hf _ IH n hv; apply: erhl_while => //; exact: IH.
- (* H_Seq *)
  by move=> f g h c1 c2 d1 d2 cl hg _ IHa _ IHb n hv;
     apply: erhl_seq => //; [exact: IHb | exact: IHa].
- (* H_AsgnL *) by move=> *; exact: erhl_assignL.
- (* H_GAsgnL *) by move=> *; exact: erhl_gassignL.
- (* H_SampleL *) by move=> *; apply: erhl_sampleL.
- (* H_BlockL *)
  by move=> f g bs c rs d cl hg _ IH n hv;
     apply: erhl_blockL => // m; exact: IH.
- (* H_IfL *)
  by move=> f g e c1 c2 d cl _ IH1 _ IH2 n hv;
     apply: erhl_ifL; [exact: IH1 | exact: IH2].
- (* H_WhileL *)
  by move=> f e c cl hf _ IH n hv; apply: erhl_whileL => //; exact: IH.
- (* H_SeqL *)
  move=> f g h c1 c2 d cl hg _ IH1 _ IH2 n hv.
  apply: (@erhl_eqcmd _ _ (c1 ;; c2) _ (d ;; skip)) => //.
  + exact: seq_skip_r.
  by apply: erhl_seq => //; [exact: IH1 | exact: IH2].
- (* H_SeqLR *)
  move=> f g h c d cl hg _ IH1 _ IH2 n hv.
  apply: (@erhl_eqcmd _ _ (c ;; skip) _ (skip ;; d)).
  + exact: seq_skip_r.
  + exact: seq_skip_l.
  by apply: erhl_seq => //; [exact: IH1 | exact: IH2].
- (* H_Swap *)
  by move=> f g c d cl hg _ IH n hv; apply: erhl_swap => //;
     apply: IH; exact: valid_cl_n_swap.
- (* H_Consequence *)
  by move=> f f' g g' c d cl hg _ IH hc n hv;
     apply: erhl_conseq; [exact: hg | exact: IH | exact: hc].
- (* H_NmodL *)
  by move=> T x f g c d cl hnc hmod _ IH n hv;
     exact: (erhl_nmodL _ x _ _ _ _ hnc hmod (fun v => IH v n hv)).
- (* H_Strassen *)
  move=> Rl f c d cl hc hd _ IH n _.
  by apply: strassen_level => // P k; apply: IH; exact: valid_cl_n_empty.
- (* H_StrassenInv *)
  by move=> Rl f c d cl P _ IH n hv; apply: erhl_strassenInv; exact: IH.
- (* H_krhl *)
  by move=> f g c d cl _ IH n hv; apply/erhl_kerhl2; exact: IH.
- (* H_rhl *)
  move=> f g c d cl hpos hmono _ IH n hv; apply/kerhl2_erhl => s0.
  apply: (erhl_post_le _ _ _ _ _ _ (IH s0 n hv)) => m'; rewrite /rmass.
  by apply: hmono; rewrite lee_fin; exact: ssem_level_le.
- (* H_call *) by move=> cl o1 o2 n [_ hv]; exact: hv.
- (* H_rec *)
  move=> f g c d cl cl' hpre hpos hNN _ IH_body _ IH_c n _.
  by apply: IH_c; apply: cl_calls => // o1 o2 k hk; exact: IH_body.
- (* H_adapt *)
  move=> f1 f2 g1 g2 c d cl hg _ IH hc n hv m.
  apply/(erhl_ierhl_pt _ _ _ _ (fun m' => hg _ _ _ _)).
  apply: (hc m (ssem_ (psn n) c m.1) (ssem_ (psn n) d m.2)).
  by apply: erhl_ierhl_ptL; exact: (IH n hv m).
Qed.

Theorem erhl2_sound cl f c d (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  (forall n, valid_cl_n n cl) ->
  derivable ps cl f c d g -> erhl_ ps f c d g.
Proof.
move=> hg hv hd; apply: erhl_lim => // n.
exact: (proj1 soundness_n _ _ _ _ _ hd n (hv n)).
Qed.

(* Weight-free posts of the generic judgment.                           *)
Theorem kerhl2_sound cl f c d (g : rmem -> rmem -> \bar R) :
  (forall m0 m, (0 <= g m0 m)%E) ->
  (forall n, valid_cl_n n cl) ->
  derivable2 ps cl f c d (fun s0 _ _ s => g s0 s) -> kerhl_ ps f c d g.
Proof.
move=> hg hv hd; apply/kerhl_erhl => s0; apply: erhl_lim => // n.
have := proj2 soundness_n _ _ _ _ _ hd n (hv n).
by move/kerhl2_erhl; apply.
Qed.

Corollary erhl2_sound0 f c d (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  derivable ps rcl2_empty f c d g -> erhl_ ps f c d g.
Proof. by move=> hg; apply: erhl2_sound => // n; exact: valid_cl_n_empty. Qed.

Corollary kerhl2_sound0 f c d (g : rmem -> rmem -> \bar R) :
  (forall m0 m, (0 <= g m0 m)%E) ->
  derivable2 ps rcl2_empty f c d (fun s0 _ _ s => g s0 s) -> kerhl_ ps f c d g.
Proof. by move=> hg; apply: kerhl2_sound => // n; exact: valid_cl_n_empty. Qed.

(* -------------------------------------------------------------------- *)
(* Soundness from validity of the contracts at the limit                 *)

Definition valid_cl cl :=
  rcl2_post_pos cl /\
  forall o1 o2, kerhl2_ ps (get_pre2 (cl o1 o2))
                  (ocmd o1) (ocmd o2) (get_post2 (cl o1 o2)).

(* Level-n masses are below the limit masses, so a mass-monotone post   *)
(* decreases, and the level-n distributions are dominated.              *)
Lemma valid_cl_to_n cl :
  rcl2_post_mono cl -> valid_cl cl -> forall n, valid_cl_n n cl.
Proof.
move=> hmono [hpos hv] n; split=> // o1 o2 m.
set g := get_post2 (cl o1 o2).
have hg : forall m', (0 <= rmass ps (ocmd o1) (ocmd o2) g m m')%E.
+ by move=> m'; exact: hpos.
apply/(erhl_ierhl_pt _ _ _ _ (fun m' => hpos _ _ _ _ _ _)).
apply: (le_trans (psharp_le _ _ _ (rmass ps (ocmd o1) (ocmd o2) g m) _)).
+ by move=> m'; rewrite /rmass; apply: hmono; rewrite lee_fin; exact: ssem_level_le.
apply: (le_trans (psharp_dom_mono _ _ _ _ _ hg (ssem_level_le _ _ _)
                                   (ssem_level_le _ _ _))).
by apply: erhl_ierhl_ptL; exact: (hv o1 o2 m).
Qed.

Theorem erhl2_sound_lim cl f c d (g : rcond) :
  rcl2_post_mono cl -> (forall m, (0 <= g m)%E) ->
  valid_cl cl -> derivable ps cl f c d g -> erhl_ ps f c d g.
Proof. by move=> hm hg hv; apply: erhl2_sound => //; exact: valid_cl_to_n. Qed.

Theorem kerhl2_sound_lim cl f c d (g : rmem -> rmem -> \bar R) :
  rcl2_post_mono cl -> (forall m0 m, (0 <= g m0 m)%E) ->
  valid_cl cl ->
  derivable2 ps cl f c d (fun s0 _ _ s => g s0 s) -> kerhl_ ps f c d g.
Proof. by move=> hm hg hv; apply: kerhl2_sound => //; exact: valid_cl_to_n. Qed.

End Sound.

(* ==================================================================== *)
(* Completeness                                                          *)
(* ==================================================================== *)
Section Complete.
Context (ps : psi).

(* -------------------------------------------------------------------- *)
(* Star-couplings against a Dirac on the right                          *)

Lemma espe_scoupling_dunitR (d1 : Distr M) (b : M) nu (g : rcond) :
  (forall m, (0 <= g m)%E) -> scoupling d1 (pmf_ret b) nu ->
  \E_(nu) [rstar g] = \E_(d1) [fun a => g (a, b)].
Proof.
move=> hg hnu.
pose Gf (o : option M) := if o is Some a then g (a, b) else 0%E.
have hG : forall o, (0 <= Gf o)%E by case=> [a|] /=; [exact: hg | exact: lexx].
have -> : \E_(nu) [rstar g] = \E_(nu) [Gf \o fst].
+ apply: mem_expectation => -[o1 o2] hq.
  have /= -> := scoupling_supp2 _ _ _ hnu _ hq.
  by case: o1 hq.
by rewrite -(expectation_dmargin _ _ hG) (proj1 hnu) (espe_dstar _ _ hG).
Qed.

Lemma psharp_dunitR (d1 : Distr M) (b : M) (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  psharp g d1 (pmf_ret b) = \E_(d1) [fun a => g (a, b)].
Proof.
move=> hg; have [nu hnu heq] := psharp_attained d1 (pmf_ret b) g hg.
by rewrite -heq (espe_scoupling_dunitR _ _ _ _ hg hnu).
Qed.

(* Derived rule: plain weakening.                                       *)
Lemma H_Weaken cl f f' g g' c d :
  (forall m, (0 <= g m)%E) ->
  derivable ps cl f' c d g' ->
  (forall m, (f' m <= f m)%E) -> (forall m, (g m <= g' m)%E) ->
  derivable ps cl f c d g.
Proof.
move=> hg hd hf hgg; apply: (@H_Consequence ps _ f' _ g') => // m mu1 mu2 h.
by apply: (le_trans (psharp_le _ _ _ _ hgg)); exact: (le_trans h (hf m)).
Qed.

(* -------------------------------------------------------------------- *)
(* The most-general (barrier) contract                                   *)

(* Zero as long as both output masses are below the actual semantics of *)
(* the procedure bodies, [+oo] otherwise.                                *)
Definition barrier (o1 o2 : option Y) : rcond2m :=
  fun m0 r1 r2 m =>
    if (r1 <= (ssem_ ps (obody ps o1) m0.1 m.1)%:E)%E &&
       (r2 <= (ssem_ ps (obody ps o2) m0.2 m.2)%:E)%E
    then 0%E else +oo%E.

Definition onesided (o1 o2 : option Y) := (o1 == None) (+) (o2 == None).

(* One-sided pairs get the barrier; two-sided and [(None, None)] pairs  *)
(* get the trivial clause (a marginal barrier is not most general for   *)
(* two-sided pairs, and completeness does not need them).                *)
Definition cl_mgt : rphi2 := fun o1 o2 =>
  if onesided o1 o2 then ((fun _ => 0%E), barrier o1 o2) else empty_rclause2.

Lemma barrier_pos o1 o2 : rcond2_pos (barrier o1 o2).
Proof.
by move=> m0 r1 r2 m; rewrite /barrier; case: ifP => _; [exact: lexx | exact: leey].
Qed.

Lemma barrier_mono o1 o2 : rcond2_mono (barrier o1 o2).
Proof.
move=> r1 r1' r2 r2' h1 h2 m0 m; rewrite /barrier.
case: ifPn => [_|/negP hn]; case: ifPn => [/andP[h1' h2']|_];
  [exact: lexx | exact: leey | | exact: lexx].
by exfalso; apply: hn; rewrite (le_trans h1 h1') (le_trans h2 h2').
Qed.

Lemma cl_mgt_pre_pos : rcl2_pre_pos cl_mgt.
Proof.
move=> o1 o2 m; rewrite /cl_mgt; case: ifP => _ /=; first exact: lexx.
exact: (rcl2_pre_pos_empty None None m).
Qed.

Lemma cl_mgt_post_pos : rcl2_post_pos cl_mgt.
Proof.
move=> o1 o2; rewrite /cl_mgt; case: ifP => _ /=; first exact: barrier_pos.
exact: (rcl2_post_pos_empty None None).
Qed.

Lemma cl_mgt_post_mono : rcl2_post_mono cl_mgt.
Proof.
move=> o1 o2; rewrite /cl_mgt; case: ifP => _ /=; first exact: barrier_mono.
exact: (rcl2_post_mono_empty None None).
Qed.

Lemma cl_mgt_skip_valid : rcl2_skip_valid cl_mgt.
Proof. by move=> s; rewrite /cl_mgt /=; exact: (rcl2_skip_valid_empty s). Qed.

Lemma rphi2_swap_cl_mgt : rphi2_swap cl_mgt = cl_mgt.
Proof.
apply/funext => o1; apply/funext => o2.
rewrite /rphi2_swap /cl_mgt /onesided addbC.
case: ifP => _ /=; congr (_, _).
+ apply/funext => m0; apply/funext => r1; apply/funext => r2; apply/funext => m.
  by rewrite /rswap2m /barrier /= andbC.
Qed.

(* -------------------------------------------------------------------- *)
(* Adaptation from the barrier: the key step of the call case            *)

Lemma barrier_adaptL p (g : rcond) (m : rmem) (mu1 mu2 : Distr M) :
  (forall m, (0 <= g m)%E) ->
  (psharp (fun m' => barrier (Some p) None m (mu1 m'.1)%:E (mu2 m'.2)%:E m')
          mu1 mu2 <= 0)%E ->
  (psharp g mu1 mu2 <= \E_(ssem_ ps (ps p) m.1) [fun a => g (a, m.2)])%E.
Proof.
move=> hg hb.
set D := ssem_ ps (ps p) m.1.
set Bf := fun m' : rmem => barrier (Some p) None m (mu1 m'.1)%:E (mu2 m'.2)%:E m'.
have hB : forall q, (0 <= Bf q)%E by move=> q; exact: barrier_pos.
have [nu hnu hE] := psharp_attained mu1 mu2 Bf hB.
have hE0 : \E_(nu) [rstar Bf] = 0%E.
+ by apply/eqP; rewrite eq_le (ge0_espe_rstar _ _ hB) andbT hE.
have hzero : forall q, q \in supp nu -> rstar Bf q = 0%E.
+ move=> q hq; rewrite expectation_pmfE in hE0.
  have := @esum_eq0P _ _ _ _
    (fun x _ => mule_ge0 (ge0_rstar _ x hB) (lee_tofin (subpmf_ge0 _ x))) hE0 q I.
  move/eqP; rewrite mule_eq0 => /orP[/eqP //|]; rewrite eqe => /eqP hz.
  by move: hq; rewrite mem_supp hz eqxx.
pose H (o : option M) : \bar R :=
  if o is Some a then (g (a, m.2) * (D a / mu1 a)%:E)%E else 0%E.
have hH : forall o, (0 <= H o)%E.
+ case=> [a|] /=; last exact: lexx.
  apply: mule_ge0; first exact: hg.
  by rewrite lee_fin divr_ge0 // subpmf_ge0.
apply: (le_trans (psharp_lbound _ _ _ _ hnu)).
apply: (@le_trans _ _ (\E_(nu) [H \o fst])).
+ rewrite !expectation_pmfE; apply: le_esum => q _.
  case/boolP: (q \in supp nu) => hq; last first.
  - by move/memNsuppP: hq => ->; rewrite !mule0; exact: lexx.
  apply: lee_wpmul2r; first by rewrite lee_fin subpmf_ge0.
  case: q hq => -[a|] [b|] hq; rewrite /rstar /=;
    [| exact: (hH (Some a)) | exact: (hH None) | exact: (hH None)].
  have hq0 : 0 < nu (Some a, Some b).
  + by rewrite lt_def subpmf_ge0 andbT; move: hq; rewrite mem_supp.
  have hmu1 : nu (Some a, Some b) <= mu1 a.
  + by have := le_dfst nu (Some a, Some b); rewrite (proj1 hnu) /= dstar_someE.
  have hmu2 : nu (Some a, Some b) <= mu2 b.
  + by have := le_dsnd nu (Some a, Some b); rewrite (proj2 hnu) /= dstar_someE.
  move: (hzero _ hq); rewrite /rstar /Bf /barrier /=.
  case: ifP => [/andP[h1 h2] _|_ hoo]; last by discriminate hoo.
  have hb' : b = m.2.
  + apply/eqP; apply: contraTT h2 => hne.
    rewrite ssemE pmf_retE eq_sym (negbTE hne) lee_fin -ltNge.
    exact: (lt_le_trans hq0 hmu2).
  rewrite hb'; apply: lee_pemulr; first exact: hg.
  rewrite lee_fin ler_pdivlMr ?mul1r; first exact: (lt_le_trans hq0 hmu1).
  by rewrite -lee_fin; exact: h1.
rewrite -(expectation_dmargin _ _ hH) (proj1 hnu) (espe_dstar _ _ hH) //.
rewrite !expectation_pmfE; apply: le_esum => a _ /=.
case: (eqVneq (mu1 a) 0) => [->|hne].
+ rewrite mule0; apply: mule_ge0; first exact: hg.
  by rewrite lee_fin subpmf_ge0.
by rewrite -muleA -EFinM divfK //; exact: lexx.
Qed.

(* -------------------------------------------------------------------- *)
(* One-sided completeness (paper Thm 4.5 / Lemma D.5)                    *)

Lemma ge0_expectation (d : Distr M) (F : M -> \bar R) :
  (forall x, (0 <= F x)%E) -> (0 <= \E_(d) [F])%E.
Proof.
move=> hF; rewrite expectation_pmfE; apply: esum_ge0 => x _.
by apply: mule_ge0; [exact: hF | rewrite lee_fin subpmf_ge0].
Qed.

(* A left-sided judgment is a family of plain expectation bounds.       *)
Lemma erhl_skipR_iff f c (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  erhl_ ps f c skip g <->
  (forall m1 m2, (\E_(ssem_ ps c m1) [fun a => g (a, m2)] <= f (m1, m2))%E).
Proof.
move=> hg; split=> [h m1 m2|h].
+ exact: (erhl_oneLW _ _ _ _ hg h m2 m1).
by apply: erhl_oneL => // m2 m1; exact: h.
Qed.

Lemma rel_complete_L c : forall f g,
  (forall m, (0 <= g m)%E) ->
  erhl_ ps f c skip g -> derivable ps cl_mgt f c skip g.
Proof.
elim: c => [ | | T x e | T gx ge | T x d | bs cb ihb rs
           | e c1 ih1 c2 ih2 | e c0 ih0 | c1 ih1 c2 ih2 | p ] f g hg hv.
- (* abort *)
  apply: H_Abort => -[m1 m2].
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  apply: (le_trans _ (hv m1 m2)); apply: ge0_expectation => a; exact: hg.
- (* skip *)
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  apply: (H_Weaken _ _ g _ g _ _ hg (H_Skip _ g _)) => [[m1 m2]|m]; last exact: lexx.
  by have := hv m1 m2; rewrite ssemE expectation_pmf_ret.
- (* assign *)
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  apply: (H_Weaken _ _ _ _ g _ _ hg (H_AsgnL _ x e g _)) => [[m1 m2]|m];
    last exact: lexx.
  rewrite rmset1E /=.
  by have := hv m1 m2; rewrite ssemE expectation_pmf_ret.
- (* gassign *)
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  apply: (H_Weaken _ _ _ _ g _ _ hg (H_GAsgnL _ gx ge g _)) => [[m1 m2]|m];
    last exact: lexx.
  have eg : forall (m0 : rmem) v,
      (m0.{gx#g'1 <- v} : rmem) = (((m0.1).{gx <- v})%M, m0.2).
  + move=> m0 v; rewrite [LHS]surjective_pairing.
    have e1 := mselect_msetg SLeft SLeft m0 gx v.
    have e2 := mselect_msetg SLeft SRight m0 gx v.
    rewrite /= in e1 e2.
    by congr (_, _); [exact: e1 | exact: e2].
  rewrite eg /=.
  by have := hv m1 m2; rewrite ssem_gassnE expectation_pmf_ret.
- (* sample *)
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  apply: (H_Weaken _ _ _ _ g _ _ hg (H_SampleL _ x d g _ hg)) => [[m1 m2]|m];
    last exact: lexx.
  have := hv m1 m2; rewrite ssemE /=.
  have -> : (\bind_(v <- `[{d}] m1) pmf_ret (((m1, m2) : rmem).[~1 x <- v]))
          = pmf_margin (fun v => (((m1.[x <- v])%M, m2) : rmem)) (`[{d}] m1).
  + by rewrite /pmf_margin; apply: eq_in_dlet => // v _; rewrite rmset1E.
  have -> : (\bind_(v <- `[{d}] m1) pmf_ret (m1.[x <- v])%M)
          = pmf_margin (fun v => (m1.[x <- v])%M) (`[{d}] m1) by rewrite /pmf_margin.
  rewrite (expectation_dmargin _ _ hg).
  rewrite (expectation_dmargin _ _ (fun m1' => hg (m1', m2))).
  exact: id.
- (* block *)
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  apply: H_BlockL => // m; apply: ihb => [m'|]; first exact: hg.
  apply/(erhl_skipR_iff _ _ _ (fun m' => hg _)) => m1 m2.
  rewrite /bound; case: eqP => [[-> ->]|_]; last exact: leey.
  have := hv m.1 m.2.
  rewrite ssem_blockE (espe_dlet_ret _ (fun a => g (a, m.2)) _ _ (fun a => hg (a, m.2))).
  by rewrite -surjective_pairing.
- (* if *)
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  apply: H_IfL.
  + apply: ih1 => //; apply/(erhl_skipR_iff _ _ _ hg) => m1 m2.
    rewrite /ehl_stmt.lift !esemE; have := hv m1 m2; rewrite ssem_ifE.
    by case: (`[{e}] m1) => // _; exact: leey.
  apply: ih2 => //; apply/(erhl_skipR_iff _ _ _ hg) => m1 m2.
  rewrite /ehl_stmt.lift !esemE; have := hv m1 m2; rewrite ssem_ifE.
  by case: (`[{e}] m1) => //= _; exact: leey.
- (* while *)
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  pose I : rcond := fun m => \E_(ssem_ ps (While e Do c0) m.1) [fun a => g (a, m.2)].
  have hI : forall m, (0 <= I m)%E.
  + by move=> m; apply: ge0_expectation => a; exact: hg.
  apply: (H_Weaken _ _ I _ (rlift `[{ ~~ e#'1 }] I) _ _ hg).
  + apply: H_WhileL => //; apply: ih0 => //.
    apply/(erhl_skipR_iff _ _ _ hI) => m1 m2.
    rewrite /ehl_stmt.lift !esemE; case he: (`[{e}] m1); last exact: leey.
    have hg2 : forall a, (0 <= g (a, m2))%E by move=> a; exact: hg.
    by rewrite /I /= ssem_whileS ?he // ssem_seqE expectation_pmf_bind.
  + by move=> [m1 m2]; exact: hv.
  move=> [m1 m2]; rewrite /ehl_stmt.lift !esemE.
  case he: (`[{e}] m1) => /=; first exact: leey.
  rewrite /I /= ssem_while0 ?he // expectation_pmf_ret.
  exact: lexx.
- (* seq *)
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  pose h : rcond := fun m => \E_(ssem_ ps c2 m.1) [fun a => g (a, m.2)].
  have hh : forall m, (0 <= h m)%E.
  + by move=> m; apply: ge0_expectation => a; exact: hg.
  apply: (@H_SeqL ps f g h) => //.
  + apply: ih1 => //; apply/(erhl_skipR_iff _ _ _ hh) => m1 m2.
    have hg2 : forall a, (0 <= g (a, m2))%E by move=> a; exact: hg.
    by have := hv m1 m2; rewrite ssem_seqE expectation_pmf_bind.
  apply: ih2 => //; apply/(erhl_skipR_iff _ _ _ hg) => m1 m2.
  exact: lexx.
- (* call *)
  move/(erhl_skipR_iff _ _ _ hg): hv => hv.
  apply: H_krhl.
  apply: (@H_adapt ps f (get_pre2 (cl_mgt (Some p) None)) (fun _ _ _ => g)
            (get_post2 (cl_mgt (Some p) None)) (call p) skip cl_mgt).
  + by move=> *; exact: hg.
  + exact: (H_call ps cl_mgt (Some p) None).
  move=> m mu1 mu2; rewrite /cl_mgt /= => hb.
  apply: (le_trans (barrier_adaptL p g m mu1 mu2 hg hb)).
  by have := hv m.1 m.2; rewrite ssem_call_eq -surjective_pairing.
Qed.

Lemma rel_complete_R c f g :
  (forall m, (0 <= g m)%E) ->
  erhl_ ps f skip c g -> derivable ps cl_mgt f skip c g.
Proof.
move=> hg hv; apply: H_Swap => //; rewrite rphi2_swap_cl_mgt.
apply: rel_complete_L => [m|]; first exact: hg.
exact: (erhl_swapW _ _ _ _ _ hg hv).
Qed.

(* -------------------------------------------------------------------- *)
(* Two-sided most-general judgment (paper Lemma 4.6)                     *)

Lemma mg2 c d (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  derivable ps cl_mgt
    (fun m => \E_(ssem_ ps c m.1) [fun a => \E_(ssem_ ps d m.2) [fun b => g (a, b)]])
    c d g.
Proof.
move=> hg.
pose h : rcond := fun m => \E_(ssem_ ps d m.2) [fun b => g (m.1, b)].
have hh : forall m, (0 <= h m)%E.
+ by move=> m; apply: ge0_expectation => b; exact: hg.
apply: (@H_SeqLR ps _ g h) => //.
+ apply: rel_complete_L => //; apply/(erhl_skipR_iff _ _ _ hh) => m1 m2.
  exact: lexx.
apply: rel_complete_R => //; apply: erhl_oneR => // m1 m2.
exact: lexx.
Qed.

(* -------------------------------------------------------------------- *)
(* The procedure bodies satisfy the most-general contract                *)

Lemma expectation0 (d : Distr M) : \E_(d) [fun _ => 0%E] = 0%E.
Proof. by rewrite expectation_pmfE; under eq_esum do rewrite mul0e; rewrite esum0. Qed.

Lemma cl_mgt_bodies o1 o2 :
  derivable2 ps cl_mgt (get_pre2 (cl_mgt o1 o2))
    (obody ps o1) (obody ps o2) (get_post2 (cl_mgt o1 o2)).
Proof.
have [hos|hos] := boolP (onesided o1 o2); last first.
- (* trivial clause *)
  have -> : cl_mgt o1 o2 = empty_rclause2 by rewrite /cl_mgt (negbTE hos).
  apply: H_rhl => [||s0] /=.
  + exact: (rcl2_post_pos_empty None None).
  + exact: (rcl2_post_mono_empty None None).
  apply: (H_Weaken _ _ _ _ (fun _ => 0%E) _ _ _
            (mg2 (obody ps o1) (obody ps o2) (fun _ => 0%E) _)).
  + by move=> m; rewrite /rmass /= /empty_rpostcondition2.
  + by move=> m; exact: lexx.
  + by move=> m; rewrite /bound /empty_rprecondition2; case: ifP => _; exact: leey.
  by move=> m; rewrite /rmass /empty_rpostcondition2.
have -> : cl_mgt o1 o2 = ((fun _ => 0%E), barrier o1 o2) by rewrite /cl_mgt hos.
case: o1 o2 hos => [p1|] [p2|] //= _.
- (* (Some p1, None) *)
  apply: H_rhl => [||s0]; [exact: barrier_pos | exact: barrier_mono |].
  apply: rel_complete_L => [m|]; first exact: barrier_pos.
  apply/(erhl_skipR_iff _ _ _ (fun m => barrier_pos _ _ _ _ _ _)) => m1 m2.
  rewrite /bound; case: eqP => [<-|_]; last exact: leey.
  have h0 : forall a,
      (rmass ps (ps p1) skip (barrier (Some p1) None) (m1, m2) (a, m2) = 0)%E.
  + by move=> a; rewrite /rmass /barrier /= !lexx.
  by rewrite (expectation_eq _ h0) expectation0.
- (* (None, Some p2) *)
  apply: H_rhl => [||s0]; [exact: barrier_pos | exact: barrier_mono |].
  apply: rel_complete_R => [m|]; first exact: barrier_pos.
  apply: erhl_oneR => [m|m1 m2]; first exact: barrier_pos.
  rewrite /bound; case: eqP => [<-|_]; last exact: leey.
  have h0 : forall b,
      (rmass ps skip (ps p2) (barrier None (Some p2)) (m1, m2) (m1, b) = 0)%E.
  + by move=> b; rewrite /rmass /barrier /= !lexx.
  by rewrite (expectation_eq _ h0) expectation0.
Qed.

(* -------------------------------------------------------------------- *)
(* From the most-general contract to any contract environment            *)

Lemma lift_cl_mgt cl f c d (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  derivable ps cl_mgt f c d g -> derivable ps cl f c d g.
Proof.
move=> hg hd; apply: H_krhl.
apply: (@H_rec ps f (fun _ _ _ => g) c d cl_mgt cl).
- exact: cl_mgt_pre_pos.
- exact: cl_mgt_post_pos.
- exact: cl_mgt_skip_valid.
- exact: cl_mgt_bodies.
apply: H_rhl => [m0 r1 r2 m|r1 r1' r2 r2' _ _ m0 m|s0]; [exact: hg | exact: lexx |].
apply: (H_Weaken _ _ f _ g _ _ hg hd) => m; last exact: lexx.
by rewrite /bound; case: ifP => _; [exact: lexx | exact: leey].
Qed.

(* Paper Thm 4.5, for any contract environment.                         *)
Theorem erhl2_complete_oneL cl c f (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  erhl_ ps f c skip g -> derivable ps cl f c skip g.
Proof. by move=> hg hv; apply: lift_cl_mgt => //; exact: rel_complete_L. Qed.

Theorem erhl2_complete_oneR cl c f (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  erhl_ ps f skip c g -> derivable ps cl f skip c g.
Proof. by move=> hg hv; apply: lift_cl_mgt => //; exact: rel_complete_R. Qed.

(* Paper Lemma 4.6, for any contract environment.                       *)
Theorem erhl2_mg2 cl c d (g : rcond) :
  (forall m, (0 <= g m)%E) ->
  derivable ps cl
    (fun m => \E_(ssem_ ps c m.1) [fun a => \E_(ssem_ ps d m.2) [fun b => g (a, b)]])
    c d g.
Proof. by move=> hg; apply: lift_cl_mgt => //; exact: mg2. Qed.

(* One-sided completeness for mass-observing posts.                     *)
Theorem kerhl2_complete_oneL cl c f (g : rcond2m) :
  rcond2_pos g -> rcond2_mono g ->
  kerhl2_ ps f c skip g -> derivable2 ps cl f c skip g.
Proof.
move=> hp hm hv.
apply: (@H_rec ps f g c skip cl_mgt cl).
- exact: cl_mgt_pre_pos.
- exact: cl_mgt_post_pos.
- exact: cl_mgt_skip_valid.
- exact: cl_mgt_bodies.
apply: H_rhl => // s0; apply: rel_complete_L => [m|]; first exact: hp.
by move/kerhl2_erhl: hv; apply.
Qed.

(* -------------------------------------------------------------------- *)
(* Main completeness theorem (paper Thm 4.7, hence Thm 6.1(2))          *)

Lemma expectationD_ge0 {T : choiceType} (d : R.-pmf T) (F1 F2 : T -> \bar R) :
  (forall x, (0 <= F1 x)%E) -> (forall x, (0 <= F2 x)%E) ->
  \E_(d) [fun x => (F1 x + F2 x)%E] = (\E_(d) [F1] + \E_(d) [F2])%E.
Proof.
move=> h1 h2; rewrite !expectation_pmfE -esumD.
+ by move=> x _; apply: mule_ge0; [exact: h1 | rewrite lee_fin subpmf_ge0].
+ by move=> x _; apply: mule_ge0; [exact: h2 | rewrite lee_fin subpmf_ge0].
by apply: eq_esum => x _; rewrite (ge0_muleDl _ (h1 x) (h2 x)).
Qed.

Lemma expectation_cst1 {T : choiceType} (d : R.-pmf T) (k : \bar R) :
  dweight d = 1 -> \E_(d) [fun _ => k] = k.
Proof.
move=> w; have h := expectation_pmf_cst d k.
by rewrite w mul1e in h; exact: h.
Qed.

(* The paper's hypothesis on [⊕]: it commutes with expectations of     *)
(* non-negative functions under full distributions.                     *)
Definition op_expect (op : \bar R -> \bar R -> \bar R) :=
  forall (T : choiceType) (mu : R.-pmf T) (F1 F2 : T -> \bar R),
    dweight mu = 1 -> (forall t, (0 <= F1 t)%E) -> (forall t, (0 <= F2 t)%E) ->
    \E_(mu) [fun t => op (F1 t) (F2 t)] = op (\E_(mu) [F1]) (\E_(mu) [F2]).

Definition op_ge0 (op : \bar R -> \bar R -> \bar R) :=
  forall x y, (0 <= x)%E -> (0 <= y)%E -> (0 <= op x y)%E.

Section Op.
Variables (op : \bar R -> \bar R -> \bar R) (hop : op_expect op).
Variable (hop0 : op_ge0 op).

(* Every star-coupling of full distributions is a coupling, so a        *)
(* separable post has the expectation [E_D1[psi] ⊕ E_D2[chi]].          *)
Lemma espe_full_op (D1 D2 : Distr M) nu (psi chi : M -> \bar R) :
  dweight D1 = 1 -> dweight D2 = 1 ->
  (forall a, (0 <= psi a)%E) -> (forall b, (0 <= chi b)%E) ->
  scoupling D1 D2 nu ->
  \E_(nu) [rstar (fun m' : rmem => op (psi m'.1) (chi m'.2))]
  = op (\E_(D1) [psi]) (\E_(D2) [chi]).
Proof.
move=> w1 w2 hp hc hnu.
pose P1 (o : option M) := if o is Some a then psi a else 0%E.
pose P2 (o : option M) := if o is Some b then chi b else 0%E.
have hP1 : forall o, (0 <= P1 o)%E by case=> [a|] /=; [exact: hp | exact: lexx].
have hP2 : forall o, (0 <= P2 o)%E by case=> [b|] /=; [exact: hc | exact: lexx].
have -> : \E_(nu) [rstar (fun m' : rmem => op (psi m'.1) (chi m'.2))]
        = \E_(nu) [fun q => op ((P1 \o fst) q) ((P2 \o snd) q)].
+ apply: mem_expectation => -[[a|] [b|]] hq //;
    have := scoupling_full_supp _ _ _ w1 w2 hnu _ hq; done.
rewrite (hop _ _ _ _ (dweight_scoupling _ _ _ hnu) (fun q => hP1 _) (fun q => hP2 _)).
rewrite -(expectation_dmargin _ _ hP1) -(expectation_dmargin _ _ hP2).
rewrite (proj1 hnu) (proj2 hnu).
by rewrite (espe_dstar _ _ hP1) // (espe_dstar _ _ hP2).
Qed.

(* The pre-expectation of the two-sided most-general judgment, for a    *)
(* separable post and full output distributions.                         *)
Lemma mg2_op (D1 D2 : Distr M) (psi chi : M -> \bar R) :
  dweight D1 = 1 -> dweight D2 = 1 ->
  (forall a, (0 <= psi a)%E) -> (forall b, (0 <= chi b)%E) ->
  \E_(D1) [fun a => \E_(D2) [fun b => op (psi a) (chi b)]]
  = op (\E_(D1) [psi]) (\E_(D2) [chi]).
Proof.
move=> w1 w2 hp hc.
have e1 : (fun a => \E_(D2) [fun b => op (psi a) (chi b)])
          =1 (fun a => op (psi a) (\E_(D2) [chi])).
+ move=> a; rewrite (hop _ D2 (fun _ => psi a) chi w2 (fun _ => hp a) hc).
  by rewrite (expectation_cst1 _ _ w2).
rewrite (expectation_eq _ e1).
rewrite (hop _ D1 psi (fun _ => \E_(D2) [chi]) w1 hp
           (fun _ => ge0_expectation _ _ hc)).
by rewrite (expectation_cst1 _ _ w1).
Qed.

(* (3) => (1), for any contract environment.                            *)
Theorem erhl2_complete_op cl c d f (psi chi : M -> \bar R) :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  (forall a, (0 <= psi a)%E) -> (forall b, (0 <= chi b)%E) ->
  (forall m : rmem,
     (op (\E_(ssem_ ps c m.1) [psi]) (\E_(ssem_ ps d m.2) [chi]) <= f m)%E) ->
  derivable ps cl f c d (fun m' : rmem => op (psi m'.1) (chi m'.2)).
Proof.
move=> hc hd hp hq h.
have hg : forall m' : rmem, (0 <= op (psi m'.1) (chi m'.2))%E.
+ by move=> m'; apply: hop0; [exact: hp | exact: hq].
apply: (H_Weaken _ _ _ _ (fun m' : rmem => op (psi m'.1) (chi m'.2)) _ _ hg
          (erhl2_mg2 cl c d _ hg)) => m; last exact: lexx.
rewrite /= (mg2_op _ _ _ _ (hc m.1 isT) (hd m.2 isT) hp hq).
exact: h.
Qed.

(* Paper Thm 4.7: for AST programs,                                     *)
(*   (1) derivable  <->  (2) valid  <->  (3) E_c[psi] ⊕ E_d[chi] <= f.  *)
Theorem thm_4_7_op c d f (psi chi : M -> \bar R) :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  (forall a, (0 <= psi a)%E) -> (forall b, (0 <= chi b)%E) ->
  let g := fun m' : rmem => op (psi m'.1) (chi m'.2) in
  (derivable ps rcl2_empty f c d g <-> erhl_ ps f c d g) /\
  (erhl_ ps f c d g <->
     forall m : rmem,
       (op (\E_(ssem_ ps c m.1) [psi]) (\E_(ssem_ ps d m.2) [chi]) <= f m)%E).
Proof.
move=> hc hd hp hq g.
have hg : forall m', (0 <= g m')%E.
+ by move=> m'; apply: hop0; [exact: hp | exact: hq].
have h23 : erhl_ ps f c d g ->
    forall m : rmem,
      (op (\E_(ssem_ ps c m.1) [psi]) (\E_(ssem_ ps d m.2) [chi]) <= f m)%E.
+ move=> hv m; case: (hv m) => nu hnu hle.
  by rewrite -(espe_full_op _ _ _ _ _ (hc m.1 isT) (hd m.2 isT) hp hq hnu).
have h31 := erhl2_complete_op rcl2_empty c d f psi chi hc hd hp hq.
split; split=> [h|h].
- exact: (erhl2_sound0 ps _ _ _ _ hg h).
- exact: (h31 (h23 h)).
- exact: h23.
by apply: (erhl2_sound0 ps _ _ _ _ hg); exact: h31.
Qed.

End Op.

(* -------------------------------------------------------------------- *)
(* The instance [⊕ := +]                                                 *)

Lemma op_expect_add : op_expect (fun x y => (x + y)%E).
Proof. by move=> T mu F1 F2 _ h1 h2; exact: expectationD_ge0. Qed.

Lemma op_ge0_add : op_ge0 (fun x y => (x + y)%E).
Proof. by move=> x y hx hy; exact: adde_ge0. Qed.

Lemma espe_full_sum (D1 D2 : Distr M) nu (psi chi : M -> \bar R) :
  dweight D1 = 1 -> dweight D2 = 1 ->
  (forall a, (0 <= psi a)%E) -> (forall b, (0 <= chi b)%E) ->
  scoupling D1 D2 nu ->
  \E_(nu) [rstar (fun m' : rmem => (psi m'.1 + chi m'.2)%E)]
  = (\E_(D1) [psi] + \E_(D2) [chi])%E.
Proof. exact: (espe_full_op _ op_expect_add). Qed.

Theorem erhl2_complete_sum cl c d f (psi chi : M -> \bar R) :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  (forall a, (0 <= psi a)%E) -> (forall b, (0 <= chi b)%E) ->
  (forall m : rmem,
     (\E_(ssem_ ps c m.1) [psi] + \E_(ssem_ ps d m.2) [chi] <= f m)%E) ->
  derivable ps cl f c d (fun m' : rmem => (psi m'.1 + chi m'.2)%E).
Proof. exact: (erhl2_complete_op _ op_expect_add op_ge0_add). Qed.

(* Paper Thm 4.7 with [⊕ := +].                                         *)
Theorem thm_4_7 c d f (psi chi : M -> \bar R) :
  lossless_ps ps predT c -> lossless_ps ps predT d ->
  (forall a, (0 <= psi a)%E) -> (forall b, (0 <= chi b)%E) ->
  let g := fun m' : rmem => (psi m'.1 + chi m'.2)%E in
  (derivable ps rcl2_empty f c d g <-> erhl_ ps f c d g) /\
  (erhl_ ps f c d g <->
     forall m : rmem,
       (\E_(ssem_ ps c m.1) [psi] + \E_(ssem_ ps d m.2) [chi] <= f m)%E).
Proof. exact: (thm_4_7_op _ op_expect_add op_ge0_add). Qed.

End Complete.

End erhl2.

(* ==================================================================== *)
(* Next steps                                                            *)
(* ==================================================================== *)
(* Done: soundness ([erhl2_sound], [erhl2_sound_lim]), one-sided and      *)
(* two-sided completeness ([erhl2_complete_oneL/R], [erhl2_mg2]),          *)
(* Thm 4.7 for a generic [⊕] ([thm_4_7_op]), and the Section 5            *)
(* applications Thm 5.3, Cor 5.4, 5.6, 5.8 (erhl2_app.v), all with        *)
(* recursive procedures.  Remaining, in the agreed order:                  *)
(*                                                                        *)
(* 1. Kantorovich distance (paper Lemma 5.10, Thm 5.11, Thm 5.12).        *)
(*    - Define [W1 δ d1 d2] (infimum of [E_ν[δ]] over couplings) and      *)
(*      1-Lipschitz functions [Lip1 δ f].                                  *)
(*    - Normalise [f] to [0, h] (the metric is bounded by [h]) so the     *)
(*      post [f⟨1⟩ - f⟨2⟩ + h] splits as [ψ := f], [χ := h - f], both     *)
(*      non-negative; then [thm_4_7] (or [thm_4_7_op]) applies.            *)
(*    - Weak duality ([E_c f - E_d f <= E_ν[δ]] for any coupling) gives   *)
(*      the completeness direction (W1 <= φ  ==>  derivable) and Lemma    *)
(*      5.10 (upper bound from soundness).  Short.                        *)
(*    - Strong duality (no gap, Kantorovich-Rubinstein) is only needed    *)
(*      for derivable ==> W1 <= φ.  Separate project: finite supports via  *)
(*      LP / min-cost-flow duality, then countable supports by            *)
(*      approximation (as strassen/strassen.v does with [dcompact2]).      *)
(*                                                                        *)
(* 2. Soundness for posts that read the output masses.                    *)
(*    [kerhl2_sound] only covers mass-free posts.  Level-n posts          *)
(*    [g_n := post m (masses_n)] increase to [g_∞] for mass-monotone      *)
(*    posts; prove a variant [psharp_dlim_mono] of [psharp_dlim]:          *)
(*    Fatou with a shift ([E_ν0[g_k] <= liminf_n E_νn[g_n]] for k <= n),  *)
(*    then monotone convergence ([esum_esup_comm]).  Needs a              *)
(*    left-continuity hypothesis on posts in the masses ([rcond2_lcont]); *)
(*    the barrier contract [cl_mgt] satisfies it.                         *)
(*                                                                        *)
(* 3. Research: [H_Strassen] inside procedure-body proofs.  Currently its *)
(*    premises must be derived in [rcl2_empty]; the unrestricted rule is  *)
(*    unsound on sub-distributions, and at level n the slack (termination *)
(*    deficit) accumulates through [H_rec] unfoldings (~ n * deficit_n).   *)
(*    - First look for a counterexample (heavy-tailed AST recursion, e.g. *)
(*      a symmetric random walk as a recursive procedure).                *)
(*    - Conjecture: sound for positive AST (finite expected recursion     *)
(*      depth), since then n * P(depth > n) -> 0; prove by carrying a     *)
(*      slack [K * deficit_n] in the [soundness_n] motive.                *)
(*                                                                        *)
(* Housekeeping:                                                          *)
(*  - move generic lemmas ([pthin], [bind_pthin], [psharp_dom_mono],      *)
(*    [expectationD_ge0], [expectation_cst1], [ge0_expectation]) to       *)
(*    star.v / erhl_stmt.v / subpmf_ext.v;                                *)
(*  - port erhl.v's derived right-sided rules to erhl2;                   *)
(*  - optionally prove [tvd d1 d2 = 1/2 * \sum_a |d1 a - d2 a|] for full  *)
(*    distributions (erhl2_app.v);                                        *)
(*  - document the paper-to-Coq mapping (Thm 4.3 -> [erhl2_sound],       *)
(*    Thm 4.5 -> [erhl2_complete_oneL/R], Lemma 4.6 -> [erhl2_mg2],       *)
(*    Thm 4.7 / 6.1(2) -> [thm_4_7_op], Thm 5.3 -> [thm_5_3], ...).        *)
(* ==================================================================== *)
