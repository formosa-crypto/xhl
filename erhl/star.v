From HB                 Require Import structures.
From mathcomp           Require Import boot order algebra.
From mathcomp.classical Require Import boolp classical_sets unstable.
From mathcomp.reals     Require Import reals constructive_ereal.
From mathcomp.analysis  Require Import esum ereal subpmf.
From mathcomp.analysis  Require Import probability_measure random_variable.
From mathcomp.analysis  Require Import sequences normedtype topology.
From mathcomp           Require finmap.
From xhl                Require Import misc esum_ext subpmf_ext.
From xhl.pwhile         Require Import notations inhabited mem pwhile psemantic passn range.
From xhl.prhl           Require Import prhl.
From xhl.ehl            Require Import ehl_stmt.
From xhl.strassen       Require Import deficiency.

Import GRing.Theory Order.Theory Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope syn_scope.
Local Open Scope mem_scope.
Local Open Scope sem_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_dual_scope.

#[local] Open Scope order_scope.
#[local] Open Scope ring_scope.
#[local] Open Scope subpmf_scope.

Section Star.
Context {R : realType}.

Local Notation Distr T := (R.-pmf T%type).

(* ==================================================================== *)
(* Star-extension of a sub-distribution                                  *)
(*                                                                      *)
(*   d^*(Some a) = d a       d^*(None) = 1 - |d|                        *)
(*                                                                      *)
(* [None] plays the role of the paper's distinguished element [*].       *)
(* ==================================================================== *)
Section DStar.
Context {A : choiceType}.

Implicit Types (d : Distr A).

Definition dstar_fun d (o : option A) : R :=
  if o is Some a then d a else 1 - dweight d.

Lemma ge0_dstar_fun d o : 0 <= dstar_fun d o.
Proof. by case: o => [a|] /=; [exact: subpmf_ge0 | rewrite subr_ge0 pmf_prob_le1]. Qed.

Lemma summable_dstar_fun d : esummable [set: option A] (EFin \o dstar_fun d).
Proof. by apply: esummable_optionT; exact: (@subpmf_summable _ _ d). Qed.

Lemma esum_dstar_fun d : esum [set: option A] (EFin \o dstar_fun d) = 1%E.
Proof.
rewrite (esum_option (summable_dstar_fun d)).
have -> : (EFin \o dstar_fun d) \o some = EFin \o d by [].
have -> : esum [set: A] (EFin \o d) = (dweight d)%:E.
+ by rewrite pmf_prob_predT fineK // (esummable_esum_fin_num (@subpmf_summable _ _ d)).
by rewrite /= -EFinD addrC subrK.
Qed.

Lemma le1_dstar_fun d : (esum [set: option A] (EFin \o dstar_fun d) <= 1)%E.
Proof. by rewrite esum_dstar_fun. Qed.

HB.instance Definition _ d :=
  @isSubPmf.Build R (option A) (dstar_fun d)
    (ge0_dstar_fun d) (summable_dstar_fun d) (le1_dstar_fun d).

Definition dstar d := @locked (Distr (option A)) (dstar_fun d).

Lemma dstarE d o : dstar d o = dstar_fun d o.
Proof. by unlock dstar. Qed.

Lemma dstar_someE d a : dstar d (Some a) = d a.
Proof. by rewrite dstarE. Qed.

Lemma dstar_noneE d : dstar d None = 1 - dweight d.
Proof. by rewrite dstarE. Qed.

Lemma dweight_dstar d : dweight (dstar d) = 1.
Proof.
rewrite pmf_prob_predT.
have -> : esum [set: option A] (EFin \o dstar d)
        = esum [set: option A] (EFin \o dstar_fun d).
+ by apply: eq_esum => o _; rewrite /= dstarE.
by rewrite esum_dstar_fun.
Qed.

(* Lemma 3.4: on full distributions, [dstar] is the identity.            *)
Lemma dstar_full d : dweight d = 1 -> dstar d None = 0.
Proof. by move=> h; rewrite dstar_noneE h subrr. Qed.

Lemma cvg_dstar_dlim (mu : nat -> Distr A) :
  (forall n p, (n <= p)%N -> mu n <=1 mu p) ->
  forall a, ((fun n => dstar (mu n) a) @ \oo --> dstar (pmf_lim mu) a)%classic.
Proof.
move=> hmono [x|].
+ have -> : ((fun n => dstar (mu n) (Some x)) @ \oo) = ((fun n => mu n x) @ \oo).
  - by apply: near_eq_cvg_eq; apply: nearW => n; rewrite dstar_someE.
  rewrite dstar_someE; apply: cvg_dlim_pt.
  apply: nondecreasing_is_cvgn; first by move=> n p le; exact: hmono.
  by exists 1 => _ [n _ <-]; exact: subpmf_le1.
have -> : ((fun n => dstar (mu n) None) @ \oo)
        = ((fun n => 1 - dweight (mu n)) @ \oo).
+ by apply: near_eq_cvg_eq; apply: nearW => n; rewrite dstar_noneE.
rewrite dstar_noneE.
by apply: cvgnB; [exact: cvg_cst | exact: cvg_dweight_dlim].
Qed.

End DStar.

Lemma eq_dstar {T : choiceType} {d d' : Distr T} : d =1 d' -> dstar d = dstar d'.
Proof. by move/subpmf_eqP ->. Qed.

(* ==================================================================== *)
(* [dstar] is a monad morphism  D -> D o option.                         *)

Lemma dweight_dlet {A B : choiceType} (d : Distr A) (t : A -> Distr B) :
  dweight (\bind_(a <- d) t a) = \E_[d] (fun a => dweight (t a)).
Proof. exact: pmf_prob_bind. Qed.

Lemma pmf_bind_dstar {A B : choiceType} (d : Distr A) (f : option A -> Distr B) y :
  (\bind_(o <- dstar d) f o) y
  = (\bind_(a <- d) f (Some a)) y + (1 - dweight d) * f None y.
Proof.
by rewrite (pmf_bind_option _ _ (fun a => esym (dstar_someE d a))) dstar_noneE.
Qed.

Definition ostar {A B : choiceType} (t : A -> Distr B) (o : option A)
  : Distr (option B) :=
  if o is Some a then dstar (t a) else pmf_ret None.

Lemma dstar_dlet {A B : choiceType} (d : Distr A) (t : A -> Distr B) :
  \bind_(o <- dstar d) ostar t o = dstar (\bind_(a <- d) t a).
Proof.
apply/subpmf_eqP => -[z|]; rewrite pmf_bind_dstar dstarE /=.
+ rewrite pmf_retE /= mulr0 addr0.
  rewrite -[LHS]pmf_prob_pred1 -[RHS]pmf_prob_pred1 !pmf_prob_bind.
  by apply: supp_eq_pmf_expectation => a _; rewrite !pmf_prob_pred1 dstar_someE.
rewrite pmf_retxx mulr1 dweight_dlet.
have -> : (\bind_(a <- d) dstar (t a)) None = \E_[d] (fun a => 1 - dweight (t a)).
+ rewrite pmf_bindE /pmf_expectation; congr fine; apply: eq_esum => a _.
  by rewrite dstar_noneE mulrC.
rewrite (pmf_expectationB (f := fun=> 1) (g := fun a => dweight (t a))).
+ exact: pmf_esummable_cst.
+ apply: bounded_pmf_esummable; exists 1 => a.
  by rewrite ger0_norm ?pmf_prob_ge0 ?pmf_prob_le1.
by rewrite pmf_expectation_cst mulr1 addrC addrA subrK.
Qed.

Lemma dstar_dunit {A : choiceType} (a : A) : dstar (pmf_ret a) = pmf_ret (Some a).
Proof.
apply/subpmf_eqP => -[b|]; rewrite dstarE /=; first by rewrite !pmf_retE.
by rewrite pmf_prob_ret /= subrr pmf_retE.
Qed.

Lemma dstar_dmargin {A B : choiceType} (h : A -> B) (d : Distr A) :
  pmf_margin (omap h) (dstar d) = dstar (pmf_margin h d).
Proof.
rewrite /pmf_margin -(dstar_dlet d (fun a => pmf_ret (h a))).
apply: eq_in_dlet => //; case=> [a|] _ //=.
by rewrite dstar_dunit.
Qed.

Lemma dstar_dnull {A : choiceType} : dstar (@pmf_zero R A) = pmf_ret None.
Proof.
apply/subpmf_eqP => -[a|]; rewrite dstarE /=.
+ by rewrite pmf_zeroE pmf_retE.
by rewrite dweight_pmf_zero subr0 pmf_retxx.
Qed.

Lemma pr_dstar {T : choiceType} (d : Distr T) (E : pred T) :
  \P_[dstar d] [pred o | if o is Some a then E a else false] = \P_[d] E.
Proof.
have prM (U : choiceType) (mu : Distr U) (P : pred U) :
    \P_[mu] P = pmf_margin P mu true.
+ rewrite -[RHS]pmf_prob_pred1 pmf_prob_margin.
  by apply: eq_pmf_prob => x; rewrite !inE eqb_id.
by rewrite !prM /pmf_margin pmf_bind_dstar pmf_retE /= mulr0 addr0.
Qed.

(* ==================================================================== *)
(* Star-couplings (Definition 3.3)                                       *)
(*                                                                      *)
(* Contrast with [prhl.iscoupling]: a star-coupling is a *full*          *)
(* distribution on [option A * option B] whose marginals are the         *)
(* star-extensions, so the two programs need not terminate with the      *)
(* same probability.                                                     *)
(* ==================================================================== *)
Section SCoupling.
Context {A B : choiceType}.

Definition scoupling (d1 : Distr A) (d2 : Distr B)
    (nu : Distr (option A * option B)%type) :=
  pmf1 nu = dstar d1 /\ pmf2 nu = dstar d2.

Lemma scoupling_eq (d1 d1' : Distr A) (d2 d2' : Distr B) nu :
  d1 =1 d1' -> d2 =1 d2' -> scoupling d1 d2 nu -> scoupling d1' d2' nu.
Proof.
by move=> e1 e2 [h1 h2]; split; [rewrite h1 (eq_dstar e1) | rewrite h2 (eq_dstar e2)].
Qed.

(* Every pair of sub-distributions admits a star-coupling: the product   *)
(* of the two star-extensions.  Used for Lemma 4.6 and to show that      *)
(* validity is never vacuous.                                           *)
Definition dprod {T U : choiceType} (m1 : Distr T) (m2 : Distr U) :=
  \bind_(x <- m1) (\bind_(y <- m2) pmf_ret (x, y)).

Lemma dfst_dprod {T U : choiceType} (m1 : Distr T) (m2 : Distr U) :
  dweight m2 = 1 -> pmf1 (dprod m1 m2) = m1.
Proof.
move=> w2.
have inner : forall y : T, pmf_margin fst (\bind_(t <- m2) pmf_ret (y, t)) = pmf_ret y.
+ move=> y; rewrite dmargin_dlet.
  have -> : \bind_(t <- m2) pmf_margin fst (pmf_ret (y, t)) = \bind_(_ <- m2) pmf_ret y.
  - by apply: eq_in_dlet => // t _; rewrite dmargin_dunit.
  by apply/subpmf_eqP => z; rewrite pmf_bindC w2 mul1r.
rewrite /dprod dmargin_dlet.
have -> : \bind_(y <- m1) pmf_margin fst (\bind_(t <- m2) pmf_ret (y, t))
        = \bind_(y <- m1) pmf_ret y.
+ by apply: eq_in_dlet => // y _; exact: inner.
by rewrite dlet_dunit_id.
Qed.

Lemma dsnd_dprod {T U : choiceType} (m1 : Distr T) (m2 : Distr U) :
  dweight m1 = 1 -> pmf2 (dprod m1 m2) = m2.
Proof.
move=> w1.
have inner : forall y : T, pmf_margin snd (\bind_(t <- m2) pmf_ret (y, t)) = m2.
+ move=> y; rewrite dmargin_dlet.
  have -> : \bind_(t <- m2) pmf_margin snd (pmf_ret (y, t)) = \bind_(t <- m2) pmf_ret t.
  - by apply: eq_in_dlet => // t _; rewrite dmargin_dunit.
  by rewrite dlet_dunit_id.
rewrite /dprod dmargin_dlet.
have -> : \bind_(y <- m1) pmf_margin snd (\bind_(t <- m2) pmf_ret (y, t))
        = \bind_(_ <- m1) m2.
+ by apply: eq_in_dlet => // y _; exact: inner.
by apply/subpmf_eqP => y; rewrite pmf_bindC w1 mul1r.
Qed.

Lemma scoupling_prod (d1 : Distr A) (d2 : Distr B) :
  scoupling d1 d2 (dprod (dstar d1) (dstar d2)).
Proof.
by split; [apply: dfst_dprod | apply: dsnd_dprod]; exact: dweight_dstar.
Qed.

Lemma exists_scoupling (d1 : Distr A) (d2 : Distr B) :
  exists nu, scoupling d1 d2 nu.
Proof. by exists (dprod (dstar d1) (dstar d2)); exact: scoupling_prod. Qed.

Lemma scoupling_dunit (a : A) (b : B) :
  scoupling (pmf_ret a) (pmf_ret b) (pmf_ret (Some a, Some b)).
Proof. by split; rewrite dmargin_dunit /= dstar_dunit. Qed.

Definition slift (nu : Distr (A * B)%type) : Distr (option A * option B)%type :=
  pmf_margin (fun o => if o is Some p then (Some p.1, Some p.2) else (None, None))
          (dstar nu).

Lemma scoupling_slift (d1 : Distr A) (d2 : Distr B) nu :
  iscoupling d1 d2 nu -> scoupling d1 d2 (slift nu).
Proof.
have e1 : (fun o : option (A * B)%type =>
    fst (if o is Some p then (Some p.1, Some p.2) else (None, None)))
  =1 omap fst by case.
have e2 : (fun o : option (A * B)%type =>
    snd (if o is Some p then (Some p.1, Some p.2) else (None, None)))
  =1 omap snd by case.
case=> h1 h2; split; rewrite /slift dmargin_comp /comp.
+ by rewrite (eq_dmargin _ e1) dstar_dmargin h1.
by rewrite (eq_dmargin _ e2) dstar_dmargin h2.
Qed.

End SCoupling.

Lemma scoupling_supp2 {C : choiceType} (mu : Distr C) (m2 : C)
    (nu : Distr (option C * option C)%type) :
  scoupling mu (pmf_ret m2) nu -> forall p, p \in supp nu -> p.2 = Some m2.
Proof.
case=> _ h2 p hp; apply/eqP; apply: contraT => hne.
have h0 : pmf2 nu p.2 = 0.
+ by rewrite h2 dstar_dunit pmf_retE eq_sym (negbTE hne).
have hle := le_dsnd nu p; rewrite h0 in hle.
have hz : nu p = 0 by apply/eqP; rewrite eq_le hle subpmf_ge0.
by move: hp; rewrite mem_supp hz eqxx.
Qed.

Lemma scoupling_dmargin {C: choiceType} (d1 d2 : Distr C)
    (nu : Distr (option C * option C)%type) (k1 k2 : C -> C) :
  scoupling d1 d2 nu ->
  scoupling (pmf_margin k1 d1) (pmf_margin k2 d2)
            (pmf_margin (fun p => (omap k1 p.1, omap k2 p.2)) nu).
Proof.
case=> h1 h2; split; rewrite dmargin_comp /comp.
+ have -> : (fun p : option C * option C => (omap k1 p.1, omap k2 p.2).1)
          = omap k1 \o fst by [].
  by rewrite -dmargin_comp h1 dstar_dmargin.
have -> : (fun p : option C * option C => (omap k1 p.1, omap k2 p.2).2)
        = omap k2 \o snd by [].
by rewrite -dmargin_comp h2 dstar_dmargin.
Qed.

(* Star-couplings are full distributions. *)
Lemma dweight_scoupling {C: choiceType} (d1 d2 : Distr C)
    (nu : Distr (option C * option C)%type) :
  scoupling d1 d2 nu -> dweight nu = 1.
Proof.
case=> h1 _; have := dweight_dstar d1; rewrite -h1 (pmf_prob_margin predT fst nu).
by rewrite (eq_pmf_prob (B := predT)).
Qed.

Lemma scoupling_full_supp {C: choiceType} (D1 D2 : Distr C)
    (nu : Distr (option C * option C)%type) :
  dweight D1 = 1 -> dweight D2 = 1 -> scoupling D1 D2 nu ->
  forall p, p \in supp nu ->
    (if p is (Some _, Some _) then true else false).
Proof.
move=> w1 w2 hnu.
have hz1 : forall b, nu (None, b) = 0.
+ move=> b; apply/eqP; rewrite eq_le subpmf_ge0 andbT.
  by have := le_dfst nu (None, b); rewrite (proj1 hnu) /= (dstar_full D1 w1).
have hz2 : forall a, nu (a, None) = 0.
+ move=> a; apply/eqP; rewrite eq_le subpmf_ge0 andbT.
  by have := le_dsnd nu (a, None); rewrite (proj2 hnu) /= (dstar_full D2 w2).
case=> [[a|] [b|]] hin //.
+ have h : (Some a, @None C) \notin supp nu by apply/memNsuppP; exact: hz2.
  by rewrite hin in h.
+ have h : (@None C, Some b) \notin supp nu by apply/memNsuppP; exact: hz1.
  by rewrite hin in h.
have h : (@None C, @None C) \notin supp nu
  by apply/memNsuppP; exact: hz1.
by rewrite hin in h.
Qed.

Lemma espe_dstar {T : choiceType} (d : Distr T) (F : option T -> \bar R) :
  (forall o, (0 <= F o)%E) -> F None = 0%E ->
  \E_(dstar d) [F] = \E_(d) [F \o some].
Proof.
move=> hF hN; rewrite !expectation_pmfE.
have hge0 : forall o, (0 <= F o * (dstar d o)%:E)%E.
+ by move=> o; rewrite mule_ge0 // lee_fin subpmf_ge0.
rewrite (esum_option_ge0 hge0) hN mul0e adde0.
by apply: eq_esum => x _ /=; rewrite dstarE.
Qed.

Lemma scoupling_dlet {A B A' B' : choiceType}
    (d1 : Distr A) (d2 : Distr B) (nu : Distr (option A * option B)%type)
    (t1 : A -> Distr A') (t2 : B -> Distr B')
    (k : option A * option B -> Distr (option A' * option B')%type) :
  scoupling d1 d2 nu ->
  (forall p, pmf1 (k p) = ostar t1 p.1) ->
  (forall p, pmf2 (k p) = ostar t2 p.2) ->
  scoupling (\bind_(a <- d1) t1 a) (\bind_(b <- d2) t2 b) (\bind_(p <- nu) k p).
Proof.
case=> h1 h2 k1 k2; split; rewrite dmargin_dlet.
+ have -> : \bind_(p <- nu) pmf1 (k p) = \bind_(p <- nu) ostar t1 p.1.
  * by apply: eq_in_dlet => // p _; exact: k1.
  by rewrite -dlet_dmargin h1 dstar_dlet.
have -> : \bind_(p <- nu) pmf2 (k p) = \bind_(p <- nu) ostar t2 p.2.
+ by apply: eq_in_dlet => // p _; exact: k2.
by rewrite -dlet_dmargin h2 dstar_dlet.
Qed.

Lemma scoupling_swap {A B : choiceType}
    (d1 : Distr A) (d2 : Distr B) (nu : Distr (option A * option B)%type) :
  scoupling d1 d2 nu -> scoupling d2 d1 (pmf_swap nu).
Proof.
case=> h1 h2; split.
+ by apply/subpmf_eqP => o; rewrite pmf1_swap h2.
by apply/subpmf_eqP => o; rewrite pmf2_swap h1.
Qed.

End Star.
