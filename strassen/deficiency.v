(* -------------------------------------------------------------------- *)
From mathcomp Require Import boot order algebra finmap.
From mathcomp.classical Require Import boolp classical_sets fsbigop unstable.
From mathcomp.reals Require Import reals.
From mathcomp.analysis Require Import subpmf ereal esum.
From mathcomp.analysis Require Import sequences exp.

From xhl Require Import misc esum_ext subpmf_ext.
From xhl.strassen Require Import elift strassen.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Import GRing.Theory Num.Theory Order.Theory.

Local Open Scope ring_scope.
Local Open Scope subpmf_scope.

(* ==================================================================== *)
(* Strassen's theorem with deficiency, in *coupling* form.               *)
(*                                                                      *)
(* [strassen.Strassen] delivers an [elift], the Barthe-et-al. pair of    *)
(* witnesses, which looks weaker than a coupling with deficiency.  At    *)
(* [ε = 0] it is not: [elift_bnd] gives a witness pair additionally      *)
(* satisfying                                                           *)
(*                                                                      *)
(*   η.2 (Some a, b) <= η.1 (a, Some b) <= Ω 0 * η.2 (Some a, b)         *)
(*                                                                      *)
(* and [Ω 0 = 1] pinches those two bounds into an equality.  So both     *)
(* witnesses carry the *same* sub-distribution [θ] on [A * A], supported *)
(* on the relation; what is left over on each side is a residual, and    *)
(* because both [D1] and [D2] have weight 1 the two residuals have the   *)
(* *same* mass [r].  [edist] bounds [r] by [delta], and pairing the two  *)
(* residuals off against each other completes [θ] to a genuine coupling  *)
(* that misses the relation with probability at most [r <= delta].       *)
(*                                                                      *)
(* This is the only place where the sensitivity transform is pinned      *)
(* down: [Ω := expR].  Everything in elift.v / strassen.v stays generic. *)
(* ==================================================================== *)
Section Deficiency.
Context {R : realType}.

Local Notation distr T := (R.-pmf T%type).
Local Notation Om := (@expR R).

Context {A : choiceType}.
Context (D1 D2 : distr A) (Rl : rel A) (delta : R).

Hypothesis w1 : dweight D1 = 1.
Hypothesis w2 : dweight D2 = 1.
Hypothesis ge0_delta : 0 <= delta.
(* The image is spelled exactly as [strassen.imS] so that no conversion   *)
(* is needed here.                                                        *)
Hypothesis hM : forall M : pred A,
  \P_[D1] M <= \P_[D2] [pred y | `[< exists2 x, x \in M & Rl x y >]] + delta.

Let Sp : pred (A * A)%type := [pred p | Rl p.1 p.2].

(* -------------------------------------------------------------------- *)
(* [Strassen] at [ε := 0], [Ω := expR].                                  *)
Local Lemma mono_Sp X : \P_[D1] X <= Om 0 * \P_[D2] (imS Sp X) + delta.
Proof. by rewrite expR0 mul1r; exact: hM. Qed.

(* [Ω := expR]: the four hypotheses, discharged once and for all. *)
Local Lemma OmD : {morph Om : x y / x + y >-> x * y}.
Proof. exact: expRD. Qed.

Local Lemma Om0 : Om 0 = 1.
Proof. exact: expR0. Qed.

Local Lemma mono_Om : {mono Om : x y / x <= y >-> x <= y}.
Proof. exact: ler_expR. Qed.

Local Lemma gt0_Om : forall x, 0 < Om x.
Proof. exact: expR_gt0. Qed.

Local Lemma hlift : elift Om 0 delta D1 D2 Sp.
Proof. exact: (Strassen OmD Om0 mono_Om gt0_Om (lexx 0) ge0_delta mono_Sp). Qed.

Let eta := elift_bnd Om0 mono_Om gt0_Om (lexx 0) hlift.

Let hL : distr (A * option A)%type := (tag eta).1.
Let hR : distr (option A * A)%type := (tag eta).2.

(* [θ] is the common value of the two witnesses on [Some] x [Some].       *)
Let th (p : A * A) : R := hL (p.1, Some p.2).

Local Lemma thE a b : th (a, b) = hR (Some a, b).
Proof.
apply/eqP; rewrite eq_le /th /=; apply/andP; split.
+ by rewrite -[X in _ <= X]mul1r -expR0; exact: (exlift_leLR eta).
exact: (exlift_leRL eta).
Qed.

(* [th] is a slice of [hL] along an injective embedding, hence a sub-pmf.  *)
(* Following [subpmf]'s own [pmf_lim'] / [pmf_lim] shape, [th] stays the   *)
(* carrier and [thd] is the packed one, so that the mass of [th] and its   *)
(* two iterated sums are [dweight thd], [pmf1 thd] and [pmf2 thd].         *)
Local Lemma th_subpmf : subpmf_sum th.
Proof.
apply: (subpmf_sum_dom (mu := hL) (h := fun p => (p.1, Some p.2))) => //.
by move=> [a b] [a' b'] [-> ->].
Qed.

Let thd : distr (A * A)%type := mksubpmf th_subpmf.

Local Lemma thdE p : thd p = th p.
Proof. by []. Qed.

Let r2 b : R := hR (None, b).

Local Lemma ge0_th p : 0 <= th p.        Proof. exact: subpmf_ge0. Qed.
Local Lemma ge0_r2 b : 0 <= r2 b.        Proof. exact: subpmf_ge0. Qed.

(* -------------------------------------------------------------------- *)
(* Both witnesses are full distributions.                                *)
Local Lemma dfst_hL : pmf1 hL = D1.
Proof. by apply/subpmf_eqP => a; exact: (exlift_dfstL eta). Qed.

Local Lemma dsnd_hR : pmf2 hR = D2.
Proof. by apply/subpmf_eqP => b; exact: (exlift_dsndR eta). Qed.

Local Lemma w_hL : dweight hL = 1.
Proof. by rewrite -dweight_dfst dfst_hL. Qed.

Local Lemma w_hR : dweight hR = 1.
Proof. by rewrite -dweight_dsnd dsnd_hR. Qed.

(* -------------------------------------------------------------------- *)
(* The two residuals have the same mass: both equal [1 - |θ|].           *)
(* With [th] packed, the two iterated sums are the two marginals of [thd]  *)
(* and both collapse to [dweight thd]; the Fubini step that used to relate *)
(* them ([rsum_pair] / [rsum_pair_swap], with its two summability side     *)
(* conditions) is no longer needed.                                        *)
(* The two marginals of [thd] are the [Some] columns of [hL] and [hR]. *)
Local Lemma pmf2_thd b : pmf2 thd b = pmf2 hL (Some b).
Proof. by rewrite !pmf2E. Qed.

Local Lemma pmf1_thd a : pmf1 thd a = pmf1 hR (Some a).
Proof. by rewrite !pmf1E; congr fine; apply: eq_esum => b _; rewrite -thE. Qed.

Local Lemma mass_r1 : dweight thd + pmf2 hL None = 1.
Proof. by rewrite -dweight_dsnd -(dweight_option pmf2_thd) dweight_dsnd w_hL. Qed.

Local Lemma mass_r2 : dweight thd + pmf1 hR None = 1.
Proof. by rewrite -dweight_dfst -(dweight_option pmf1_thd) dweight_dfst w_hR. Qed.

Local Lemma sum_r12 : pmf2 hL None = pmf1 hR None.
Proof. by apply: (addrI (dweight thd)); rewrite mass_r1 mass_r2. Qed.

(* -------------------------------------------------------------------- *)
(* The residual mass is at most [delta]: [deliftL hL] puts mass [r] on   *)
(* the slice [_ x {None}] while [deliftR hR], whose second component is  *)
(* always [Some], puts none there.                                      *)
(* [rr] is a marginal of [hL], not a bare sum: [r1] is the [None] column of *)
(* [hL], so its total mass is [pmf2 hL None].                               *)
Let rr := pmf2 hL None.

Local Lemma ge0_rr : 0 <= rr.
Proof. exact: subpmf_ge0. Qed.

Local Lemma rr_le : rr <= delta.
Proof.
have hrefl := @edist_le R Om gt0_Om _ 0 delta (deliftL hL) (deliftR hR) (lexx 0).
move/hrefl: (exlift_edist eta) => h.
pose Sn : pred (option A * option A)%type := [pred p | p.2 == None].
have e2 : \P_[deliftR hR] Sn = 0.
+ rewrite /deliftR pmf_prob_margin; apply: pmf_prob_eq0 => q _.
  by rewrite !inE.
have := h Sn; rewrite e2 mulr0 add0r /deliftL pmf_prob_margin => hle.
rewrite /rr -(pmf_prob_pred1 (pmf2 hL) None) pmf_prob_margin.
by apply: (le_trans _ hle); apply: le_mem_pmf_prob => q _; rewrite !inE.
Qed.

(* -------------------------------------------------------------------- *)
(* The normalised right residual.  When [rr = 0] the convention          *)
(* [0^-1 = 0] makes [nu2] the null distribution, which is harmless: the  *)
(* [None] branch then has no mass ([supp_eq_pmf_bind] below).                  *)
Let n2 (b : A) : R := rr^-1 * r2 b.

Local Lemma isd_n2 : subpmf_sum n2.
Proof.
split=> [b|J uJ]; first by rewrite mulr_ge0 // invr_ge0 ge0_rr.
rewrite /n2 -mulr_sumr; case: (eqVneq rr 0) => [->|rn0].
+ by rewrite invr0 mul0r.
have hs : \sum_(j <- J) r2 j <= rr.
+ by rewrite /rr sum_r12; exact: sum_seq_le_dfst.
rewrite -[X in _ <= X](@mulVf _ rr) //.
by rewrite ler_wpM2l // invr_ge0 ge0_rr.
Qed.

Let nu2 : distr A := mksubpmf isd_n2.

Local Lemma nu2E b : nu2 b = rr^-1 * r2 b.
Proof. by []. Qed.

Local Lemma w_nu2 : rr != 0 -> dweight nu2 = 1.
Proof.
by move=> rn0; rewrite (@dweight_slice1 _ _ _ hR nu2 None _ nu2E) -sum_r12 -/rr mulVf.
Qed.

(* -------------------------------------------------------------------- *)
(* The coupling: follow [hL]; where it matched, keep the pair; where it  *)
(* gave up ([None]), draw independently from the normalised residual.    *)
Let kf (q : A * option A) : distr (A * A)%type :=
  if q.2 is Some b then pmf_ret (q.1, b) else pmf_margin (fun b => (q.1, b)) nu2.

Let kappa : distr (A * A)%type := \bind_(q <- hL) kf q.

(* On the support of [hL], a [None] second component forces [rr <> 0].  *)
Local Lemma supp_rn0 a : (a, None) \in supp hL -> rr != 0.
Proof.
move=> hq; apply/eqP => r0.
have h0 : hL (a, None) = 0.
+ apply/eqP; rewrite eq_le subpmf_ge0 andbT -r0.
  exact: (le_dsnd hL (a, None)).
by move: hq; rewrite mem_supp h0 eqxx.
Qed.

(* On the support of [hL], both branches push forward to [pmf_ret q.1] --   *)
(* for the [None] branch because [nu2] then has weight 1 ([supp_rn0]).    *)
Local Lemma dfst_kf q : q \in supp hL -> pmf_margin fst (kf q) = pmf_ret q.1.
Proof.
case: q => a [b|] hq; rewrite /kf /=.
+ by apply/subpmf_eqP => z; exact: (pmf_margin_ret _ _ z).
rewrite dmargin_comp (eq_dmargin (k' := fun=> a)) //.
apply/subpmf_eqP => y.
by rewrite /pmf_margin pmf_bindC (w_nu2 (supp_rn0 hq)) mul1r.
Qed.

Local Lemma dsnd_kf q : pmf_margin snd (kf q) =
  (if q.2 is Some b then pmf_ret b else nu2).
Proof.
case: q => a [b|]; rewrite /kf /=.
+ by apply/subpmf_eqP => z; exact: (pmf_margin_ret _ _ z).
by rewrite dmargin_comp (eq_dmargin (k' := idfun)) // dmargin_id.
Qed.

Local Lemma dfst_kappa : pmf1 kappa = D1.
Proof.
rewrite -dfst_hL; apply/subpmf_eqP => z.
rewrite /kappa (pmf_margin_bind hL fst kf).
apply: supp_eq_pmf_bind => // q hq y.
by rewrite (dfst_kf hq).
Qed.

Local Lemma dsnd_kappa : pmf2 kappa = D2.
Proof.
have step b' : pmf2 kappa b'
             = (\bind_(y <- pmf2 hL) (if y is Some b then pmf_ret b else nu2)) b'.
+ rewrite /kappa (pmf_margin_bind hL snd kf)
    (pmf_bind_margin hL snd (fun y => if y is Some b then pmf_ret b else nu2)).
  apply: supp_eq_pmf_bind; last by [].
  by move=> q _ y; rewrite dsnd_kf.
apply/subpmf_eqP => b'; rewrite step (pmf_bind_option _ _ pmf2_thd) /=.
(* Summing [pmf2 thd] against a point mass is just [pmf_bind_ret]. *)
rewrite (pmf_bind_ret (pmf2 thd) b').
have hD2 : D2 b' = pmf2 thd b' + r2 b'.
+ by rewrite -{1}dsnd_hR (@pmf2_option_eq _ _ _ hR thd) // => a; rewrite thdE thE.
rewrite hD2; congr (_ + _); rewrite -/rr mulrA.
case: (eqVneq rr 0) => [r0|rn0]; last by rewrite mulfV // mul1r.
have -> : r2 b' = 0.
+ apply/eqP; rewrite eq_le ge0_r2 andbT -r0 /rr sum_r12.
  exact: (le_dfst hR (None, b')).
by rewrite !mulr0.
Qed.

(* -------------------------------------------------------------------- *)
Local Lemma pr_kappa_bad : \P_[kappa] [pred p | ~~ Rl p.1 p.2] <= delta.
Proof.
rewrite /kappa pmf_prob_bind.
apply: (le_trans (_ : _ <= \P_[hL] [pred q | q.2 == None])).
+ (* where [hL] matched, the pair is in the relation, so the integrand   *)
  (* vanishes; where it gave up, bound the probability by 1.             *)
  rewrite (supp_eq_pmf_expectation (f2 := fun q =>
             (q.2 == None)%:R * \P_[kf q] [pred p | ~~ Rl p.1 p.2])).
  - case=> a [b|] hs /=; last by rewrite mul1r.
    have hab : Rl a b by exact: (exlift_dsuppL hs).
    by rewrite mul0r /kf /= pmf_prob_ret /= hab.
  rewrite [X in _ <= X]pmf_prob_expectation; apply: pmf_expectation_le.
  - apply: bounded_pmf_esummable; exists 1 => q.
    rewrite ger0_norm ?mulr_ge0 ?ler0n ?pmf_prob_ge0 //.
    by rewrite mulr_ile1 ?ler0n ?pmf_prob_ge0 ?pmf_prob_le1 // lern1 leq_b1.
  - apply: bounded_pmf_esummable; exists 1 => q.
    by rewrite ger0_norm ?ler0n // lern1 leq_b1.
  move=> q /=; rewrite -[X in _ <= X]mulr1 ler_wpM2l ?ler0n //.
  exact: pmf_prob_le1.
apply: (le_trans _ rr_le).
rewrite /rr -(pmf_prob_pred1 (pmf2 hL) None) pmf_prob_margin.
by apply: le_mem_pmf_prob => q _; rewrite !inE.
Qed.

(* -------------------------------------------------------------------- *)
Theorem strassen_coupling :
  exists2 kap : distr (A * A)%type,
    (pmf1 kap = D1 /\ pmf2 kap = D2) &
    \P_[kap] [pred p | ~~ Rl p.1 p.2] <= delta.
Proof.
exists kappa; last exact: pr_kappa_bad.
by split; [exact: dfst_kappa | exact: dsnd_kappa].
Qed.

End Deficiency.
