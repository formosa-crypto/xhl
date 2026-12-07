(* -------------------------------------------------------------------- *)
(* ----------------- *) Require Import Setoid Morphisms.
From mathcomp Require Import boot order algebra.
From mathcomp.classical Require Import boolp.
From mathcomp.classical Require Import unstable.
From mathcomp.reals     Require Import reals.
From mathcomp.analysis  Require Import subpmf.
From xhl.pwhile         Require Import passn.
From xhl                Require Import subpmf_ext misc.

Set   Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Import GRing.Theory Num.Theory Order.Theory.

Local Open Scope ring_scope.
Local Open Scope subpmf_scope.

(* -------------------------------------------------------------------- *)
(* [R] is a section variable, not the [Parameter] of a particular pwhile:
 * this file is then chain-neutral -- it states nothing about memories, and
 * its lemmas apply to distributions over *any* realType, whichever [R] the
 * client's pwhile happens to declare. *)
Section RangeDef.
Context {R : realType}.

Local Notation Distr T := R.-pmf T%type.

Definition range {A : choiceType} (P : pred A) (mu : Distr A) :=
  forall m, m \in supp mu -> P m.

Section Range.
Context {A B : choiceType}.

Lemma range_dnull (P : pred A) : range P pmf_zero.
Proof. by move=> x /mem_suppP; rewrite pmf_zeroE. Qed.

Lemma range_dunit (P: pred A) m : P m -> range P (pmf_ret m).
Proof. by move=> Pm m' /in_pmf_ret ->. Qed.

Lemma range_le (P : pred A) (mu nu : Distr A) :
  mu <=1 nu -> range P nu -> range P mu.
Proof.
move=> le HP x; rewrite mem_supp => xn0; apply: HP.
have h0 : (0 < mu x)%R by rewrite lt0r xn0 subpmf_ge0.
have h1 : (0 < nu x)%R by apply: lt_le_trans h0 (le x).
by move: h1; rewrite lt0r => /andP[].
Qed.

Lemma range_dlet (PA : pred A) (PB : pred B) mu f :
    range PA mu -> (forall m, PA m -> range PB (f m))
  -> range PB (\bind_(m <- mu) f m).
Proof. by move=> hA hB y /supp_pmf_bind[x] /hA /hB /(_ y). Qed.

Lemma dinsupp_dlim (mu : nat -> Distr A) x:
  x \in supp (\lim_(n) mu n) ->
    exists k, x \in supp (mu k).
Proof. by move=> /dinsupp_dlimK[K] /(_ _ (leqnn _)) h; exists K. Qed.

Lemma range_dlim P (mu : nat -> Distr A):
  (forall n, range P (mu n)) -> range P (pmf_lim mu).
Proof. by move=> h m /dinsupp_dlim[k] /h. Qed.

Lemma range_weaken (P1 P2 : pred A) mu:
  (forall x, P1 x -> P2 x) ->
  range P1 mu -> range P2 mu.
Proof. by move=> imp_P h m /h /imp_P. Qed.

Lemma range_pswap (P : pred (A * B)) (mu : Distr (A * B)) :
  range P mu -> range (pswap P) (pmf_swap mu).
Proof.
move=> h [m1 m2] m_in_mu; have := h (m2, m1); apply.
by apply/mem_suppP; rewrite -pmf_swapK; apply/mem_suppP/supp_pmf_swap.
Qed.

Lemma pr_range (mu : Distr A) (E : pred A) :
  \P_[mu] (~ E)%A = 0 <-> range E mu.
Proof.
split.
+ by move=> /eq0_pmf_prob h x; apply/contraLR => /h /memNsuppP.
rewrite /range -(pmf_prob_pred0 mu)=> Hin;apply supp_eq_pmf_prob => x /Hin.
by rewrite /mem /= /in_mem /= => ->.   (* TODO: simplify this *)
Qed.

End Range.
End RangeDef.
