(* -------------------------------------------------------------------- *)
From HB                 Require Import structures.
From mathcomp           Require Import boot order.
From mathcomp.algebra   Require Import algebra.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.classical Require Import cardinality fsbigop.
From mathcomp.finmap    Require Import finmap.
From mathcomp.reals     Require Import reals.
From mathcomp.classical Require Import filter unstable.
From mathcomp.analysis  Require Import esum subpmf ereal
  probability_measure random_variable.
From mathcomp.analysis  Require Import sequences normedtype topology.
                        Require Import misc esum_ext.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Import GRing.Theory Num.Theory Order.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope subpmf_scope.

(* -------------------------------------------------------------------- *)
Definition mksubpmf {R : realType} {T : choiceType} (f : T -> R) (h : subpmf_sum f)
  : R.-pmf T := HB.pack f (@uniq_isSubPmf.Build R T f h.1 h.2).

(* -------------------------------------------------------------------- *)
Section PR.
Context {R : realType}.

Lemma pr_finE {T : finType} (d : R.-pmf T) (E : pred T) :
  \P_[d] E = \sum_i (E i)%:R * d i :> R.
Proof.
rewrite /pmf_prob (esum_fset finite_finset).
- by move=> i _; rewrite lee_fin; apply: mulr_ge0.
rewrite sum_eq_set.
under eq_bigr do rewrite /=.
by rewrite sumEFin.
Qed.

Lemma eqr_in_pr {T : choiceType} (mu1 mu2 :  R.-pmf T) E :
  {in E, mu1 =1 mu2} -> \P_[mu1] E = \P_[mu2] E.
Proof.
move=> h; rewrite /pmf_prob; congr fine.
apply/eq_esum => x _ /=.
case/boolP: (E x) => hE.
+ by rewrite !mul1r h.
+ by rewrite !mul0r.
Qed.

Lemma eqr_pr {T : choiceType} (mu1 mu2 : R.-pmf T) E :
  mu1 =1 mu2 -> \P_[mu1] E = \P_[mu2] E.
Proof. by move=> eq; apply/eqr_in_pr. Qed.

Lemma pmf_prob_pmf_restr  {T : choiceType} (mu : R.-pmf T) D E :
  \P_[pmf_restr D mu] E = \P_[mu] [predI D & E].
Proof.
rewrite /pmf_prob; congr fine.
apply/eq_esum => x; rewrite pmf_restrE /in_mem /=.
by case: (D x); case: (E x); rewrite !Monoid.simpm.
Qed.

Lemma mass_drestr {T: choiceType} (mu : R.-pmf T) A  :
  \P_[pmf_restr A mu] predT = \P_[mu] A.
Proof.
by rewrite pmf_prob_pmf_restr; apply: eq_pmf_prob => x; rewrite !inE andbT.
Qed.

Lemma pmf_prob_cvg_dom {T U : choiceType} (nu : nat -> R.-pmf (T * U)%type)
    (xi : R.-pmf (T * U)%type) (G : U -> R) (H : T -> R) :
  (forall p, ((fun n => nu n p) @ \oo --> xi p)%classic) ->
  esummable [set: U] (EFin \o G) -> esummable [set: T] (EFin \o H) ->
  (forall n p, nu n p <= G p.2) -> (forall n t, pmf1 (nu n) t <= H t) ->
  forall X : pred (T * U),
    ((fun n => \P_[nu n] X) @ \oo --> \P_[xi] X)%classic.
Proof.
move=> cv sG sH leG leH X.
have ge0X (ν : R.-pmf (T * U)%type) p : 0 <= (X p)%:R * ν p.
+ by rewrite mulr_ge0 ?ler0n.
have leX (ν : R.-pmf (T * U)%type) p : (X p)%:R * ν p <= ν p.
+ by rewrite ler_piMl // lern1 leq_b1.
have prE2 (ν : R.-pmf (T * U)%type) : \P_[ν] X = fine (\esum_(t in [set: T])
    (fine (\esum_(u in [set: U]) ((X (t, u))%:R * ν (t, u))%:E))%:E).
+ rewrite /pmf_prob (fine_esum_pair (f := fun p => (X p)%:R * ν p)) // => t.
  by apply: esummable_condl; exact: (esummable_fst ν t).
under eq_cvg do rewrite prE2.
rewrite prE2; apply: (fine_esum_dct _ _ sH) => [t|n t].
+ apply: (fine_esum_dct _ _ sG) => [u|n u]; first exact: cvgZl.
  by rewrite ger0_norm ?ge0X // (le_trans (leX _ _) (leG n (t, u))).
rewrite ger0_norm; first by apply: fine_esum_ge0 => u.
apply: (le_trans _ (leH n t)); rewrite pmf1E.
by apply: le_fine_esum => [u|]; [rewrite ge0X leX | exact: esummable_fst].
Qed.

Lemma pmf_prob_cvg_dom2 {T U : choiceType} (nu : nat -> R.-pmf (T * U)%type)
    (xi : R.-pmf (T * U)%type) (G : T -> R) (H : U -> R) :
  (forall p, ((fun n => nu n p) @ \oo --> xi p)%classic) ->
  esummable [set: T] (EFin \o G) -> esummable [set: U] (EFin \o H) ->
  (forall n p, nu n p <= G p.1) -> (forall n u, pmf2 (nu n) u <= H u) ->
  forall X : pred (T * U),
    ((fun n => \P_[nu n] X) @ \oo --> \P_[xi] X)%classic.
Proof.
move=> cv sG sH leG leH X.
pose Y : pred (U * T) := [pred p | (p.2, p.1) \in X].
have E (mu : R.-pmf (T * U)%type) : \P_[mu] X = \P_[pmf_swap mu] Y.
+ by rewrite pmf_prob_margin; apply: eq_pmf_prob => -[t u]; rewrite !inE.
under eq_cvg do rewrite E.
rewrite E; apply: (pmf_prob_cvg_dom _ sG sH) => [p|n p|n u].
+ under eq_cvg do rewrite pmf_swapE.
  by rewrite pmf_swapE; exact: cv.
+ by rewrite pmf_swapE; exact: leG.
+ by rewrite pmf1_swap; exact: leH.
Qed.

Lemma pmf_prob_cvg {T : choiceType} (mu : R.-pmf T) (E : nat -> pred T) (P : pred T) :
  (forall x, x \in supp mu -> \forall n \near \oo, E n x = P x)%classic ->
  ((fun n => \P_[mu] (E n)) @ \oo --> \P_[mu] P)%classic.
Proof.
move=> h; apply: (fine_esum_dct (g := mu)) => // [x|n x].
+ case/boolP: (x \in supp mu) => [/h hx|/memNsuppP x0].
  - by apply: cvg_near_cst; apply: filterS hx => n ->.
  by apply: cvg_near_cst; apply: nearW => n; rewrite x0 !mulr0.
by rewrite ger0_norm ?mulr_ge0 ?ler0n // ler_piMl // lern1 leq_b1.
Qed.

End PR.

(* -------------------------------------------------------------------- *)
Section Espc.
Context {R : realType} {T : choiceType}.

Lemma espcE mu (f : T -> R)  A :
   pmf_esummable mu f ->
   \E_[ mu , A ] f = \E_[pmf_restr A mu] f / \P_[mu] A .
Proof.
move=> sm.
have key : \P_[mu] A * \E_[ mu , A ] f = \E_[pmf_restr A mu] f.
+ rewrite (pmf_prob_cexpectation_esum A sm); congr fine.
  apply: eq_esum => x _ /=.
  by rewrite pmf_restrE; case: (A x); rewrite ?mul1r ?mul0r ?mulr0.
have [z|nz] := eqVneq (\P_[mu] A) 0.
+ rewrite z invr0 mulr0 /pmf_cexpectation (eq_esum _ _ (fun _ => 0%E)).
  - by move=> x _; rewrite pmf_cprob_pred1 z invr0 !mulr0.
  - by rewrite esum0.
by rewrite -key mulrAC divff // mul1r.
Qed.

End Espc.

(* -------------------------------------------------------------------- *)
Section Cvgn.
Context {R : realType} {T : choiceType}.

Lemma dlimE_cvg  (f : nat ->  R.-pmf T) x :
  cvgn (fun n => f n x) -> pmf_lim f x = limn (fun n => f n x).
Proof.
move=> cf; rewrite pmf_limE.
have hE : ((EFin \o (fun n => f n x)) @ \oo --> (limn (fun n => f n x))%:E)%classic.
+ by apply: cvg_EFin; [apply: nearW | exact: cf].
rewrite is_cvg_limn_einfE ; first by apply: cvgP hE.
by rewrite (cvg_lim _ hE).
Qed.

Lemma cvg_dlim_pt (f : nat -> R.-pmf T) x :
  cvgn (fun n => f n x) -> ((fun n => f n x) @ \oo --> pmf_lim f x)%classic.
Proof. by move=> cv; rewrite (dlimE_cvg cv). Qed.

End Cvgn.

(* -------------------------------------------------------------------- *)
Section expectation.
Context {R : realType}.

Local Open Scope subpmf_scope.
Local Open Scope ereal_scope.

Local Reserved Notation "\E_ mu [ f ]" (at level 2, format "\E_ mu  [ f ]").

Local Notation "\E_( mu ) [ f ]" := ('E_(measure_of_pmf mu)[f]).

Lemma mem_expectation {T : choiceType} (mu : R.-pmf T) (F1 F2 : T -> \bar R) :
  {in supp mu, F1 =1 F2} -> \E_(mu) [F1] = \E_(mu) [F2].
Proof.
move=> h; rewrite !expectation_pmfE; apply: eq_esum => x _.
case/boolP: (x \in supp mu) => [/h -> //|/memNsuppP ->].
by rewrite !mule0.
Qed.

Lemma expectation_pmf_prob {T : choiceType} (mu : R.-pmf T) (E : pred T) :
  \E_(mu) [fun x => ((E x)%:R)%:E] = (\P_[mu] E)%:E.
Proof.
 by rewrite expectation_pmfE /= prE; apply: eq_esum => x _; rewrite EFinM.
Qed.

Lemma expectation_le  {T : choiceType} (mu : R.-pmf T) (f g : T -> \bar R) :
  (forall x, (f x <= g x)%E) -> (\E_(mu) [f] <= \E_(mu) [g])%E.
Proof.
move=> h; rewrite !expectation_pmfE; apply: le_esum => x _.
apply: lee_wpmul2r.
+ by apply: lee_tofin; apply: subpmf_ge0.
exact: h.
Qed.

Lemma expectation_dmargin {T U : choiceType} (mu : R.-pmf T) (h : T -> U)
    (F : U -> \bar R) :
  (forall x, (0 <= F x)%E) -> \E_(pmf_margin h mu) [F] = \E_(mu) [F \o h].
Proof.
move=> hF; rewrite /pmf_margin expectation_pmf_bind //.
by apply: expectation_eq => x; rewrite expectation_pmf_ret.
Qed.

Lemma expectation_fatou  {T : choiceType} (f : nat -> R.-pmf T) (E : T -> \bar R) :
  (forall x, (0 <= E x)%E) ->
  (\E_(pmf_lim f) [E] <= limn_einf (fun n => \E_(f n) [E]))%E.
Proof.
move=> hE.
rewrite expectation_pmfE.
apply: (@le_trans _ _
  (esum [set: T] (fun x => limn_einf (fun n => (E x * (f n x)%:E)%E)))).
+ apply: le_esum => x _.
  rewrite EFin_pmf_lim limn_einf_supE.
  rewrite (@ge0_ereal_supZl_range R T (fun t n => einfs (fun k => (f k t)%:E) n)) //.
  + by move=> t n; apply: ge0_einfs => k; rewrite lee_fin subpmf_ge0.
  rewrite limn_einf_supE; apply: ge_ereal_sup => _ [n _ <-].
  apply: (@le_trans _ _ (einfs (fun k => (E x * (f k x)%:E)%E) n)); last first.
  + by apply: ereal_sup_ubound; exists n.
  apply: le_ereal_inf_tmp => /= _ [k /= nk] <-.
  by apply: lee_wpmul2l; [exact: hE | exact: ge_einfs].
under eq_limn_einf => ? do  rewrite expectation_pmfE.
by apply: esum_fatou => x n; rewrite mule_ge0 // lee_fin subpmf_ge0.
Qed.

End expectation.

(* -------------------------------------------------------------------- *)
Lemma EFin_pmf_lim_einf_sup {R : realType } {T: choiceType} f (x:T) :
    (pmf_lim f x)%:E = ereal_sup (range (@einfs R (fun n => (f n x)%:E))).
Proof.
by rewrite EFin_pmf_lim limn_einf_lim -(sup_range_lim (nondecreasing_einfs _)).
Qed.

Lemma dinsupp_dlimK {R : realType } {T: choiceType} (μ : nat -> R.-pmf T) x :
  x \in supp (pmf_lim μ) ->
        exists K, forall n, (K <= n)%N -> x \in supp (μ n).
Proof.
rewrite mem_supp => nz; pose u n : \bar R := (μ n x)%:E.
have [K gtK] : exists K, (0 < einfs u K)%E.
   have : (0 < ereal_sup (range (einfs u)))%E.
     by rewrite -EFin_pmf_lim_einf_sup lte_fin lt0r nz pmf_lim_ge0.
   by case/ereal_sup_gt => _ [K _ <-] gtK; exists K.
exists K => n leKn; apply/mem_suppP => eq0.
by move: (ge_einfs u leKn); rewrite /u eq0 leNgt gtK.
Qed.


(* --------------------------------------------------------------------- *)
Section FstSnd.
Context {R : realType}.

Lemma dfstE_fin  {T U : finType}
    (mu : R.-pmf (T * U)%type) x :
  pmf1 mu x = \sum_y mu (x, y).
Proof.
rewrite pmf1E (esum_fset finite_finset); first by move=> y _; rewrite lee_fin.
by rewrite sum_eq_set sumEFin.
Qed.

Lemma dsndE_fin {T U : finType}
    (mu : R.-pmf (T * U)%type) y :
  pmf2 mu y = \sum_x mu (x, y).
Proof.
rewrite pmf2E (esum_fset finite_finset); first by move=> x _; rewrite lee_fin.
by rewrite sum_eq_set sumEFin.
Qed.

Lemma le_dfst {C1 C2 : choiceType}
  (nu : R.-pmf (C1 * C2)%type) (p : C1 * C2) :
  nu p <= pmf1 nu p.1.
Proof.
rewrite -pmf_prob_pred1 -[X in _ <= X]pmf_prob_pred1 pmf_prob_margin.
by apply: subset_pmf_prob => q; rewrite !inE => /eqP ->; rewrite /= ?inE eqxx.
Qed.

Lemma le_dsnd {C1 C2 : choiceType}
  (nu : R.-pmf (C1 * C2)%type ) (p : C1 * C2) :
  nu p <= pmf2 nu p.2.
Proof.
rewrite -pmf_prob_pred1 -[X in _ <= X]pmf_prob_pred1 pmf_prob_margin.
by apply: subset_pmf_prob => q; rewrite !inE => /eqP ->; rewrite /= ?inE eqxx.
Qed.

Lemma sum_seq_le_dfst {A B : choiceType}(mu : R.-pmf (A * B)%type) (a : A) (J : seq B) :
  uniq J -> \sum_(b <- J) mu (a, b) <= pmf1 mu a.
Proof.
move=> uJ.
have uP : uniq [seq (a, b) | b <- J].
+ by rewrite map_inj_uniq // => x y [].
rewrite -(big_map (fun b => (a, b)) predT mu) -(pmf_prob_mem _ uP).
have -> : pmf1 mu a = \P_[mu] [pred p | p.1 \in pred1 a].
+ by rewrite -(pmf_prob_margin _ fst) -pmf_prob_pred1.
by apply: subset_pmf_prob => p; rewrite !inE => /mapP[b _ ->]; rewrite /= eqxx.
Qed.

Lemma sum_seq_le_dsnd {A B : choiceType} (mu : R.-pmf (A * B)%type) (b : B) (J : seq A) :
  uniq J -> \sum_(a <- J) mu (a, b) <= pmf2 mu b.
Proof.
move=> uJ.
have uP : uniq [seq (a, b) | a <- J].
+ by rewrite map_inj_uniq // => x y [].
rewrite -(big_map (fun a => (a, b)) predT mu) -(pmf_prob_mem _ uP).
have -> : pmf2 mu b = \P_[mu] [pred p | p.2 \in pred1 b].
+ by rewrite -(pmf_prob_margin _ snd) -pmf_prob_pred1.
by apply: subset_pmf_prob => p; rewrite !inE => /mapP[a _ ->]; rewrite /= eqxx.
Qed.

Lemma pr_fstseq {A B : choiceType} (mu : R.-pmf (A * B)%type) (F : seq A) :
  uniq F -> \P_[mu] [pred p | p.1 \in F] = \sum_(a <- F) pmf1 mu a.
Proof.
move=> uF; rewrite -(pmf_prob_mem _ uF) (pmf_prob_margin _ fst).
by apply/eq_pmf_prob=> p; rewrite !inE.
Qed.

Lemma pr_sndseq {A B : choiceType} (mu : R.-pmf (A * B)%type) (G : seq B) :
  uniq G -> \P_[mu] [pred p | p.2 \in G] = \sum_(b <- G) pmf2 mu b.
Proof.
move=> uG; rewrite -(pmf_prob_mem _ uG) (pmf_prob_margin _ snd).
by apply/eq_pmf_prob=> p; rewrite !inE.
Qed.

Lemma pmf1_le {A B : choiceType} (mu : R.-pmf (A * B)%type) (a : A) (c : R) :
  (forall J, uniq J -> \sum_(b <- J) mu (a, b) <= c) -> pmf1 mu a <= c.
Proof. by move=> h; rewrite pmf1E; apply: fine_esum_le => // b; exact: subpmf_ge0. Qed.

Lemma pmf2_le {A B : choiceType} (mu : R.-pmf (A * B)%type) (b : B) (c : R) :
  (forall J, uniq J -> \sum_(a <- J) mu (a, b) <= c) -> pmf2 mu b <= c.
Proof. by move=> h; rewrite pmf2E; apply: fine_esum_le => // a; exact: subpmf_ge0. Qed.

Lemma pmf2_option_eq {A B : choiceType} (mu : R.-pmf (option A * B)%type)
    (nu : R.-pmf (A * B)%type) (b : B) :
  (forall a, nu (a, b) = mu (Some a, b)) -> pmf2 mu b = pmf2 nu b + mu (None, b).
Proof.
move=> e; rewrite !pmf2E (fine_esum_option (esummable_snd mu b)); congr (_ + _).
by congr fine; apply: eq_esum => a _; rewrite /= e.
Qed.

End FstSnd.

(* --------------------------------------------------------------------- *)
Section DWeight.
Context {R : realType}.

Lemma dweight_slice1 {A B : choiceType} (mu : R.-pmf (A * B)%type) (nu : R.-pmf B)
    (a : A) (c : R) :
  (forall b, nu b = c * mu (a, b)) -> dweight nu = c * pmf1 mu a.
Proof.
move=> e; rewrite pmf_prob_predT pmf1E -fine_esumZ; first by move=> b.
by congr fine; apply: eq_esum => b _; rewrite /= e.
Qed.

Lemma dweight_option {T : choiceType} (mu : R.-pmf (option T)) (nu : R.-pmf T) :
  (forall x, nu x = mu (Some x)) -> dweight mu = dweight nu + mu None.
Proof.
move=> e; rewrite !pmf_prob_predT (fine_esum_option (@subpmf_summable _ _ mu)).
by congr (_ + _); congr fine; apply: eq_esum => x _; rewrite /= e.
Qed.

Lemma pmf_bind_option {T U : choiceType} (mu : R.-pmf (option T)) (nu : R.-pmf T)
    (f : option T -> R.-pmf U) y :
  (forall x, nu x = mu (Some x)) ->
  (\bind_(o <- mu) f o) y = (\bind_(x <- nu) f (Some x)) y + mu None * f None y.
Proof.
move=> e.
have sm : esummable [set: option T] (EFin \o (fun o => mu o * f o y)).
+ by have := esummable_pmf_bind_elt f mu y; apply/eq_esummable.
rewrite !pmf_bindE (fine_esum_option sm) /=; congr (_ + _).
by congr fine; apply: eq_esum => x _; rewrite /= e.
Qed.

Lemma cvg_dweight_dlim {T : choiceType} (mu : nat -> R.-pmf T) :
  (forall n p, (n <= p)%N -> mu n <=1 mu p) ->
  ((fun n => dweight (mu n)) @ \oo --> dweight (pmf_lim mu))%classic.
Proof.
move=> hmono.
have cvw : cvgn (fun n => dweight (mu n)).
+ apply: nondecreasing_is_cvgn.
- move=> ???. apply: le_pmf_prob => ???; exact : hmono.
  by exists 1 => _ [n _ <-]; exact: pmf_prob_le1.
have hfe : ((fun n => \esum_(x in [set: T]) (((predT x)%:R * mu n x)%:E)) @ \oo)%classic
         = ((fun n => (dweight (mu n))%:E) @ \oo)%classic.
+ by apply: near_eq_cvg_eq; apply: nearW => n; rewrite prE.
have key : (dweight (pmf_lim mu))%:E = limn (fun n => (dweight (mu n))%:E).
+ rewrite prE (@esum_pmf_lim _ _ mu _ predT) //.
  - move => ????; exact: hmono.
  - by rewrite hfe.
have cvE : ((fun n => (dweight (mu n))%:E) @ \oo
              --> (limn (fun n => dweight (mu n)))%:E)%classic.
+ by apply: cvg_EFin; [apply: nearW | exact: cvw].
have hEq : limn (fun n => (dweight (mu n))%:E)
         = (limn (fun n => dweight (mu n)))%:E by apply/cvg_lim.
have ->: dweight (pmf_lim mu) = limn (fun n => dweight (mu n)).
+ by apply/EFin_inj; rewrite key hEq.
exact: cvw.
Qed.

Lemma pr_approx {T : choiceType} (mu : R.-pmf T) (e : R) :
  0 < e -> exists2 r : seq T, uniq r & dweight mu - e < \sum_(x <- r) mu x.
Proof.
move=> e0; rewrite pmf_prob_predT.
by apply: (fine_esum_approx (f := mu)); [exact: subpmf_ge0 | exact: subpmf_summable | exact: e0].
Qed.

Lemma dweight_dfst {A B : choiceType} (nu : R.-pmf (A * B)%type) :
  dweight (pmf1 nu) = dweight nu.
Proof. by rewrite (pmf_prob_margin predT fst nu) (eq_pmf_prob (B := predT)). Qed.

Lemma dweight_dsnd {A B : choiceType} (nu : R.-pmf (A * B)%type) :
  dweight (pmf2 nu) = dweight nu.
Proof. by rewrite (pmf_prob_margin predT snd nu) (eq_pmf_prob (B := predT)). Qed.

Lemma dlim_weight1 {A B : choiceType} (nu : nat -> R.-pmf (A * B)%type)
    (P : R.-pmf A) (Q : R.-pmf B) :
  dweight P = 1 -> dweight Q = 1 ->
  (forall a, ((fun n => pmf1 (nu n) a) @ \oo --> P a)%classic) ->
  (forall b, ((fun n => pmf2 (nu n) b) @ \oo --> Q b)%classic) ->
  (forall p, cvgn (fun n => nu n p)) ->
  dweight (pmf_lim nu) = 1.
Proof.
move=> wP wQ cP cQ cnu.
apply/eqP; rewrite eq_le pmf_prob_le1 /=; apply/ler_addgt0Pr => e e0.
have e20 : 0 < e / 2 by rewrite divr_gt0.
have [F uF hF] := pr_approx P e20.
have [G uG hG] := pr_approx Q e20.
rewrite wP in hF; rewrite wQ in hG.
pose FG := [seq (a, b) | a <- F, b <- G].
have uFG : uniq FG := uniq_allpairs_pair uF uG.
have key : forall n,
    (\sum_(a <- F) pmf1 (nu n) a) + (\sum_(b <- G) pmf2 (nu n) b) - 1
      <= \sum_(p <- FG) nu n p.
+ move=> n; rewrite -(pr_fstseq _ uF) -(pr_sndseq _ uG) -(pmf_prob_mem _ uFG).
  have -> : \P_[nu n] [pred x | x \in FG]
          = \P_[nu n] [predI [pred p | p.1 \in F] & [pred p | p.2 \in G]].
  + by apply: eq_pmf_prob=> p; rewrite !inE /= mem_allpairs_pair.
  by rewrite pmf_prob_predI lerD2l lerN2 pmf_prob_le1.
(* pass to the limit inside the finite sum *)
have cvgL : ((fun n => \sum_(p <- FG) nu n p) @ \oo
               --> \sum_(p <- FG) pmf_lim nu p)%classic.
+ by apply: cvg_bigseq => p; exact: cvg_dlim_pt.
have cvgR : ((fun n => (\sum_(a <- F) pmf1 (nu n) a)
                     + (\sum_(b <- G) pmf2 (nu n) b) - 1) @ \oo
               --> (\sum_(a <- F) P a) + (\sum_(b <- G) Q b) - 1)%classic.
+ apply: cvgnB; last exact: cvg_cst.
  by apply: cvgnD; apply: cvg_bigseq.
have nkey : (\forall n \near \oo,
    (\sum_(a <- F) pmf1 (nu n) a) + (\sum_(b <- G) pmf2 (nu n) b) - 1
      <= \sum_(p <- FG) nu n p)%classic.
+ by apply: nearW; exact: key.
have step : (\sum_(a <- F) P a) + (\sum_(b <- G) Q b) - 1
              <= \sum_(p <- FG) pmf_lim nu p.
+ exact: (ler_cvg_to cvgR cvgL nkey).
have hlast : \sum_(p <- FG) pmf_lim nu p <= dweight (pmf_lim nu).
+ by rewrite -(pmf_prob_mem _ uFG); apply: subset_pmf_prob => q; rewrite !inE.
have hsum : (1 - e / 2) + (1 - e / 2) = 1 + (1 - e).
+ by rewrite addrACA -opprD -splitr addrA.
apply: ltW; rewrite -ltrBlDr.
apply: (lt_le_trans _ (le_trans step hlast)).
rewrite ltrBrDr addrC -hsum.
exact: ltrD hF hG.
Qed.

End DWeight.

(* --------------------------------------------------------------------- *)
Section DMargin.
Context {R : realType}.

Lemma dmargin_comp  {A B C : choiceType}
    (f : B -> C) (g : A -> B) (mu : R.-pmf A) :
  pmf_margin f (pmf_margin g mu) = pmf_margin (f \o g) mu.
Proof.
by apply/subpmf_eqP => z; exact: (pmf_bind_margin mu g (fun y => pmf_ret (f y)) z).
Qed.

Lemma eq_dmargin {A B : choiceType}
    (k k' : A -> B) (mu : R.-pmf A) :
  k =1 k' -> pmf_margin k mu = pmf_margin k' mu.
Proof.
move=> e; apply/subpmf_eqP => z.
apply: (supp_eq_pmf_bind (mu := mu) (nu := mu)); last by [].
by move=> a _ y; rewrite e.
Qed.

Lemma dmargin_id {A : choiceType} (mu : R.-pmf A) :
  pmf_margin idfun mu = mu.
Proof. by apply/subpmf_eqP => z; exact: (pmf_bind_ret mu z). Qed.

End DMargin.

Section Cvgn.
Context {R : realType}.

Lemma dcompact {T : choiceType} (mu : nat -> R.-pmf T) :
  { om : nat -> nat | {homo om : x y / (x < y)%N} & forall x, cvgn (fun n => mu (om n) x) }.
Proof.
pose S := (\bigcup_(n : nat) [set x | mu n x != 0])%classic.
have cS : countable S.
+ apply: bigcup_countable => // n _.
  exact/esummable_countable_supp/subpmf_summable.
have [g hg] := countable_enum cS.
pose v (n k : nat) : R := if g k is Some s then mu n s else 0.
have bv : forall n k, `|v n k| <= 1.
+ move=> n k; rewrite /v; case: (g k) => [s|]; last first.
  - by rewrite normr0.
  by rewrite ger0_norm ?subpmf_ge0 // subpmf_le1.
case: (diag_cvg (u := v) (M := 1) bv) => om homo_om cvg_v.
exists om => // x.
case: (pselect (S x)) => [/hg[k gk]|xNS]; last first.
+  have hz : forall n, mu (om n) x = 0.
  - move=> n; apply/eqP/negPn/negP => hne; apply: xNS.
    by exists (om n).
  apply: (@cvgn_eq _ _ (fun=> 0)); first by move=> n; rewrite hz.
  exact: is_cvg_cst.
apply: (@cvgn_eq _ _ (fun n => v (om n) k)).
+ by move=> n; rewrite /v gk.
exact: cvg_v.
Qed.

Lemma dsupp_exhaust {T : choiceType} (mu : R.-pmf T) :
  { c : nat -> {fset T} |  forall x, x \in supp mu -> exists N, forall n, (N <= n)%N -> x \in c n }.
Proof.
have cS := esummable_countable_supp (@subpmf_summable _ _ mu).
have [g hg] := countable_enum cS.
exists (fun i => seq_fset tt (pmap g (iota 0 i))).
move=> x; rewrite mem_supp => /hg[k gk].
exists k.+1 => n hn; rewrite seq_fsetE mem_pmap; apply/mapP.
by exists k; [rewrite mem_iota leq0n add0n | rewrite gk].
Qed.

Lemma dcompact2 {T U : choiceType} (mu1 : nat -> R.-pmf T) (mu2 : nat -> R.-pmf U) :
  { om : nat -> nat | {homo om : x y / (x < y)%N} &
    [/\ forall x, cvgn (fun n => mu1 (om n) x)
      & forall y, cvgn (fun n => mu2 (om n) y) ] }.
Proof.
case: (dcompact mu1) => om1 mono1 cvg1.
case: (dcompact (mu2 \o om1)) => om2 mono2 cvg2.
(exists (om1 \o om2); last split) => // [m n|x].
+ by move/mono2/mono1.
by apply/(cvgn_subseq (u := (mu1 \o om1)^~ x) (s := om2)).
Qed.

End Cvgn.

(* --------------------------------------------------------------------- *)
Section PmfAdd.
Context {R : realType} {T : choiceType}.
Implicit Types (mu nu : R.-pmf T).

Lemma subpmf_sum_uniq {U : choiceType} (mu : R.-pmf U) J :
  uniq J -> \sum_(j <- J) mu j <= 1.
Proof.
move=> uqJ; rewrite -lee_fin.
apply: (@le_trans _ _ (\esum_(i in [set: U]) (mu i)%:E)).
  exact: sum_esum_ge.
exact: subpmf_sum_le1.
Qed.

Lemma subpmf_sum_dom {U : choiceType} (mu : R.-pmf U) (h : T -> U) f :
  injective h -> (forall x, 0 <= f x) -> (forall x, f x <= mu (h x)) ->
  subpmf_sum f.
Proof.
move=> inj_h ge0_f le_f; split=> // J uqJ.
apply: (le_trans (_ : _ <= \sum_(j <- J) mu (h j))).
  by apply: ler_sum => j _; exact: le_f.
by rewrite -(big_map h predT mu) subpmf_sum_uniq // map_inj_uniq.
Qed.

Lemma subpmf_sum_le mu (f : T -> R) :
  (forall x, 0 <= f x) -> (forall x, f x <= mu x) -> subpmf_sum f.
Proof. by move=> f0 le; apply: (subpmf_sum_dom (mu := mu) (h := id)). Qed.

Lemma subpmf_sumD mu nu :
  dweight mu + dweight nu <= 1 -> subpmf_sum (fun x => mu x + nu x).
Proof.
move=> le1; split=> [x|J uJ]; first by rewrite addr_ge0.
rewrite big_split /=; apply: (le_trans _ le1).
by apply: lerD; rewrite -pmf_prob_mem //; apply: subset_pmf_prob.
Qed.

Lemma pmf_marginD {U : choiceType} mu mu1 mu2 (f : T -> U) y :
  (forall x, mu x = mu1 x + mu2 x) ->
  pmf_margin f mu y = pmf_margin f mu1 y + pmf_margin f mu2 y.
Proof. exact: pmf_bind_additive. Qed.

Lemma pmf_probD mu mu1 mu2 E :
  (forall x, mu x = mu1 x + mu2 x) -> \P_[mu] E = \P_[mu1] E + \P_[mu2] E.
Proof.
move=> e; have pE nu : \P_[nu] E = pmf_margin E nu true.
+ rewrite -pmf_prob_pred1 pmf_prob_margin.
  by apply: eq_pmf_prob => x; rewrite !inE eqb_id.
by rewrite !pE (pmf_marginD _ _ e).
Qed.

Lemma le_pmf_probZ mu nu1 nu2 (E : pred T) (c : R) : 0 <= c ->
  (forall x, nu1 x + c * ((E x)%:R * nu2 x) <= (E x)%:R * mu x) ->
  dweight nu1 + c * \P_[nu2] E <= \P_[mu] E.
Proof.
move=> c0 h; rewrite -lee_fin EFinD EFinM !prE.
rewrite -esumZ; first by move=> x _; rewrite lee_fin mulr_ge0.
rewrite -esumD.
+ by move=> x _; rewrite lee_fin mulr_ge0.
+ by move=> x _; rewrite mule_ge0 // lee_fin mulr_ge0.
by apply: le_esum => x _; rewrite -EFinM -EFinD lee_fin mul1r.
Qed.

Lemma le_pmf_eq mu nu :
  (forall x, mu x <= nu x) -> dweight nu <= dweight mu -> mu =1 nu.
Proof.
move=> le w x.
have hd : subpmf_sum (fun y => nu y - mu y).
+ by apply: (subpmf_sum_le (mu := nu)) => y; rewrite ?subr_ge0 ?le // lerBlDr lerDl.
pose d := mksubpmf hd.
have nuE y : nu y = mu y + d y by rewrite /= addrC subrK.
have d0 : dweight d = 0.
+ apply/eqP; rewrite eq_le pmf_prob_ge0 andbT.
  by rewrite -(lerD2l (dweight mu)) addr0 -(pmf_probD _ nuE).
move: (eq0_pmf_prob d0 (isT : x \in predT)) => /= /eqP.
by rewrite subr_eq0 => /eqP ->.
Qed.

End PmfAdd.
