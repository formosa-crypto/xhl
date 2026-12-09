(* -------------------------------------------------------------------- *)
From mathcomp Require Import boot order algebra finmap.
From mathcomp.classical Require Import boolp classical_sets fsbigop.
From mathcomp.classical Require Import unstable.
From mathcomp.reals Require Import reals.
From mathcomp.analysis Require Import subpmf ereal esum.

Require Import xbigops misc esum_ext subpmf_ext.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Import GRing.Theory Num.Theory Order.Theory.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope subpmf_scope.

Local Notation simpm := Monoid.simpm.

(* ==================================================================== *)
Section truc.
  Context {R : realType}.

Local Notation distr T := (R.-pmf T%type).

(* ==================================================================== *)
(* The sensitivity transform.  [Ω] is abstract: any function with these  *)
(* four properties will do, and everything below is generic in it.  The  *)
(* intended instance is [expR] (so that [Ω ε = e^ε] is the multiplicative *)
(* factor of ε-differential privacy), but it is supplied only where ε is  *)
(* finally fixed -- nothing in this file, nor in strassen.v, depends on   *)
(* the choice.                                                           *)
(*                                                                       *)
(* NOT wrapped in a section of its own: [edist_set] / [edist] below live  *)
(* outside it, so an [Ω] declared in an inner section would be discharged *)
(* before they could mention it.                                         *)
Context (Ω : R -> R).

Hypothesis ΩD     : {morph Ω : x y / x + y >-> x * y}.
Hypothesis Ω0     : Ω 0 = 1.
Hypothesis mono_Ω : {mono Ω : x y / x <= y >-> x <= y}.
Hypothesis gt0_Ω  : forall x, 0 < Ω x.

Lemma ltr_Ω : {mono Ω : x y / x < y >-> x < y}.
Proof. by apply/leW_mono/mono_Ω. Qed.

Lemma Ω_ge1 x : (1 <= Ω x) = (0 <= x).
Proof. by rewrite -Ω0 mono_Ω. Qed.

Lemma ge0_Ω x : 0 <= Ω x.
Proof. by apply/ltW/gt0_Ω. Qed.

(* ==================================================================== *)
Definition edist_set {A : choiceType} (ε : R) (μ1 μ2 : distr A) :=
  [set x | exists S, x = \P_[μ1] S - (Ω ε) * \P_[μ2] S].

Definition edist {A : choiceType} (ε : R) (μ1 μ2 : distr A) : R :=
  if ε < 0 then 0 else sup (edist_set ε μ1 μ2).

(* ==================================================================== *)
Section EDistTheory.
Context {A : choiceType}.

Implicit Types (ε δ : R).

(* -------------------------------------------------------------------- *)
Lemma edistE ε (μ1 μ2 : distr A) :
  0 <= ε -> edist ε μ1 μ2 = sup (edist_set ε μ1 μ2).
Proof. by rewrite /edist ltNge => ->. Qed.

(* -------------------------------------------------------------------- *)
Local Lemma z_in_edistp ε (μ1 μ2 : distr A) :
  0 \in edist_set ε μ1 μ2.
Proof. by rewrite in_setE; exists pred0; rewrite !pmf_prob_pred0 mulr0 subr0. Qed.

(* -------------------------------------------------------------------- *)
Lemma has_sup_edistp ε (μ1 μ2 : distr A) :
  has_sup (edist_set ε μ1 μ2).
Proof.
split; first by exists 0; rewrite -in_setE; apply: z_in_edistp ε μ1 μ2.
exists 1; apply/ubP=> y [a ->]; rewrite ler_wnDr ?le1_pr //=; last exact: pmf_prob_le1.
by rewrite oppr_le0 mulr_ge0 // (pmf_prob_ge0, ge0_Ω).
Qed.

(* -------------------------------------------------------------------- *)
Lemma edist_xx ε (μ : distr A) : edist ε μ μ = 0.
Proof.
rewrite /edist; case: ltrP => // ge0_e.
apply/max_sup=> /=; split; first by rewrite -in_setE; apply/z_in_edistp.
apply/ubP=> y [a ->]; rewrite subr_le0 ler_peMl //.
  by apply/pmf_prob_ge0. by rewrite Ω_ge1.
Qed.

(* -------------------------------------------------------------------- *)
Lemma ge0_edist ε (μ1 μ2 : distr A) : 0 <= edist ε μ1 μ2.
Proof.
rewrite /edist; case: ltrP => //ge0_e; apply/sup_upper_bound.
  by apply/has_sup_edistp. by rewrite -in_setE; apply/z_in_edistp.
Qed.

(* -------------------------------------------------------------------- *)
Lemma ler_edist ε ε' (μ1 μ2 : distr A) :
  0 <= ε' <= ε -> edist ε μ1 μ2 <= edist ε' μ1 μ2.
Proof.
case/andP=> ge0_e' le_e; rewrite /edist !ltNge.
rewrite ge0_e' (le_trans ge0_e' le_e) /=; apply/sup_le; first last.
- by apply/has_sup_edistp.
- by exists 0; rewrite -in_setE; apply/z_in_edistp.
move=> x [S xE]; rewrite xE; apply/downP.
exists (\P_[μ1] S - Ω ε' * \P_[μ2] S); first by exists S.
by rewrite lerD // lerN2 ler_wpM2r ?pmf_prob_ge0 // mono_Ω.
Qed.

(* -------------------------------------------------------------------- *)
Lemma edist_le ε δ (μ1 μ2 : distr A) : 0 <= ε ->
  reflect
    (forall S, \P_[μ1] S <= Ω ε * \P_[μ2] S + δ)
    (edist ε μ1 μ2 <= δ).
Proof.
move=> ge0_e; rewrite edistE //; apply: (iffP idP).
  move=> sle S; rewrite -lerBlDl (le_trans _ sle) //.
  apply/sup_upper_bound; first by apply/has_sup_edistp.
  by exists S.
move=> led; rewrite ge_sup //.
  by case: (has_sup_edistp ε μ1 μ2).
by apply/ubP=> x [S ->]; rewrite lerBlDr addrC.
Qed.

(* -------------------------------------------------------------------- *)
Lemma edist_le_supp ε δ (μ1 μ2 : distr A) : 0 <= ε ->
    (forall S, {subset S <= [predU supp μ1 & supp μ2]} ->
      \P_[μ1] S <= Ω ε * \P_[μ2] S + δ)
  -> (edist ε μ1 μ2 <= δ).
Proof.
move=> ge0_e; set P := [predU supp μ1 & supp μ2] => h.
apply/edist_le=> // S ; rewrite (pmf_probID _ P μ1) (pmf_probID _ P μ2).
rewrite mulrDr addrAC lerD //; first by apply/h=> x /andP[].
by rewrite !pmf_prob_eq0 ?mulr0 // => x {}h; rewrite !inE h ?orbT andbF.
Qed.

(* -------------------------------------------------------------------- *)
Lemma edist_le_pp ε δ (μ1 μ2 : distr A) : 0 <= ε -> 0 <= δ ->
  reflect
    (exists2 di,
        (esummable [set: A] (EFin \o di)
         /\ (\esum_(x in [set: A]) (di x)%:E <= δ%:E)%E) &
       [/\ forall x, 0 <= di x & forall x, μ1 x <= Ω ε * μ2 x + di x])
    (edist ε μ1 μ2 <= δ).
Proof.
move=> ge0_e ge0_d; apply: (iffP idP) => [led|].
* pose di x := \P_[μ1] (pred1 x) - Ω ε * \P_[μ2] (pred1 x).
  have h S: uniq S -> \sum_(i <- S) Num.max 0 (di i) <= δ.
    move=> uqS; pose S' := [seq x <- S | 0 < di x].
    rewrite (bigID [pred x | 0 < di x]) /= addrC big1 ?add0r.
      by move=> x lt0_dix; rewrite max_l 1?leNgt.
    rewrite (eq_bigr di) => [x gt0_dix|].
      by rewrite max_r 1?ltW.
    rewrite -big_filter -/S'; apply/(le_trans _ led).
    rewrite edistE //; apply/sup_upper_bound.
      by apply/has_sup_edistp.
    exists (ssrbool.mem S'); rewrite !pmf_prob_mem ?filter_uniq //.
    rewrite mulr_sumr -sumrB; apply/eq_bigr.
    by move=> i _; rewrite /di -!pmf_prob_pred1.
  pose dd x := Num.max 0 (di x).
  have ge0_dd x : 0 <= dd x by rewrite /dd le_max lexx.
  (* the finite-subsum bound [h] is exactly the [ereal_sup] bound *)
  have key : (\esum_(x in [set: A]) (dd x)%:E <= δ%:E)%E.
    rewrite ge0_esum; first by move=> x _; rewrite lee_fin.
    apply: ge_ereal_sup => _ [B [finB _] <-].
    rewrite fsbig_finite; first exact: finB.
    by rewrite sumEFin lee_fin; apply/h/fset_uniq.
  exists dd; last first.
  + split=> x; first exact: ge0_dd.
    by rewrite -lerBlDl /dd le_max /di -!pmf_prob_pred1 lexx orbT.
  split=> //; rewrite esummableE.
  rewrite (eq_esum _ _ (fun x => (dd x)%:E)).
  + by move=> x _ /=; rewrite (ger0_norm (ge0_dd x)).
  rewrite ge0_fin_numE; first by apply: esum_ge0 => x _; rewrite lee_fin.
  by apply: (le_lt_trans key); rewrite ltry.
case=> di [sm_di led] [ge0_di lemu]; apply/edist_le => // S.
rewrite -lee_fin EFinD EFinM !prE.
rewrite -esumZ; first by move=> t _; rewrite lee_fin mulr_ge0 ?ler0n.
apply: (@le_trans _ _ (\esum_(t in [set: A])
   ((Ω ε)%:E * ((S t)%:R * μ2 t)%:E + ((S t)%:R * di t)%:E))%E).
+ apply: le_esum => t _; rewrite -EFinM -EFinD lee_fin mulrCA -mulrDr.
  by apply: ler_wpM2l; [exact: ler0n | exact: lemu].
rewrite esumD.
+ by move=> t _; rewrite mule_ge0 ?lee_fin ?ge0_Ω // mulr_ge0 ?ler0n.
+ by move=> t _; rewrite lee_fin mulr_ge0 ?ler0n.
apply: leeD2l; apply: (le_trans _ led).
apply: le_esum => t _; rewrite lee_fin.
by case: (S t); rewrite /= ?mul1r ?mul0r ?ge0_di.
Qed.
End EDistTheory.

(* -------------------------------------------------------------------- *)
Notation opred P := [pred x | P (Some x)].

(* -------------------------------------------------------------------- *)
Section ELift.
Context {A B : choiceType}.

Definition deliftL (μ : distr (A * option B)) : distr (option A * option B) :=
  pmf_margin (fun xy => (Some xy.1, xy.2)) μ.

Definition deliftR (μ : distr (option A * B)) : distr (option A * option B) :=
  pmf_margin (fun xy => (xy.1, Some xy.2)) μ.

Lemma deliftLE (μ : distr (A * option B)) a b :
  deliftL μ (a, b) = if a is Some a then μ (a, b) else 0.
Proof.                  (* FIXME: general lemma when f is injective *)
rewrite -[LHS]/(pmf_margin (fun xy => (Some xy.1, xy.2)) μ (a, b)).
rewrite pmf_marginE ; case: a => /= [a|]; last first.
+ rewrite (eq_esum _ _ (fun _ => 0%E)); first by move=> x _ /=; rewrite mul0r.
  by rewrite esum0.
rewrite (eq_esum _ _ (fun x => if (a, b) == x then (μ x)%:E else 0%E)).
+ move=> [x1 x2] _; rewrite !xpair_eqE /=.
  rewrite [a == x1]eq_sym [b == x2]eq_sym.
  by case: ((x1 == a) && (x2 == b)); rewrite ?mul1r ?mul0r.
by rewrite esum_if_eq_op_set1.
Qed.

Lemma deliftRE (μ : distr (option A * B)) a b :
  deliftR μ (a, b) = if b is Some b then μ (a, b) else 0.
Proof.
rewrite -[LHS]/(pmf_margin (fun xy => (xy.1, Some xy.2)) μ (a, b)).
rewrite pmf_marginE; case: b => /= [b|]; last first.
+ rewrite (eq_esum _ _ (fun _ => 0%E)).
  * by move=> [x1 x2] _; rewrite xpair_eqE /= andbF mul0r.
  by rewrite esum0.
rewrite (eq_esum _ _ (fun x => if (a, b) == x then (μ x)%:E else 0%E)).
+ move=> [x1 x2] _; rewrite !xpair_eqE /=.
  rewrite [a == x1]eq_sym [b == x2]eq_sym.
  by case: ((x1 == a) && (x2 == b)); rewrite ?mul1r ?mul0r.
by rewrite esum_if_eq_op_set1.
Qed.

End ELift.

Section ELiftTheory.
Context {A B : choiceType} (ε δ : R).
Context (μ1 : distr A) (μ2 : distr B) (P : pred (A * B)).

Local Notation elift_r μ :=
 [/\ pmf1 μ.1 =1 μ1, pmf2 μ.2 =1 μ2
   , (forall a b, (a, Some b) \in supp μ.1 -> P (a, b))
   , (forall a b, (Some a, b) \in supp μ.2 -> P (a, b))
   & edist ε (deliftL μ.1) (deliftR μ.2) <= δ].

Local Notation T :=
  (distr (A * option B) * distr (option A * B))%type.

Definition elift := { μ : T | elift_r μ }.

Hypothesis η : elift.

Lemma elift_dfstL : pmf1 (tag η).1 =1 μ1.
Proof. by case: (tagged η). Qed.

Lemma elift_dsndR : pmf2 (tag η).2 =1 μ2.
Proof. by case: (tagged η). Qed.

Lemma elift_dsuppL :
  forall a b, (a, Some b) \in supp (tag η).1 -> P (a, b).
Proof. by case: (tagged η). Qed.

Lemma elift_dsuppR :
  forall a b, (Some a, b) \in supp (tag η).2 -> P (a, b).
Proof. by case: (tagged η). Qed.

Lemma elift_edist :
  edist ε (deliftL (tag η).1) (deliftR (tag η).2)  <= δ.
Proof. by case: (tagged η). Qed.
End ELiftTheory.

(* -------------------------------------------------------------------- *)
Section ELiftFundamental.
Context {A B : choiceType} (ε δ : R).
Context (μ1 : distr A) (μ2 : distr B).
Context (Ea : pred A) (Eb : pred B).

Hypothesis ge0_ε : 0 <= ε.
Hypothesis ge0_δ : 0 <= δ.

Lemma elift_fundamental :
    elift ε δ μ1 μ2 [pred xy | (xy.1 \in Ea) ==> (xy.2 \in Eb)]
  -> \P_[μ1] Ea <= Ω ε * \P_[μ2] Eb + δ.
Proof.
case=> -[/= μL μR] [EL ER rgL rgR /edist_le -/(_ ge0_ε) /= le_δ].
pose T := [pred ab : option A * option B
  | if ab is (Some a, _) then a \in Ea else false].
move/(_ T): le_δ; rewrite !pmf_prob_margin /= => /le_trans.
rewrite -(eqr_pr _ EL) -(eqr_pr _ ER) !pmf_prob_margin; apply.
rewrite lerD2r ler_pM2l ?gt0_Ω //; apply /le_mem_pmf_prob.
by case=> [[a|] b] //=; rewrite !inE /= => /rgR /implyP.
Qed.
End ELiftFundamental.

(* -------------------------------------------------------------------- *)
Section ELiftBnd.
Context {A B : choiceType} (ε δ : R).
Context (μ1 : distr A) (μ2 : distr B) (P : pred (A * B)).

Hypothesis ge0_ε : 0 <= ε.
Hypothesis ge0_δ : 0 <= δ.
Hypothesis ed : elift ε δ μ1 μ2 P.

Local Notation T := (distr (A * option B) * distr (option A * B))%type.

Local Notation elift_r μ :=
 [/\ pmf1 μ.1 =1 μ1, pmf2 μ.2 =1 μ2
   , (forall a b, (a, Some b) \in supp μ.1 -> P (a, b))
   , (forall a b, (Some a, b) \in supp μ.2 -> P (a, b))
   & edist ε (deliftL μ.1) (deliftR μ.2) <= δ].

(* Named [bnd], not [R]: [R] is now the ambient [realType] section variable. *)
Local Notation bnd η := (forall a b,
  η.2 (Some a, b) <= η.1 (a, Some b) <= Ω ε * η.2 (Some a, b)).

Lemma elift_bnd : elift ε δ μ1 μ2 P -> { η : T | elift_r η /\ bnd η }.
Proof.
case=> -[ηL ηR] /= [eqL eqR hSL hSR hD].
(* [ML]/[MR] is the part of [ηL]/[ηR] matched by the other witness.  The  *)
(* rest, [ζL = ηL - ML] / [ζR = ηR - MR], is pushed to the [None]         *)
(* column/row ([NL]/[NR]), and [θL]/[θR] are the pointwise sums.          *)
pose ML p := Num.min (ηL p) (Ω ε * deliftR ηR (Some p.1, p.2)).
pose MR p := Num.min (deliftL ηL (p.1, Some p.2)) (ηR p).
have ge0_ML p : 0 <= ML p by rewrite le_min subpmf_ge0 mulr_ge0 ?ge0_Ω.
have ge0_MR p : 0 <= MR p by rewrite le_min !subpmf_ge0.
have le_ML p : ML p <= ηL p by rewrite ge_min lexx.
have le_MR p : MR p <= ηR p by rewrite ge_min lexx orbT.
have hζ (U : choiceType) (η : distr U) (M : U -> R) :
  (forall p, 0 <= M p) -> (forall p, M p <= η p) -> subpmf_sum (fun p => η p - M p).
+ move=> M0 leM; apply: (subpmf_sum_le (mu := η)) => p.
  - by rewrite subr_ge0 leM.
  - by rewrite lerBlDr lerDl M0.
pose Ld : distr (A * option B) := mksubpmf (subpmf_sum_le ge0_ML le_ML).
pose Rd : distr (option A * B) := mksubpmf (subpmf_sum_le ge0_MR le_MR).
pose ζL : distr (A * option B) := mksubpmf (hζ _ _ _ ge0_ML le_ML).
pose ζR : distr (option A * B) := mksubpmf (hζ _ _ _ ge0_MR le_MR).
pose NL : distr (A * option B) := pmf_margin (fun p => (p.1, None)) ζL.
pose NR : distr (option A * B) := pmf_margin (fun p => (None, p.2)) ζR.
have ηLE p : ηL p = Ld p + ζL p by rewrite /= addrC subrK.
have ηRE p : ηR p = Rd p + ζR p by rewrite /= addrC subrK.
have wL : dweight Ld + dweight NL <= 1.
+ rewrite /NL pmf_prob_margin (eq_pmf_prob (B := predT)) //.
  by rewrite -(pmf_probD _ ηLE) pmf_prob_le1.
have wR : dweight Rd + dweight NR <= 1.
+ rewrite /NR pmf_prob_margin (eq_pmf_prob (B := predT)) //.
  by rewrite -(pmf_probD _ ηRE) pmf_prob_le1.
pose θL : distr (A * option B) := mksubpmf (subpmf_sumD wL).
pose θR : distr (option A * B) := mksubpmf (subpmf_sumD wR).
have NLS a b : NL (a, Some b) = 0.
+ by apply: pmf_bind_eq0 => p _; rewrite xpair_eqE /= andbF.
have NRS a b : NR (Some a, b) = 0.
+ by apply: pmf_bind_eq0 => p _; rewrite xpair_eqE.
have θLE a b : θL (a, Some b) = Num.min (ηL (a, Some b)) (Ω ε * ηR (Some a, b)).
+ by rewrite -[LHS]/(ML (a, Some b) + NL (a, Some b)) NLS addr0 /ML deliftRE.
have θRE a b : θR (Some a, b) = Num.min (ηL (a, Some b)) (ηR (Some a, b)).
+ by rewrite -[LHS]/(MR (Some a, b) + NR (Some a, b)) NRS addr0 /MR deliftLE.
have le1 a b: θR (Some a, b) <= θL (a, Some b).
+ rewrite θLE θRE le_min ge_min lexx /=.
  by rewrite ge_min ler_peMl ?orbT /= ?(subpmf_ge0, Ω_ge1).
have le2 a b: θL (a, Some b) <= Ω ε * θR (Some a, b).
+ rewrite θLE θRE minr_pMr ?ge0_Ω // le_min !ge_min.
  by rewrite lexx orbT andbT ler_peMl // (subpmf_ge0, Ω_ge1).
exists (θL, θR); split; [split | by move=> a b; apply/andP].
+ move=> a; rewrite -eqL (pmf_marginD _ _ ηLE).
  rewrite (pmf_marginD (mu := θL) (mu1 := Ld) (mu2 := NL) _ _ (fun=> erefl)).
  by rewrite /NL dmargin_comp.
+ move=> b; rewrite -eqR (pmf_marginD _ _ ηRE).
  rewrite (pmf_marginD (mu := θR) (mu1 := Rd) (mu2 := NR) _ _ (fun=> erefl)).
  by rewrite /NR dmargin_comp.
+ move=> a b; rewrite mem_supp θLE => h; apply/hSL; rewrite mem_supp.
  by apply: contra h => /eqP->; rewrite min_l ?mulr_ge0 ?ge0_Ω.
+ move=> a b; rewrite mem_supp θRE => h; apply/hSR; rewrite mem_supp.
  by apply: contra h => /eqP->; rewrite min_r.
apply/edist_le => //= X; rewrite (pmf_probID _ (isSome \o snd)).
set E : pred (option A * option B) := (X in \P_[_] X + _).
have: \P_[deliftL θL] E <= Ω ε * \P_[deliftR θR] E.
- rewrite -lee_fin EFinM !prE.
  rewrite -esumZ; first by move=> t _; rewrite lee_fin mulr_ge0 ?ler0n.
  apply: le_esum => -[a b] _; rewrite -EFinM lee_fin.
  rewrite mulrCA; case/boolP: (E (a, b)); rewrite ?(mul0r, mul1r) //.
  rewrite deliftLE deliftRE; case: a b => [a|] [b|] //.
  * by rewrite /E !inE andbF.
  * by move=> _; rewrite mulr_ge0 // ge0_Ω.
  * by move=> _; rewrite mulr0.
set p := (X in _ + X); rewrite -(lerD2r p).
move/le_trans; apply; apply/lerD.
- apply/ler_wpM2l; first by apply/ge0_Ω.
  by apply/le_mem_pmf_prob=> /= ab _ /andP[].
pose Z : pred (option A * option B) := (pred1 None) \o snd.
rewrite {E}/p; apply/(@le_trans _ _ (\P_[deliftL θL] Z)).
- by apply/le_mem_pmf_prob=> /= -[a [b|]] _; rewrite inE ?andbF.
(* the [None] column of [θL] gets nothing from [Ld] and all of [ζL] *)
have -> : \P_[deliftL θL] Z = \P_[Ld] [pred p | p.2 == None] + dweight ζL.
- rewrite /deliftL pmf_prob_margin.
  rewrite (pmf_probD (mu := θL) (mu1 := Ld) (mu2 := NL) _ (fun=> erefl)).
  by rewrite /NL pmf_prob_margin; congr (_ + _); apply: eq_pmf_prob.
have -> : \P_[Ld] [pred p | p.2 == None] = 0.
- apply: pmf_prob_eq0 => -[a [b|]] //; rewrite mem_supp.
  by rewrite -[Ld _]/(ML (a, None)) /ML deliftRE /= mulr0 min_r ?eqxx.
have -> : dweight ζL = dweight (deliftL ζL).
- by rewrite /deliftL pmf_prob_margin; apply: eq_pmf_prob.
(* [ζL] is the positive part of the deficit, supported on [S] *)
pose S (ab : option A * option B) := deliftL ηL ab > Ω ε * deliftR ηR ab.
move/edist_le: (hD) => -/(_ ge0_ε) -/(_ S) hS.
rewrite add0r -(lerD2r (Ω ε * \P_[deliftR ηR] S)) [X in _ <= X]addrC.
apply: (le_trans _ hS); apply: le_pmf_probZ => [|[[a|] b]]; first exact: ge0_Ω.
- rewrite /S !deliftLE /= /ML /=; case: ltP => _.
  + by rewrite !mul1r subrK.
  + by rewrite subrr !mul0r mulr0 addr0.
by rewrite /S !deliftLE ltNge mulr_ge0 ?ge0_Ω //= !mul0r mulr0 addr0.
Qed.

(* -------------------------------------------------------------------- *)
Section ELiftBndTheory.
Hypothesis η : { η : T | elift_r η /\ bnd η }.

Lemma exlift_dfstL : pmf1 (tag η).1 =1 μ1.
Proof. by case: (tagged η); case. Qed.

Lemma exlift_dsndR : pmf2 (tag η).2 =1 μ2.
Proof. by case: (tagged η); case. Qed.

Lemma exlift_dsuppL :
  forall a b, (a, Some b) \in supp (tag η).1 -> P (a, b).
Proof. by case: (tagged η); case. Qed.

Lemma exlift_dsuppR :
  forall a b, (Some a, b) \in supp (tag η).2 -> P (a, b).
Proof. by case: (tagged η); case. Qed.

Lemma exlift_edist :
  edist ε (deliftL (tag η).1) (deliftR (tag η).2)  <= δ.
Proof. by case: (tagged η); case. Qed.

Lemma exlift_leLR a b :
  (tag η).1 (a, Some b) <= Ω ε * (tag η).2 (Some a, b).
Proof. by case: (tagged η) => _ /(_ a b) /andP[]. Qed.

Lemma exlift_leRL a b :
  (tag η).2 (Some a, b) <= (tag η).1 (a, Some b).
Proof. by case: (tagged η) => _ /(_ a b) /andP[]. Qed.
End ELiftBndTheory.
End ELiftBnd.

End truc.
