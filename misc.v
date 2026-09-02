(* -------------------------------------------------------------------- *)
From HB                 Require Import structures.
From mathcomp           Require Import boot order.
From mathcomp.algebra   Require Import algebra.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.classical Require Import cardinality fsbigop.
From mathcomp.finmap    Require Import finmap.
From mathcomp.reals     Require Import reals.
From mathcomp.classical Require Import filter.
From mathcomp.analysis  Require Import esum subpmf ereal.
From mathcomp.analysis  Require Import sequences normedtype topology.
From mathcomp.classical Require Import unstable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Import GRing.Theory Num.Theory Order.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope subpmf_scope.

(* -------------------------------------------------------------------- *)
Local Notation "← x" := (inl x) (at level 2).
Local Notation "→ x" := (inr x) (at level 2).

(* -------------------------------------------------------------------- *)
Notation IFP := (if _ then _ else _)%pattern.
Notation IFC := (X in if X then _ else _)%pattern.
Notation IFT := (X in if _ then X else _)%pattern.
Notation IFF := (X in if _ then _ else X)%pattern.

(* -------------------------------------------------------------------- *)
Notation "f '<=1' g" := (forall x, f x <= g x)
  (at level 70, no associativity).
Notation "f '<=2' g" := (forall x y, f x y <= g x y)
  (at level 70, no associativity).

(* -------------------------------------------------------------------- *)
Lemma fun2_if {A B C : Type} (f : A -> B -> C) b vT1 vT2 vF1 vF2 :
  f (if b then vT1 else vF1) (if b then vT2 else vF2)
  = if b then f vT1 vT2 else f vF1 vF2.
Proof. by case: b. Qed.

(* -------------------------------------------------------------------- *)
Lemma forallPn {T : finType} (P : pred T) :
  reflect (exists x : T, ~ P x) (~~ [forall x : T, P x]).
Proof. by rewrite negb_forall; apply/'exists_negP. Qed.

(* -------------------------------------------------------------------- *)
Lemma existsPn {T : finType} (P : pred T) :
  reflect (forall x : T, ~ P x) (~~ [exists x : T, P x]).
Proof. by rewrite negb_exists; apply/'forall_negP. Qed.

(* -------------------------------------------------------------------- *)
Section FSplit.
  Context {T : Type} (n p : nat).
  Context (fn : 'I_n -> T) (fp : 'I_p -> T).

  Definition fsplit i :=
    match split i with
    | inl i1 => fn i1
    | inr i2 => fp i2
    end.

  Lemma fsplitl (i : 'I_n) : fsplit (lshift p i) = fn i.
  Proof.
    rewrite /fsplit; case: splitP => j.
    + by rewrite /lshift => /= /(ord_inj) ->.
    + rewrite /lshift /= => iE; have := ltn_ord i.
      by rewrite iE -{2}[n]addn0 ltn_add2l ltn0.
  Qed.

  Lemma fsplitr (i : 'I_p) : fsplit (rshift n i) = fp i.
  Proof.
    rewrite /fsplit; case: splitP => j; rewrite /rshift /= => jE.
     + by have := ltn_ord j; rewrite -jE -{2}[n]addn0 ltn_add2l ltn0.
     + move /addnI: jE.
       by rewrite /lshift => /= /(ord_inj) ->.
  Qed.

  Definition fsplitlr := (@fsplitl, @fsplitr).
End FSplit.

(* -------------------------------------------------------------------- *)
Section BigFSplit.
  Context {T R : Type} (idx : R) (op : Monoid.com_law idx).
  Context {n p : nat} (Fn : 'I_n -> R) (Fp : 'I_p -> R).

  Lemma big_fsplit :
    \big[op/idx]_(i < n + p) fsplit Fn Fp i =
      op (\big[op/idx]_(i < n) Fn i) (\big[op/idx]_(i < p) Fp i).
  Proof.
    rewrite big_split_ord; congr (op _ _).
    + by apply/eq_bigr=> /= i _; rewrite fsplitl.
    + by apply/eq_bigr=> /= i _; rewrite fsplitr.
  Qed.
End BigFSplit.

(* -------------------------------------------------------------------- *)
Lemma splitl m1 m2 (z : 'I_m1) : split (lshift m2 z) = inl _ z.
Proof. case: splitP => j /=.
       + by move/(can_inj (valKd _)) => -/(_ z) ->.
       + by move/eqP; rewrite ltn_eqF // ltn_addr.
Qed.

Lemma splitr m1 m2 (z : 'I_m2) : split (rshift m1 z) = inr _ z.
Proof. case: splitP => j /= /eqP.
       + by rewrite gtn_eqF // ltn_addr.
       + by rewrite eqn_add2l => /eqP /(can_inj (valKd _)) -/(_ z) ->.
Qed.

Definition splitlr := (splitl, splitr).

(* -------------------------------------------------------------------- *)
Section SplitInd.
  Context (m1 m2 : nat) (P : 'I_(m1 + m2) -> Prop).

  Hypothesis hl : forall i, P (lshift _ i).
  Hypothesis hr : forall i, P (rshift _ i).

  Lemma splitW i : P i.
  Proof. case: (splitP i) => j eq.
         + suff ->: i = lshift _ j by apply/hl. by apply/val_eqP/eqP.
         + suff ->: i = rshift _ j by apply/hr. by apply/val_eqP/eqP.
  Qed.
End SplitInd.

(* --------------------------------------------------------------------- *)
Lemma tnth_cat {T : Type} {n m} (t1 : n.-tuple T) (t2 : m.-tuple T) i :
  tnth [tuple of t1 ++ t2] i =
    match split i with
    | inl i => tnth t1 i
    | inr i => tnth t2 i
    end.
Proof.
  elim/splitW: i=> i; rewrite splitlr.
  + rewrite (tnth_nth (tnth t1 i)) nth_cat size_tuple /=.
    by rewrite ltn_ord -tnth_nth.
  + rewrite (tnth_nth (tnth t2 i)) nth_cat size_tuple /=.
    by rewrite ltnNge leq_addr /= addKn -tnth_nth.
Qed.

Lemma tnth_catl {T : Type} {n m} (t1 : n.-tuple T) (t2 : m.-tuple T) i :
  tnth [tuple of t1 ++ t2] (lshift _ i) = tnth t1 i.
Proof. by rewrite tnth_cat splitl. Qed.

Lemma tnth_catr {T : Type} {n m} (t1 : n.-tuple T) (t2 : m.-tuple T) i :
  tnth [tuple of t1 ++ t2] (rshift _ i) = tnth t2 i.
Proof. by rewrite tnth_cat splitr. Qed.

Definition tnth_catlr := (@tnth_catl, @tnth_catr).

(* -------------------------------------------------------------------- *)
Section Extrema.
  Context {R : realDomainType} {I : finType} (P : pred I) (F : I -> R).

  Hypothesis hP : (exists i, P i).

  Local Lemma arg_min_proof :
    exists i, P i && [forall (j | P j), (F i <= F j)%R].
  Proof.
    pose s := [seq i <- enum I | P i]; pose i0 := xchoose hP.
    suff: exists2 i, i \in s & (forall j, j \in s -> (F i <= F j)%R).
    + case=> i; rewrite mem_filter => /andP[Pi _] mini; exists i.
      apply/andP; split=> //; apply/forall_inP => j Pj.
      by apply/mini; rewrite mem_filter Pj mem_enum.
      have: s != [::]; first rewrite -has_filter.
    + by apply/hasP; exists i0; [rewrite mem_enum | apply/xchooseP].
      elim: s => {i0} // i s ih _; case: (s =P [::]) => [{ih}->|].
    + by exists i => [|j]; rewrite mem_seq1 => // /eqP ->.
           move/eqP=> /ih[{ih} j j_in_s ih]; case: (lerP (F i) (F j)).
           + move=> le_FiFj; exists i; first by rewrite mem_head.
             move=> k; rewrite in_cons => /orP[/eqP->//|/ih].
             by apply/(le_trans le_FiFj).
           + move/ltW=> le_FjFi; exists j; first by rewrite mem_behead.
             by move=> k; rewrite in_cons => /orP[/eqP->|/ih].
  Qed.

  Definition arg_minr := (xchoose arg_min_proof).

  Arguments arg_minr : simpl never.

  CoInductive extremum_spec : I -> Type :=
    ExtremumSpec i of P i & (forall j, P j -> (F i <= F j)%R)
      : extremum_spec i.

  Lemma arg_minrP : extremum_spec arg_minr.
  Proof.
    by have /andP[Px /forall_inP Plex] := xchooseP arg_min_proof.
  Qed.
End Extrema.

(* -------------------------------------------------------------------- *)
Section SpanP.
  Context {K : fieldType} {vT: vectType K}.

  Lemma spanP {n} (X : n.-tuple vT) (x : vT) :
    reflect
      (exists μ, x = \sum_i μ i *: tnth X i)
      (x \in <<X>>%VS).
  Proof.
    apply: (iffP idP) => /=.
    + move/coord_span => ->; exists (fun i => coord X i x).
     by apply/eq_bigr=> /= i _; rewrite (tnth_nth 0).
    + case=> μ ->; rewrite span_def big_tuple; apply/memv_sumP => /=.
      exists (fun i => μ i *: tnth X i) => // i _.
      by apply/vlineP; exists (μ i).
  Qed.
End SpanP.

(* -------------------------------------------------------------------- *)
Section FreeSub.
  Context {K : fieldType} {vT : vectType K}.

  Lemma sub_free (X Y : seq vT) :
    {subset X <= Y} -> free Y -> uniq X -> free X.
  Proof.
    move=> leXY frY uqX; have /permPl peq := perm_filterC (mem X) Y.
    have := frY; rewrite -(perm_free peq) => /catl_free.
    rewrite -(@perm_free _ _ X) //; apply/uniq_perm => // [|x].
    + by rewrite filter_uniq // free_uniq.
    + by rewrite mem_filter andbC; apply/esym/andb_idl => /leXY.
  Qed.
End FreeSub.

(* -------------------------------------------------------------------- *)
Section PR.
Context {R : realType}.

Lemma sum_eq_set {T: finType} : forall F : T -> \bar R,
  (\sum_(i \in [set: T]) F i = \sum_(i : T) F i)%E.
Proof.
  move=> F; rewrite fsbig_finite//=.
  apply: perm_big; apply: uniq_perm.
    - exact: fset_uniq.
    - exact: index_enum_uniq.
    - by move=> i; rewrite mem_index_enum in_fset_set //= in_setT.
Qed.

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

(* -------------------------------------------------------------------- *)
Lemma eqr_pr {T : choiceType} (mu1 mu2 : R.-pmf T) E :
  mu1 =1 mu2 -> \P_[mu1] E = \P_[mu2] E.
Proof. by move=> eq; apply/eqr_in_pr. Qed.
End PR.

(* -------------------------------------------------------------------- *)
Lemma perm_cat2lE {T : eqType} (s1 s2 s3 : seq T) :
  perm_eq s2 s3 -> perm_eql (s1 ++ s2) (s1 ++ s3).
Proof. by move=> h; apply/permPl; rewrite perm_cat2l. Qed.

(* -------------------------------------------------------------------- *)
Lemma perm_cat2rE {T : eqType} (s1 s2 s3 : seq T) :
  perm_eq s2 s3 -> perm_eql (s2 ++ s1) (s3 ++ s1).
Proof. by move=> h; apply/permPl; rewrite perm_cat2r. Qed.

(* -------------------------------------------------------------------- *)
Lemma perm_cat {T : eqType} (s1 s2 t1 t2 : seq T) :
  perm_eq s1 t1 -> perm_eq s2 t2 -> perm_eq (s1 ++ s2) (t1 ++ t2).
Proof.
  by move=> h1 h2; rewrite (perm_cat2rE _ h1) perm_cat2l.
Qed.

(* -------------------------------------------------------------------- *)
Lemma enum_bool_perm : perm_eq (enum {: bool}) [:: true; false].
Proof.
  by rewrite enumT  Finite.enum.unlock.
 Qed.

(* -------------------------------------------------------------------- *)
Lemma enum_sum_perm {T U : finType} :
  perm_eq
    (enum {: T + U})
    ([seq ← t | t : T] ++ [seq → u | u : U]).
Proof.
  have inj_inl: injective inl by move=> T1 T2 x y [].
  have inj_inr: injective inr by move=> T1 T2 x y [].
  apply/uniq_perm; rewrite ?enum_uniq //.
  + rewrite cat_uniq ?map_inj_uniq -?enumT ?enum_uniq ?andbT //=.
    by apply/hasPn=> /= x /mapP[u _ ->]; apply/mapP; case.
    move=> x; apply/esym; rewrite mem_cat mem_enum [in RHS]/in_mem /=.
    by apply/orP; case: x => [t|u]; [left|right]; apply/map_f; rewrite enumT.
Qed.

(* -------------------------------------------------------------------- *)
Lemma enum_option_perm {T : finType} :
  perm_eq
    (enum {: option T})
    (None :: [seq Some t | t : T]).
Proof.
  apply/uniq_perm; rewrite ?enum_uniq //=.
  + apply/andP; split.
    * by apply/negP=> /mapP[].
    * by rewrite map_inj_uniq ?enum_uniq // => x y [].
      move=> x; apply/esym; rewrite mem_enum [in RHS]/in_mem /=.
      by case: x => [x|] //=; apply/map_f; rewrite enumT.
Qed.

(* -------------------------------------------------------------------- *)
Section BigOp.
  Context {R : Type} (idx : R) (op : Monoid.com_law idx).

  Local Notation "1" := idx.
  Local Notation "'*%M'" := op (at level 0).
  Local Notation "x * y" := (op x y).

  Lemma big_sum {I J : finType} (P : pred (I + J)) (F : I + J -> R) :
    \big[op/1]_(ij | P ij) F ij =
      (\big[op/1]_(i | P (← i)) F (← i))
      * (\big[op/1]_(j | P (→ j)) F (→ j)).
  Proof.
    rewrite /index_enum -!enumT (perm_big _ enum_sum_perm).
    by rewrite big_cat !big_map.
  Qed.

  Lemma big_option {I : finType} (P : pred (option I)) (F : option I -> R) :
    \big[op/1]_(ij | P ij) F ij =
      (if P None then F None else 1)
      * (\big[op/1]_(i | P (Some i)) F (Some i)).
  Proof.
    rewrite /index_enum -!enumT (perm_big _ enum_option_perm) big_cons.
    by rewrite -[IFF](Monoid.mul1m op) -fun2_if if_same big_map.
  Qed.
End BigOp.

(* -------------------------------------------------------------------- *)
Section Uniq.
  Context {T : eqType} (x0 : T).

  Implicit Types (s : seq T).

  Lemma uniqPn s :
    reflect
      (exists i j, [/\ i < j, j < size s & nth x0 s i = nth x0 s j])%N
      (~~ uniq s).
  Proof.
    apply: (iffP idP) => [|[i [j [ltij ltjs]]]]; last first.
    by apply: contra_eqN => Us; rewrite nth_uniq ?ltn_eqF // (ltn_trans ltij).
    elim: s => // x s IHs /nandP[/negbNE | /IHs[i [j]]]; last by exists i.+1, j.+1.
    by exists 0%N, (index x s).+1; rewrite !ltnS index_mem /= nth_index.
  Qed.

  Lemma uniqP s :
    reflect
      {in [pred i | (i < size s)%N] &, injective (nth x0 s)}
      (uniq s).
  Proof.
    apply: (iffP idP) => [????? /eqP|]; first by rewrite nth_uniq // => /eqP.
    move=> nth_inj; apply/uniqPn => -[i [j [ltij ltjs /nth_inj ]]].
    by move=> /(_ (ltn_trans ltij ltjs)) /(_ ltjs) eq_ij; rewrite eq_ij ltnn in ltij.
  Qed.
End Uniq.

(* -------------------------------------------------------------------- *)
Section Ord.
  Context (n : nat).

  Definition double_ord_proof x : (x < n)%N -> (x.*2 < n.*2)%N.
  Proof. by rewrite ltn_double. Qed.

  Definition inc_double_ord_proof x : (x < n)%N -> (x.*2.+1 < n.*2)%N.
  Proof. by rewrite ltn_Sdouble. Qed.

  Definition double_ord (x : 'I_n) := Ordinal (double_ord_proof (ltn_ord x)).
  Definition inc_double_ord (x : 'I_n) := Ordinal (inc_double_ord_proof (ltn_ord x)).
End Ord.

(* -------------------------------------------------------------------- *)
Section Matrix.
  Context (R : pzRingType) (m n : nat).

  Lemma mulmx_sum_rowE (u : 'rV[R]_m) (A : 'M[R]_(m, n)) i :
    (u *m A) 0 i = \sum_j u 0 j * A j i.
  Proof.
    by rewrite mulmx_sum_row summxE; apply/eq_bigr => j _; rewrite !mxE.
  Qed.
End Matrix.

(* -------------------------------------------------------------------- *)
Lemma head_rot_index {T : eqType} (s : seq T) x :
  x \in s -> uniq s -> next s x = head x (rot (index x s).+1 s).
Proof.
  move/path.splitP=> [p1 p2]; rewrite -cats1 -catA => uq.
  rewrite !index_cat mem_seq1 /= !eqxx addn0.
  move: (uq); rewrite uniq_catC -catA => /=.
  case/andP; rewrite mem_cat negb_or => /andP[_ /negbTE ->] _.
  rewrite rotS; first by rewrite size_cat /= addnS ltnS leq_addr.
  rewrite rot_size_cat /= rot1_cons -nth0.
  rewrite -(next_rot (size p1)); first by rewrite -cat1s.
  rewrite rot_size_cat cat_cons next_nth mem_head.
  by case: (p2 ++ p1) => //=; rewrite eqxx.
Qed.

Lemma next_head {T : eqType} (s : seq T) x : next (x :: s) x = head x s.
Proof. by rewrite next_nth mem_head /= eqxx nth0. Qed.

(* -------------------------------------------------------------------- *)
Section CompMonoid.
  Context {T: Type}.

  Notation comp := (@comp T T T).

  Definition compA : associative comp.
  Proof. done. Qed.

  Definition compf1 : left_id idfun comp.
  Proof. done. Qed.

  Definition comp1f : right_id idfun comp.
  Proof. done. Qed.

HB.instance Definition comp_monoid :=
  Monoid.isLaw.Build (T -> T) idfun comp compA compf1 comp1f.
End CompMonoid.

(* -------------------------------------------------------------------- *)
Lemma eq_bigcomp {I T : Type} (P : pred I) (F1 F2 : I -> T -> T) r :
  (forall x, P x -> F1 x =1 F2 x)
  ->    \big[comp/idfun]_(x <- r | P x) F1 x
       =1 \big[comp/idfun]_(x <- r | P x) F2 x.
Proof.
  move=> eqF; elim: r => [|x r ih] v; first by rewrite !big_nil.
  rewrite !big_cons; case: ifP => //= Px.
  by rewrite ih; apply/eqF.
Qed.

Lemma homo_comp (f g : nat -> nat) :
  {homo f : m n / (m < n)%N}
  -> {homo g : m n / (m < n)%N}
  -> {homo f \o g : m n / (m < n)%N}.
Proof. by move=> hf hg m n /= ltmn; apply/hf/hg. Qed.

Lemma homo_bigcomp {I : Type} (P : pred I) (F : I -> nat -> nat) r :
  (forall x, P x -> {homo F x : m n / (m < n)%N})
  -> {homo \big[comp/idfun]_(x <- r | P x) F x : m n / (m < n)%N}.
Proof.
  move=> h; elim: r => [|x r ih]; first by rewrite !big_nil.
  move=> m n lt_mn; rewrite big_cons; case: ifPn => [/h Px|_].
  by apply/Px/ih. by apply/ih.
Qed.

Lemma homo_geidfun (f : nat -> nat) :
  {homo f : m n / (m < n)%N} -> forall n, (n <= f n)%N.
Proof.
  by move=> h; elim => // n ih; apply/(leq_ltn_trans ih)/h.
Qed.

Lemma homo_leq_mono (f : nat -> nat) :
  {homo f : m n / (m <  n)%N} ->
  {mono f : m n / (m <= n)%N}.
Proof.
  move=> mf m n /=; case: (leqP m n); last first.
  + by move/mf; rewrite leqNgt ltnS => /negbTE.
    by rewrite leq_eqVlt => /orP[/eqP->|/mf/ltnW //]; rewrite leqnn.
Qed.

Lemma homo_ltn_mono (f : nat -> nat) :
  {homo f : m n / (m < n)%N} ->
  {mono f : m n / (m < n)%N}.
Proof.
  move=> h x y; apply/idP/idP; [apply/contraLR | by apply/h].
  by rewrite -!leqNgt leq_eqVlt => /orP[/eqP->//|/h/ltnW].
Qed.

(* -------------------------------------------------------------------- *)
Lemma pmf_prob_pmf_restr {R : realType} {T : choiceType} (mu : R.-pmf T) D E :
  \P_[pmf_restr D mu] E = \P_[mu] [predI D & E].
Proof.
  rewrite /pmf_prob; congr fine.
  apply/eq_esum => x; rewrite pmf_restrE /in_mem /=.
  by case: (D x); case: (E x); rewrite !Monoid.simpm.
Qed.

(* -------------------------------------------------------------------- *)
Lemma hset {T: choiceType} :
  ([set: option T] `&` ~` [set None] = Some @` [set: T])%classic.
Proof.
  apply/seteqP; split=> o.
  - by case: o => [x|] /= [_ H]; [exists x | case: (H erefl)].
  - by move=> [x _ <-].
Qed.

Lemma esummable_option {R : realType} {T : choiceType} (S : option T ->  \bar R) :
  esummable [set: option T] S -> esummable [set: T] (S \o some ).
Proof.
rewrite !esummableE.
rewrite (esumID [set None] [set: option T]); first by move=> ? _; exact: abse_ge0.
rewrite setTI esum_set1 hset esum_image; first by move=> x y _ _ [->].
by rewrite fin_numD => /andP[].
Qed.

Lemma esum_option {R : realType} {T : choiceType} (S : option T -> \bar R) :
  esummable [set: option T] S ->
  esum [set: option T] S = esum [set: T] (S \o some) + (S None).
Proof.
move=> hS.
pose f1 := fun i : option T => if i \in ([set None])%classic then S i else 0.
pose f2 := fun i : option T => if i \in (~` [set None])%classic then S i else 0.
have hf1 : esummable [set: option T] f1.
  rewrite esummableE /f1.
  under eq_esum => i _ do rewrite (fun_if abse) abse0.
  rewrite -esum_mkcondr setTI esum_set1 abse_fin_num.
  by rewrite fin_num_abs; apply: (esummable_pinfty hS).
have hf2 : esummable [set: option T] f2.
  rewrite esummableE /f2.
  under eq_esum => i _ do rewrite (fun_if abse) abse0.
  rewrite -esum_mkcondr hset esum_image; first by move=> x y _ _ [->].
  have : esummable [set: T] (S \o some) by apply/esummable_option.
  by rewrite esummableE.
have e1 : esum [set: option T] f1 = S None.
  by rewrite /f1 -esum_mkcondr setTI esum_set1.
have e2 : esum [set: option T] f2 = esum [set: T] (S \o some).
  rewrite /f2 -esum_mkcondr hset esum_image; first by move=> x y _ _ [->].
  by [].
have hsum : esum [set: option T] S
  = (esum [set: option T] f1 + esum [set: option T] f2)%E.
  rewrite -(esummable_esumD hf1 hf2).
  apply: eq_esum => i _; rewrite /f1 /f2 in_setC.
  by case: (i \in ([set None])%classic); rewrite /= (adde0, add0e).
by rewrite hsum e1 e2 addeC.
Qed.

(* [misc.esum_option] needs summability, which fails as soon as the         *)
(* integrand can be +oo.  For a non-negative integrand [esumID] suffices.    *)
Lemma esum_option_ge0 {R : realType} {T : choiceType} (S : option T -> \bar R) :
  (forall o, (0 <= S o)%E) ->
  esum [set: option T] S = (esum [set: T] (S \o some) + S None)%E.
Proof.
move=> hS; rewrite (esumID [set None]) //.
rewrite setTI esum_set1 hset esum_image; first by move=> x y _ _ [->].
by rewrite addeC.
Qed.

Lemma esummable_optionT {R : realType} {T : choiceType} (f : option T -> R) :
  esummable [set: T] (EFin \o (f \o some)) ->
  esummable [set: option T] (EFin \o f).
Proof.
rewrite !esummableE.
rewrite (esumID [set None] [set: option T]); first by move=> ? _; exact: abse_ge0.
rewrite setTI esum_set1 hset esum_image; first by move=> x y _ _ [->].
by move=> h; rewrite fin_numD; apply/andP; split.
Qed.

Lemma esummableZ {R : realType} {T : choiceType} (f : T -> R) (c : R) :
  esummable [set: T] (EFin \o f) ->
  esummable [set: T] (EFin \o (fun x => c * f x)).
Proof.
move=> sf; apply: (eq_esummable (f := fun x => (c%:E * (f x)%:E)%E)).
+ by move=> x _ /=; rewrite EFinM.
by apply: esummableZl => //; exact: sf.
Qed.

Lemma esummable_condl {R : realType} {T : choiceType}
    (f : T -> R) (P : pred T) :
  esummable [set: T] (EFin \o f) ->
  esummable [set: T] (EFin \o (fun x => (P x)%:R * f x)).
Proof.
move=> sf.
apply: (eq_esummable (f := ((fun x => ((P x)%:R)%:E) \* (EFin \o f))%E)).
+ by move=> x _ /=; rewrite EFinM.
apply: esummableMl; last exact: sf.
exists 1%:E => [x|]; last by [].
by rewrite gee0_abs ?lee_fin ?ler0n// lern1 leq_b1.
Qed.

(* -------------------------------------------------------------------- *)
Lemma fineMl {R : realType} (c : R) (x : \bar R) :
  fine (c%:E * x) = c * fine x.
Proof.
case: x => [r||] /=; first by [].
+ rewrite mulr0; case: (ltgtP c 0) => [c0|c0|->]; last by rewrite mul0e.
  * by rewrite muleC (lt0_mulye (x := c%:E)) // lte_fin.
  * by rewrite muleC (gt0_mulye (x := c%:E)) // lte_fin.
+ rewrite mulr0; case: (ltgtP c 0) => [c0|c0|->]; last by rewrite mul0e.
  * by rewrite (lt0_muleNy (x := c%:E)) // lte_fin.
  * by rewrite (gt0_muleNy (x := c%:E)) // lte_fin.
Qed.

Lemma cvgZl {R : realType} (u : nat -> R) (l c : R) :
  (u @ \oo --> l)%classic -> ((fun n => c * u n) @ \oo --> c * l)%classic.
Proof. by move=> hu; apply: cvgM => //; exact: cvg_cst. Qed.

Lemma cvgnD {R : realType} (u v : nat -> R) (a b : R) :
     (u @ \oo --> a)%classic -> (v @ \oo --> b)%classic
  -> ((fun n => u n + v n) @ \oo --> a + b)%classic.
Proof. move=> hu hv; exact (cvgD hu hv). Qed.

Lemma cvgnB {R : realType} (u v : nat -> R) (a b : R) :
     (u @ \oo --> a)%classic -> (v @ \oo --> b)%classic
  -> ((fun n => u n - v n) @ \oo --> a - b)%classic.
Proof. move=> hu hv; exact (cvgB hu hv). Qed.

Lemma dlimE_cvg {R : realType} {T : choiceType}
    (f : nat ->  R.-pmf T) x :
  cvgn (fun n => f n x) -> pmf_lim f x = limn (fun n => f n x).
Proof.
move=> cf /=; rewrite pmf_limE.
have hE : ((EFin \o (fun n => f n x)) @ \oo
             --> (limn (fun n => f n x))%:E)%classic.
+ by apply: cvg_EFin; [apply: nearW | exact: cf].
have -> : limn_einf (fun n => (f n x)%:E) = (limn (fun n => f n x))%:E.
+ rewrite is_cvg_limn_einfE; first by apply: cvgP hE.
  by apply: cvg_lim hE.
by [].
Qed.

(* -------------------------------------------------------------------- *)
(* [limn_einf] as a supremum, and the two upper bounds we need on it.     *)
Lemma limn_einf_supE {R : realType} (u : (\bar R)^nat) :
  limn_einf u = ereal_sup (range (einfs u)).
Proof. by rewrite limn_einf_lim; apply/cvg_lim => //; exact: cvg_einfs_sup. Qed.

Lemma limn_einf_le {R : realType} (u : (\bar R)^nat) (r : \bar R) :
  (forall n, (u n <= r)%E) -> (limn_einf u <= r)%E.
Proof.
move=> h; rewrite limn_einf_supE; apply: ge_ereal_sup => _ [n _ <-].
by apply: (le_trans _ (h n)); exact: (ge_einfs u (leqnn n)).
Qed.

(* A minimising sequence with error [harmonic] has [liminf] below its      *)
(* target: used to prove that [psharp] is attained.                        *)
Lemma limn_einf_le_harmonic {R : realType} (u : (\bar R)^nat) (c : R) :
  (forall n, (u n <= (c + harmonic n)%:E)%E) -> (limn_einf u <= c%:E)%E.
Proof.
move=> h; rewrite limn_einf_supE; apply: ge_ereal_sup => _ [n _ <-].
have hR : ((fun m => c + harmonic m) @ \oo --> c)%classic.
+ rewrite -[X in (_ --> X)%classic]addr0.
  by apply: cvgnD; [exact: cvg_cst | exact: cvg_harmonic].
have hg : ((fun m => (c + harmonic m)%:E) @ \oo --> c%:E)%classic.
+ by apply: cvg_EFin; [apply: nearW | exact: hR].
apply: (lee_cvg_to (f := fun=> einfs u n) (cvg_cst _) hg).
near=> m; apply: (le_trans _ (h m)).
by apply: ge_einfs; near: m; exact: nbhs_infty_ge.
Unshelve. all: end_near. Qed.

(* Dual of [limn_einf_supE].  [sequences.v] proves [limn_esup u =           *)
(* limn (esups u)] but not the [ereal_inf] form.                            *)
Lemma limn_esup_infE {R : realType} (u : (\bar R)^nat) :
  limn_esup u = ereal_inf (range (esups u)).
Proof. by rewrite limn_esup_lim; apply/cvg_lim => //; exact: cvg_esups_inf. Qed.

(* [liminf = limsup = l] forces convergence.  mathcomp-analysis has the     *)
(* converse ([cvg_limn_einf_sup]) but not this direction; [einfs] and       *)
(* [esups] squeeze [u] and both converge to [l].                            *)
Lemma cvg_limn_einf_esup {R : realType} (v : (\bar R)^nat) (l : \bar R) :
  (limn_esup v <= l)%E -> (l <= limn_einf v)%E -> (v @ \oo --> l)%classic.
Proof.
move=> hsup hinf.
have hei : limn_einf v = l.
+ by apply/eqP; rewrite eq_le hinf andbT (le_trans (limn_einf_sup v)).
have hes : limn_esup v = l.
+ by apply/eqP; rewrite eq_le hsup /= -hei limn_einf_sup.
have cvi : (einfs v @ \oo --> l)%classic.
+ by rewrite -hei limn_einf_supE; exact: cvg_einfs_sup.
have cvs : (esups v @ \oo --> l)%classic.
+ by rewrite -hes limn_esup_infE; exact: cvg_esups_inf.
apply: (@squeeze_cvge _ _ _ _ (einfs v) v (esups v)).
+ apply: nearW => n; apply/andP; split.
  - exact: (ge_einfs v (leqnn n)).
  by apply/ereal_sup_ubound; exists n => /=.
+ exact: cvi.
exact: cvs.
Qed.

(* Congruence for [limn_einf] under a pointwise equality -- avoids needing   *)
(* functional extensionality to change the sequence under a [limn_einf].     *)
Lemma eq_limn_einf {R : realType} (u v : (\bar R)^nat) :
  u =1 v -> limn_einf u = limn_einf v.
Proof.
move=> e; have es n : einfs u n = einfs v n.
+ congr ereal_inf; apply/seteqP; split => [_ [k hk <-]|_ [k hk <-]];
    by exists k => //; rewrite e.
rewrite !limn_einf_supE; congr ereal_sup.
by apply/seteqP; split => [_ [n _ <-]|_ [n _ <-]]; exists n => //; rewrite es.
Qed.

(* A convergent real sequence has [limn_einf] equal to its limit.           *)
Lemma limn_einf_EFin {R : realType} (w : nat -> R) (l : R) :
  ((w @ \oo --> l)%classic) -> limn_einf (fun n => (w n)%:E) = l%:E.
Proof.
move=> cw.
have cE : ((fun n => (w n)%:E) @ \oo --> l%:E)%classic.
+ by apply: cvg_EFin; [apply: nearW | exact: cw].
have ci : cvgn (fun n => (w n)%:E) by apply/cvg_ex; exists (l%:E).
by rewrite (is_cvg_limn_einfE ci); apply: cvg_lim cE.
Qed.

From mathcomp.analysis  Require Import probability_measure random_variable.

Section Espe.
Context {R : realType} {T : choiceType}.

Local Notation Distr T := R.-pmf T%type.

Local Open Scope subpmf_scope.
Local Open Scope ereal_scope.

Local Reserved Notation "\E_ mu [ f ]" (at level 2, format "\E_ mu  [ f ]").

Local Notation "\E_( mu ) [ f ]" := ('E_(measure_of_pmf mu)[f]).

Lemma eexp_eq_in (mu : Distr T) (F1 F2 : T -> \bar R) :
  {in supp mu, F1 =1 F2} -> \E_(mu) [F1] = \E_(mu) [F2].
Proof.
move=> h; rewrite !expectation_pmfE; apply: eq_esum => x _.
case/boolP: (x \in supp mu) => [/h -> //|/memNsuppP ->].
by rewrite !mule0.
Qed.

Lemma espe_indic (mu : Distr T) (E : pred T) :
  \E_(mu) [fun x => ((E x)%:R)%:E] = (\P_[mu] E)%:E.
Proof.
  by rewrite expectation_pmfE /= prE; apply: eq_esum => x _; rewrite EFinM.
Qed.

End Espe.

(* -------------------------------------------------------------------- *)
(* Fatou's lemma for [esum] / [espe].                                     *)
(*                                                                       *)
(* mathcomp-analysis proves Fatou only for the Lebesgue integral          *)
(* ([fatou] in analysis/lebesgue_integral_theory/), which is about        *)
(* [\int[mu]_] over a [measurableType] and has no [esum] counterpart.     *)
(* But no new analysis is needed: [limn_einf u] *is* the supremum of the  *)
(* nondecreasing sequence [einfs u] ([limn_einf_supE] above), which is    *)
(* exactly the shape that monotone convergence for [esum]                 *)
(* ([exchange_esum_ereal_sup], analysis/esum.v) consumes.                 *)
(*                                                                       *)
(* Beware the one trap: for [0 <= c] the identity                         *)
(* [c * ereal_inf S = ereal_inf (c *: S)] is FALSE ([c = +oo],            *)
(* [S = {1/k}] gives [0] on the left and [+oo] on the right), so the      *)
(* scalar cannot be pushed inside [einfs].  Only [<=] holds -- and only   *)
(* [<=] is ever needed below.                                            *)
Section EsumFatou.
Context {R : realType} {T : choiceType}.

Local Open Scope subpmf_scope.
Local Open Scope ereal_scope.

Local Reserved Notation "\E_ mu [ f ]" (at level 2, format "\E_ mu  [ f ]").

Local Notation "\E_( mu ) [ f ]" := ('E_(measure_of_pmf mu)[f]).

Lemma ge0_einfs (u : (\bar R)^nat) n :
  (forall k, (0 <= u k)%E) -> (0 <= einfs u n)%E.
Proof. by move=> h; apply: le_ereal_inf_tmp => /= _ [k /= _] <-. Qed.

(* Fatou for [esum], in its general form: an arbitrary non-negative       *)
(* family indexed by [T * nat], summed over an arbitrary [S : set T].     *)
Lemma esum_fatou (S : set T) (w : T -> nat -> \bar R) :
  (forall x n, (0 <= w x n)%E) ->
  (esum S (fun x => limn_einf (w x))
     <= limn_einf (fun n => esum S (w ^~ n)))%E.
Proof.
move=> hw.
pose u := fun (x : T) (n : nat) => einfs (w x) n.
have u_ge0 : forall x n, (0 <= u x n)%E.
+ by move=> x n; apply: ge0_einfs => k; exact: hw.
have u_nd : forall x, nondecreasing_seq (u x).
+ by move=> x; exact: nondecreasing_einfs.
have -> : esum S (fun x => limn_einf (w x))
        = esum S (fun x => ereal_sup (range (u x))).
+ by apply: eq_esum => x _; exact: limn_einf_supE.
rewrite (@exchange_esum_ereal_sup R T u u_ge0 u_nd S).
rewrite limn_einf_supE; apply: ge_ereal_sup => _ [n _ <-].
apply: (@le_trans _ _ (einfs (fun k => esum S (w ^~ k)) n)); last first.
+ by apply: ereal_sup_ubound; exists n.
apply: le_ereal_inf_tmp => /= _ [k /= nk] <-.
by apply: le_esum => x _; exact: ge_einfs.
Qed.

Lemma espe_fatou (f : nat -> R.-pmf T) (E : T -> \bar R) :
  (forall x, (0 <= E x)%E) ->
  (\E_(pmf_lim f) [E] <= limn_einf (fun n => \E_(f n) [E]))%E.
Proof.
move=> hE.
have fam_ge0 : forall (t : T) n, (0 <= einfs (fun k => (f k t)%:E) n)%E.
+ by move=> t n; apply: ge0_einfs => k; rewrite lee_fin subpmf_ge0.
(* [E x] may be [+oo], so the scalar only goes in one way -- see above.   *)
have key : forall x : T,
  (E x * (pmf_lim f x)%:E <= limn_einf (fun n => E x * (f n x)%:E))%E.
+ move=> x.
  have -> : (E x * (pmf_lim f x)%:E
           = ereal_sup (range (fun n => E x * einfs (fun k => (f k x)%:E) n)))%E.
  - rewrite EFin_pmf_lim limn_einf_supE.
    by rewrite (@ge0_ereal_supZl_range R T
                  (fun t n => einfs (fun k => (f k t)%:E) n)
                  fam_ge0 (E x) x (hE x)).
  rewrite limn_einf_supE; apply: ge_ereal_sup => _ [n _ <-].
  apply: (@le_trans _ _ (einfs (fun k => (E x * (f k x)%:E)%E) n)); last first.
  - by apply: ereal_sup_ubound; exists n.
  apply: le_ereal_inf_tmp => /= _ [k /= nk] <-.
  by apply: lee_wpmul2l; [exact: hE | exact: ge_einfs].
rewrite expectation_pmfE.
apply: (@le_trans _ _
  (esum [set: T] (fun x => limn_einf (fun n => (E x * (f n x)%:E)%E)))).
    + by apply: le_esum => x _; exact: key.
under eq_limn_einf => ? do  rewrite expectation_pmfE.
by apply: esum_fatou => x n; rewrite mule_ge0 // lee_fin subpmf_ge0.
Qed.

End EsumFatou.

(* -------------------------------------------------------------------- *)
(* The pointwise limit of a convergent sequence of distributions is       *)
(* [dlim] -- the non-monotone companion of [dlim_limE].                   *)
Lemma cvg_dlim_pt {R : realType} {T : choiceType}
    (f : nat -> R.-pmf T) x :
  cvgn (fun n => f n x) -> ((fun n => f n x) @ \oo --> pmf_lim f x)%classic.
Proof. by move=> cv; rewrite (dlimE_cvg cv). Qed.

(* -------------------------------------------------------------------- *)
(* A finite sum of convergent sequences converges to the sum of the       *)
(* limits.  [cvg_sum] (analysis/normedtype_theory/tvs.v) does not apply:  *)
(* it needs a [TopologicalNmodule.type], which a bare [realType] is not.  *)
Lemma cvg_bigseq {R : realType} {I : Type} (r : seq I)
    (u : I -> nat -> R) (l : I -> R) :
  (forall i, (u i @ \oo --> l i)%classic) ->
  ((fun n => \sum_(i <- r) u i n) @ \oo --> \sum_(i <- r) l i)%classic.
Proof.
move=> hu; elim: r => [|i r ih].
+ rewrite big_nil; under eq_fun do rewrite big_nil; exact: cvg_cst.
rewrite big_cons; under eq_fun do rewrite big_cons.
exact: cvgnD (hu i) ih.
Qed.

(* -------------------------------------------------------------------- *)
Lemma mem_allpairs_pair {S T : eqType} (s : seq S) (t : seq T) (p : S * T) :
  (p \in [seq (x, y) | x <- s, y <- t]) = (p.1 \in s) && (p.2 \in t).
Proof.
apply/idP/idP.
+ by case/allpairsP => q [hq1 hq2 ->] /=; rewrite hq1 hq2.
by case: p => a b /andP[h1 h2]; exact: allpairs_f.
Qed.

Lemma uniq_allpairs_pair {S T : eqType} (s : seq S) (t : seq T) :
  uniq s -> uniq t -> uniq [seq (x, y) | x <- s, y <- t].
Proof.
move=> us ut.
apply: (@allpairs_uniq S T (S * T)%type (fun x y => (x, y)) s t) => //.
by move=> [a1 b1] [a2 b2] _ _ /= [-> ->].
Qed.

(* -------------------------------------------------------------------- *)
Lemma bounded_funP {R : realType} (u : nat -> R) (M : R) :
  (forall n, `|u n| <= M) -> bounded_fun u.
Proof.
move=> h.
have PF : ProperFilter (globally [set: nat]).
+ by apply: (globally_properfilter (a := 0%N)).
have [_ hh] := ex_bound u (F := globally [set: nat]).
by apply: hh; exists M => n _; exact: h.
Qed.

(* -------------------------------------------------------------------- *)
Lemma cvg_homo_oo (s : nat -> nat) :
  {homo s : x y / (x < y)%N} -> (s @ \oo --> \oo)%classic.
Proof.
move=> homo_s; apply/cvgnyPge => N; near=> n.
by apply: (leq_trans _ (homo_geidfun homo_s n)); near: n; apply: nbhs_infty_ge.
Unshelve. all: end_near. Qed.

Lemma cvgn_subseq {R : realType} (u : nat -> R) (s : nat -> nat) :
  {homo s : x y / (x < y)%N} -> cvgn u -> cvgn (u \o s).
Proof.
move=> homo_s cu; apply: cvgP.
by apply: (cvg_comp s u (cvg_homo_oo homo_s) cu).
Qed.

(* Avoids functional extensionality: [near_eq_is_cvg] rests on              *)
(* [near_eq_cvg_eq] (classical/filter.v), which compares the two image      *)
(* filters set-wise ([filterS2] + [seteqP]) instead of equating [u] and [v]. *)
Lemma cvgn_eq {R : realType} (u v : nat -> R) : u =1 v -> cvgn v -> cvgn u.
Proof.
move=> e cv; apply: (near_eq_is_cvg (f := v) (g := u)) => //.
by apply: nearW => n; rewrite e.
Qed.

Lemma is_cvg_shiftn {R : realType} (N : nat) (u : nat -> R) :
  cvgn (fun n => u (n + N)%N) = cvgn u.
Proof.
rewrite propeqE; split=> /cvg_ex[l hl]; apply/cvg_ex; exists l;
  by move: hl; rewrite (cvg_shiftn N u (nbhs l)).
Qed.

(* -------------------------------------------------------------------- *)
(* Bolzano-Weierstrass in sigma-type form.  mathcomp-analysis proves the  *)
(* theorem; all that is added here is the packaging, which [diag_cvg]     *)
(* needs because it *computes* with the extracted subsequence.            *)
Lemma bw_subseq {R : realType} (u : nat -> R) : bounded_fun u ->
  {a : nat -> nat | {homo a : x y / (x < y)%N} & cvgn (u \o a)}.
Proof.
move=> /bolzano_weierstrass/cid2[f incr_f cvg_f].
rewrite leEnat in incr_f.
exists f; last exact: cvg_f.
by move=> x y; rewrite !ltnNge incr_f.
Qed.

(* -------------------------------------------------------------------- *)
(* Countability of the support of a summable family.                      *)
(*                                                                       *)
(* mathcomp-analysis has nothing of the sort: [esum.v] never mentions     *)
(* [countable].  The proof below is the one of [pmf_gt0_countable]        *)
(* (analysis/probability_theory/random_variable.v), with [esum_ge] in     *)
(* place of the measure-theoretic bound.  [infinite_set_fset] is already  *)
(* stated at [choiceType], so no [Ppointed]/[Pchoice] elimination is      *)
(* needed.                                                               *)

(* A summable family exceeds a fixed threshold only finitely often: else  *)
(* arbitrarily large finite subsets of the level set would each           *)
(* contribute at least [#| |%:R * eps] to the total.                      *)
Lemma esummable_finite_level {R : realType} {T : choiceType}
    (f : T -> R) (eps : R) :
  0 < eps -> esummable [set: T] (EFin \o f) ->
  finite_set [set x | eps < `|f x|].
Proof.
move=> e0 sf.
have E : (\esum_(x in [set: T]) `|(EFin \o f) x|
        = \esum_(x in [set: T]) `|f x|%:E)%E.
+ by apply: eq_esum => x _; rewrite /=.
have fin : (\esum_(x in [set: T]) `|f x|%:E)%E \is a fin_num.
+ by rewrite -E -esummableE.
set M := fine (\esum_(x in [set: T]) `|f x|%:E)%E.
have M0 : 0 <= M.
+ by rewrite /M fine_ge0 //; apply: esum_ge0 => x _; rewrite lee_fin.
have [n hn] : exists n : nat, M < n%:R * eps.
+ exists (Num.bound (M / eps)).
  rewrite -ltr_pdivrMr //; apply: archi_boundP.
  by rewrite divr_ge0 // ltW.
apply: contrapT => /(infinite_set_fset n)[B BS Bn].
have key : ((n%:R * eps)%:E <= \esum_(x in [set: T]) `|f x|%:E)%E.
+ apply: esum_ge; first by move=> x _; rewrite lee_fin.
  exists [set` B]%classic; first by split; [exact: finite_fset | exact: subsetT].
  rewrite fsbig_finite; first exact: finite_fset.
  rewrite set_fsetK sumEFin lee_fin.
  have h1 : n%:R * eps <= #|` B|%:R * eps by rewrite ler_wpM2r ?ler_nat // ltW.
  have h2 : #|` B|%:R * eps = \sum_(i <- B) eps.
  + by rewrite big_const_seq count_predT iter_addr addr0 mulr_natl.
  apply: (le_trans h1); rewrite h2 big_seq [X in _ <= X]big_seq.
  by apply: ler_sum => i iB; apply/ltW/BS.
by move: key; rewrite -(fineK fin) -/M lee_fin leNgt hn.
Qed.

(* The support is the countable union of those level sets.                *)
Lemma esummable_countable_supp {R : realType} {T : choiceType} (f : T -> R) :
  esummable [set: T] (EFin \o f) -> countable [set x | f x != 0].
Proof.
move=> sf.
rewrite [X in countable X](_ : _ =
    (\bigcup_(n : nat) [set x | n.+1%:R^-1 < `|f x|])%classic); last first.
+ apply: bigcup_countable => // n _; apply: finite_set_countable.
  by apply: esummable_finite_level sf; rewrite invr_gt0.
apply/seteqP; split=> [x /=|x /= [k _ /=]].
+ by rewrite -normr_gt0 => /ltr_add_invr[k]; rewrite add0r => ?; exists k.
by rewrite -normr_gt0; apply: lt_trans; rewrite invr_gt0.
Qed.

(* A countable set comes with a [nat]-indexed decoding, as *data*: both    *)
(* [dcompact] and [dsupp_exhaust] compute with it, so the enumeration      *)
(* cannot stay behind an existential.  [unsquash] is what crosses the      *)
(* Prop/Type barrier here.                                                *)
Lemma countable_enum {T : choiceType} (S : set T) :
  countable S ->
  { g : nat -> option T | forall x, S x -> exists k, g k = Some x }.
Proof.
move=> /ocard_geP/unsquash g; exists (functions.Surject.sort g) => x Sx.
have [k _ gk] :
  exists2 k, (@setT nat) k & functions.Surject.sort g k = Some x.
+ by apply: functions.surj; exists x.
by exists k.
Qed.

(* -------------------------------------------------------------------- *)
(* Cantor's diagonal extraction: a uniformly bounded family indexed by a  *)
(* *countable* set admits a single subsequence along which every          *)
(* coordinate converges.                                                 *)
(*                                                                       *)
(* [al a th] extracts, out of the subsequence [th], one more subsequence  *)
(* making coordinate [a] converge; [w th k] is that extraction for the    *)
(* [k]-th element of [A] (identity if [k] does not decode); [Om k] is the *)
(* composite of the first [k] of them, and the answer is its diagonal.    *)
(* The work is showing the diagonal is strictly increasing and is, from   *)
(* rank [pickle a + 1] on, a subsequence of the one chosen for [a].       *)
Lemma diag_cvg {R : realType} {A : countType} (u : nat -> A -> R) (M : R) :
  (forall n a, `|u n a| <= M) ->
  {Om : nat -> nat | {homo Om : x y / (x < y)%N} &
     forall a : A, cvgn (fun n => u (Om n) a)}.
Proof.
move=> bu.
have al a th: {al : nat -> nat |
  {homo al : x y / (x < y)%N} & cvgn (u^~ a \o th \o al)}.
+ case: (@bw_subseq R (u^~ a \o th)) => [|al mono_al cvg_al]; last by exists al.
  by apply: (bounded_funP (M := M)) => n /=; exact: bu.
have homo_al a th : {homo tag (al a th) : x y / (x < y)%N} by case: (al a th).
pose w th n := odflt idfun (omap (fun a => tag (al a th)) (choice.unpickle n)).
have homo_w k th: {homo th : m n / (m < n)%N} -> {homo w th k : m n / (m < n)%N}.
+ move=> homo_th m n lt_mn; rewrite /w; case: choice.unpickle => //=.
  * by move=> a; apply/homo_al.
pose Om := fix Om k :=
  if k is k'.+1 then
    let s := w (Om k').2 k' in (s, (Om k').2 \o s)
  else (idfun, idfun).
have Om1SE i: (Om i.+1).1 =1 w (Om i).2 i by [].
have Om2E i: (Om i).2 =1 \big[comp/idfun]_(0 <= j < i) (Om j.+1).1.
+ elim: i => /= [|i ih] n; first by rewrite big_geq.
  by rewrite big_nat_recr //= -ih.
have OmD2E n m: (Om (n + m)%N).2 =1
  (Om n).2 \o \big[comp/idfun]_(0 <= j < m) (Om (n.+1+j)%N).1 => [k /=|].
+ rewrite !Om2E (big_cat_nat _ (n := n)) ?leq_addr //=.
  congr (_ _); rewrite -{1}[n]add0n big_addn addKn.
  by apply/eq_bigcomp => {}k _; rewrite addnC.
have homoOm2 n: {homo (Om n).2 : x y / (x < y)%N}.
+ by elim: n => //= n ih; apply/homo_comp => //=; apply/homo_w.
have homoOm1 n: {homo (Om n).1 : x y / (x < y)%N}.
+ by case: n => //= n; apply/homo_w/homoOm2.
exists (fun n => (Om n).2 n) => [|a].
+ move=> m n lt_mn; rewrite -{1}[n](subnK (ltnW lt_mn)) addnC.
  rewrite OmD2E (@leq_trans ((Om m).2 n)) //; first by apply/homoOm2.
  rewrite (homo_leq_mono (homoOm2 _)) homo_geidfun //.
  by apply/homo_bigcomp => k _; apply/homoOm1.
have [p pE]: exists p, p = (choice.pickle a).+1 by exists (choice.pickle a).+1.
rewrite -(is_cvg_shiftn p); pose Tp n := (Om (n + p)%N).2 (n + p)%N.
have h: exists2 s, {homo s : x y / (x < y)%N} & Tp =1 (Om p).2 \o s.
+ exists (fun n => (\big[comp/idfun]_(0 <= j < n) (Om (p.+1+j)%N).1) (n+p)%N).
  * move=> x y ltxy; rewrite -(homo_ltn_mono (homoOm2 p)).
    have /=<- := OmD2E p x (x+p)%N; have /=<- := OmD2E p y (y+p)%N.
    rewrite (leq_trans (homoOm2 _ (x+p)%N (y+p)%N _)) ?ltn_add2r //.
    rewrite -{2}[y](@subnK x) ?[(x <= y)%N]ltnW // addnA addnAC.
    rewrite [in X in (_ <= X)%N]OmD2E (homo_leq_mono (homoOm2 _)).
    by apply/homo_geidfun/homo_bigcomp => k _; apply/homoOm1.
  * by move=> n /=; rewrite /Tp addnC OmD2E.
case: h => s homos TE; pose X := ((u^~ a) \o (Om p).2) \o s.
apply/(@cvgn_eq _ _ X); first by move=> k /=; rewrite -/(Tp _) TE.
apply/cvgn_subseq => //; rewrite {p Tp TE X}pE /=; set xi := Om _.
by rewrite /w choice.pickleK /=; case: (al a xi.2).
Qed.

(* -------------------------------------------------------------------- *)
Lemma max_sup {R : realType} x (E : set R) :
  (E `&` ubound E)%classic x -> sup E = x.
Proof.
case=> /= xE xubE; have nzE: nonempty E by exists x.
apply/eqP; rewrite eq_le ge_sup //=.
have : has_sup E by split; exists x.
by move/sup_upper_bound/ubP; apply.
Qed.

(* -------------------------------------------------------------------- *)
Definition mksubpmf {R : realType} {T : choiceType} (f : T -> R) (h : subpmf_sum f)
  : R.-pmf T := HB.pack f (@uniq_isSubPmf.Build R T f h.1 h.2).

Lemma mksubpmfE {R : realType} {T : choiceType} (f : T -> R) (h : subpmf_sum f) :
  mksubpmf h =1 f.
Proof. by []. Qed.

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

(* -------------------------------------------------------------------- *)
Lemma homoS_lt (f : nat -> nat) :
  (forall x, (f x < f x.+1)%N) -> {homo f : x y / (x < y)%N}.
Proof.
  move=> homo x y lt_xy; rewrite -(subnK lt_xy).
  elim: (y - _)%N => [|n ih]; first by apply/homo.
  by rewrite addSn (leq_trans ih) // 1?ltnW.
Qed.

Lemma homoS_ler {T : numDomainType} (f : nat -> T) :
  (forall x, f x <= f x.+1) -> {homo f : x y / (x <= y)%N >-> x <= y}.
Proof.
  move=> homo x y lt_xy; rewrite -(subnK lt_xy).
  by elim: (y - _)%N => // n ih; rewrite addSn (le_trans ih (homo _)).
Qed.

Lemma natpred_finiteN (E : pred nat) :
  (forall s : seq nat, ~ {subset E <= s})
  -> { σ : nat -> nat |
      {homo σ : x y / (x < y)%N} & forall n, E (σ n)}.
Proof.
  move=> finNE; have h s : exists n, (n > \max_(x <- s) x)%N && E n.
  + set N := \max_(x <- s) x; pose r := iota 0 N.+1 ++ s.
    apply: contra_notP (finNE r) => /asboolPn /forallp_asboolPn h x.
    move=> xE; rewrite mem_cat; have /negP := h x.
    rewrite negb_and -leqNgt mem_iota /= add0n ltnS.
    by rewrite /in_mem /= in xE; rewrite xE orbF => ->.
    pose ω s : nat := xchoose (h s).
    pose σ := fix σ n := if n is n.+1 then ω (σ n) :: σ n else [::].
    exists (fun n => head 0%N (σ n.+1)); last first.
  + by move=> n /=; have := xchooseP (h (σ n)) => /andP[].
    apply/homoS_lt => /= nl; set r := _ :: _.
    have := xchooseP (h r) => /andP[].
    by rewrite {1}big_cons gtn_max => /andP[].
Qed.

(* -------------------------------------------------------------------- *)
Lemma espcE {R: realType} {T: choiceType} mu (f : T -> R)  A :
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

Lemma mass_drestr {R: realType} {T: choiceType} (mu : R.-pmf T) A  :
  \P_[pmf_restr A mu] predT = \P_[mu] A.
Proof.
by rewrite pmf_prob_pmf_restr; apply: eq_pmf_prob => x; rewrite !inE andbT.
Qed.
