(* -------------------------------------------------------------------- *)
From HB                 Require Import structures.
From mathcomp           Require Import boot order.
From mathcomp.algebra   Require Import algebra.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.classical Require Import cardinality fsbigop.
From mathcomp.finmap    Require Import finmap.
From mathcomp.reals     Require Import reals.
From mathcomp.classical Require Import filter.
From mathcomp.analysis  Require Import ereal.
From mathcomp.analysis  Require Import sequences normedtype topology.
From mathcomp.classical Require Import unstable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Import GRing.Theory Num.Theory Order.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.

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
Lemma hset {T: choiceType} :
  ([set: option T] `&` ~` [set None] = Some @` [set: T])%classic.
Proof.
  apply/seteqP; split=> o.
  - by case: o => [x|] /= [_ H]; [exists x | case: (H erefl)].
  - by move=> [x _ <-].
Qed.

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
Lemma sum_eq_set {R : realType} {T: finType} : forall F : T -> \bar R,
  (\sum_(i \in [set: T]) F i = \sum_(i : T) F i)%E.
Proof.
  move=> F; rewrite fsbig_finite//=.
  apply: perm_big; apply: uniq_perm.
    - exact: fset_uniq.
    - exact: index_enum_uniq.
    - by move=> i; rewrite mem_index_enum in_fset_set //= in_setT.
Qed.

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

(* -------------------------------------------------------------------- *)
Lemma limn_einf_supE {R : realType} (u : (\bar R)^nat) :
  limn_einf u = ereal_sup (range (einfs u)).
Proof. by rewrite limn_einf_lim; apply/cvg_lim => //; exact: cvg_einfs_sup. Qed.

Lemma limn_einf_le {R : realType} (u : (\bar R)^nat) (r : \bar R) :
  (forall n, (u n <= r)%E) -> (limn_einf u <= r)%E.
Proof.
move=> h; rewrite limn_einf_supE; apply: ge_ereal_sup => _ [n _ <-].
by apply: (le_trans _ (h n)); exact: (ge_einfs u (leqnn n)).
Qed.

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

Lemma limn_esup_infE {R : realType} (u : (\bar R)^nat) :
  limn_esup u = ereal_inf (range (esups u)).
Proof. by rewrite limn_esup_lim; apply/cvg_lim => //; exact: cvg_esups_inf. Qed.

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

Lemma eq_limn_einf {R : realType} (u v : (\bar R)^nat) :
  u =1 v -> limn_einf u = limn_einf v.
Proof.
move=> e; have es n : einfs u n = einfs v n.
+ congr ereal_inf; apply/seteqP; split => [_ [k hk <-]|_ [k hk <-]];
    by exists k => //; rewrite e.
rewrite !limn_einf_supE; congr ereal_sup.
by apply/seteqP; split => [_ [n _ <-]|_ [n _ <-]]; exists n => //; rewrite es.
Qed.

Lemma limn_einf_EFin {R : realType} (w : nat -> R) (l : R) :
  ((w @ \oo --> l)%classic) -> limn_einf (fun n => (w n)%:E) = l%:E.
Proof.
move=> cw.
have cE : ((fun n => (w n)%:E) @ \oo --> l%:E)%classic.
+ by apply: cvg_EFin; [apply: nearW | exact: cw].
have ci : cvgn (fun n => (w n)%:E) by apply/cvg_ex; exists (l%:E).
by rewrite (is_cvg_limn_einfE ci); apply: cvg_lim cE.
Qed.

Lemma ge0_einfs {R : realType} (u : (\bar R)^nat) n :
  (forall k, (0 <= u k)%E) -> (0 <= einfs u n)%E.
Proof. by move=> h; apply: le_ereal_inf_tmp => /= _ [k /= _] <-. Qed.

(* -------------------------------------------------------------------- *)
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
(* Bolzano-Weierstrass in sigma-type form.                              *)
Lemma bw_subseq {R : realType} (u : nat -> R) : bounded_fun u ->
  {a : nat -> nat | {homo a : x y / (x < y)%N} & cvgn (u \o a)}.
Proof.
move=> /bolzano_weierstrass/cid2[f incr_f cvg_f].
rewrite leEnat in incr_f.
exists f; last exact: cvg_f.
by move=> x y; rewrite !ltnNge incr_f.
Qed.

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
