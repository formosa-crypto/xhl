(* -------------------------------------------------------------------- *)
From HB                 Require Import structures.
From mathcomp           Require Import boot order.
From mathcomp.algebra   Require Import algebra.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.classical Require Import cardinality fsbigop.
From mathcomp.finmap    Require Import finmap.
From mathcomp.reals     Require Import reals.
From mathcomp.classical Require Import filter unstable.
From mathcomp.analysis  Require Import esum ereal.
From mathcomp.analysis  Require Import sequences normedtype topology.
                        Require Import misc.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Import GRing.Theory Num.Theory Order.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.

Section Ext_esum.
Context {R : realType} {T : choiceType}.

Implicit Types (f g : T -> R).

Lemma esum_seq_le f z : (forall x, 0 <= f x) ->
  (forall J : seq T, uniq J -> \sum_(j <- J) f j <= z) ->
  (\esum_(x in [set: T]) (f x)%:E <= z%:E)%E.
Proof.
move=> f0 h; rewrite ge0_esum; first by move=> x _; rewrite lee_fin.
apply: ge_ereal_sup => _ [B [finB _] <-].
rewrite fsbig_finite; first exact: finB.
by rewrite sumEFin lee_fin; apply/h/fset_uniq.
Qed.

Lemma esummable_ge0_le f z : (forall x, 0 <= f x) ->
  (\esum_(x in [set: T]) (f x)%:E <= z%:E)%E ->
  esummable [set: T] (EFin \o f).
Proof.
move=> f0 h; rewrite esummableE.
rewrite (eq_esum _ _ (fun x => (f x)%:E)).
+ by move=> x _ /=; rewrite (ger0_norm (f0 x)).
rewrite ge0_fin_numE; first by apply: esum_ge0 => x _; rewrite lee_fin.
by apply: (le_lt_trans h); rewrite ltry.
Qed.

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

Lemma esum_dom_le
    (un : nat -> T -> R) (u g : T -> R) :
     (forall x, ((un^~ x) @ \oo --> u x)%classic)
  -> (forall n x, - g x <= un n x)
  -> esummable [set: T] (EFin \o g)
  -> esummable [set: T] (EFin \o u)
  -> (forall n, esummable [set: T] (EFin \o un n))
  -> (\esum_(x in [set: T]) (u x)%:E
        <= limn_einf (fun n => \esum_(x in [set: T]) (un n x)%:E))%E.
Proof.
move=> cvu bdn sg su sn.
pose Sg := (\esum_(x in [set: T]) (g x)%:E)%E.
pose Sn n := (\esum_(x in [set: T]) (un n x)%:E)%E.
have fSg : Sg \is a fin_num by exact: (esummable_esum_fin_num sg).
(* [g + h] splits off [Sg], for any summable [h] *)
have eD (h : T -> R) : esummable [set: T] (EFin \o h) ->
    (\esum_(x in [set: T]) ((g x + h x))%:E
   = Sg + \esum_(x in [set: T]) (h x)%:E)%E.
+ move=> sh; rewrite -(esummable_esumD sg sh).
  by apply: eq_esum => x _; rewrite /= EFinD.
have h0 : forall x n, (0 <= ((g x + un n x))%:E)%E.
+ move=> x n; rewrite lee_fin.
  have -> : g x + un n x = un n x - (- g x) by rewrite opprK addrC.
  by rewrite subr_ge0; exact: bdn.
have hlim x : limn_einf (fun n => ((g x + un n x))%:E) = ((g x + u x))%:E.
+ by apply: limn_einf_EFin; apply: cvgnD; [exact: cvg_cst | exact: cvu x].
have e1 : esum [set: T] (fun x => limn_einf (fun n => ((g x + un n x))%:E))
        = (Sg + \esum_(x in [set: T]) (u x)%:E)%E.
+ rewrite -(eD u su); apply: eq_esum => x _; exact: hlim x.
have e2 : (fun n => esum [set: T] (fun x => ((g x + un n x))%:E))
        =1 (fun n => (Sg + Sn n)%E).
+ by move=> n; exact: eD (un n) (sn n).
have := esum_fatou [set: T] h0.
by rewrite e1 (eq_limn_einf e2) (limn_einf_addl _ fSg) leeD2lE.
Qed.

End Ext_esum.

(* -------------------------------------------------------------------- *)
Section Ext_esummable.
Context {R : realType} {T : choiceType}.

Implicit Types (f g : T -> R).

Lemma esummable_option (S : option T ->  \bar R) :
  esummable [set: option T] S -> esummable [set: T] (S \o some ).
Proof.
rewrite !esummableE.
rewrite (esumID [set None] [set: option T]); first by move=> ? _; exact: abse_ge0.
rewrite setTI esum_set1 hset esum_image; first by move=> x y _ _ [->].
by rewrite fin_numD => /andP[].
Qed.

Lemma esum_option (S : option T -> \bar R) :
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

Lemma esum_option_ge0 (S : option T -> \bar R) :
  (forall o, (0 <= S o)%E) ->
  esum [set: option T] S = (esum [set: T] (S \o some) + S None)%E.
Proof.
move=> hS; rewrite (esumID [set None]) //.
rewrite setTI esum_set1 hset esum_image; first by move=> x y _ _ [->].
by rewrite addeC.
Qed.

Lemma esummable_optionT (f : option T -> R) :
  esummable [set: T] (EFin \o (f \o some)) ->
  esummable [set: option T] (EFin \o f).
Proof.
rewrite !esummableE.
rewrite (esumID [set None] [set: option T]); first by move=> ? _; exact: abse_ge0.
rewrite setTI esum_set1 hset esum_image; first by move=> x y _ _ [->].
by move=> h; rewrite fin_numD; apply/andP; split.
Qed.

Lemma esummableZ (f : T -> R) (c : R) :
  esummable [set: T] (EFin \o f) ->
  esummable [set: T] (EFin \o (fun x => c * f x)).
Proof.
move=> sf; apply: (eq_esummable (f := fun x => (c%:E * (f x)%:E)%E)).
+ by move=> x _ /=; rewrite EFinM.
by apply: esummableZl => //; exact: sf.
Qed.

Lemma esummable_condl (f : T -> R) (P : pred T) :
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

Lemma esummable_finite_level f (eps : R) :
  0 < eps ->
  esummable [set: T] (EFin \o f) ->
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

Lemma esummable_countable_supp  f :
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

End Ext_esummable.

(* -------------------------------------------------------------------- *)
Section FineEsum.
Context {R : realType} {T : choiceType}.
Implicit Types (f g : T -> R).

Local Abbreviation rsum f := (fine (\esum_(x in [set: _]) (f x)%:E)).

Lemma fine_esumE f : esummable [set: T] (EFin \o f) ->
  (rsum f)%:E = \esum_(x in [set: T]) (f x)%:E.
Proof. by move=> sf; rewrite fineK // (esummable_esum_fin_num sf). Qed.

Lemma fine_esum_ge0 f : (forall x, 0 <= f x) -> 0 <= rsum f.
Proof. by move=> f0; rewrite fine_ge0 // esum_ge0 // => x _; rewrite lee_fin. Qed.

Lemma fine_esum_le f z : (forall x, 0 <= f x) ->
  (forall J : seq T, uniq J -> \sum_(j <- J) f j <= z) -> rsum f <= z.
Proof.
move=> f0 h; have key := esum_seq_le f0 h.
by rewrite -lee_fin fine_esumE // (esummable_ge0_le f0 key).
Qed.

Lemma le_fine_esum f g : (forall x, 0 <= f x <= g x) ->
  esummable [set: T] (EFin \o g) -> rsum f <= rsum g.
Proof.
move=> fg sg; have sf : esummable [set: T] (EFin \o f).
  apply: (le_esummable (g := EFin \o g)) => // x _.
  by rewrite /= !lee_fin; have /andP[-> ->] := fg x.
rewrite -lee_fin !fine_esumE //; apply: le_esum => x _.
by rewrite lee_fin; have /andP[_ ->] := fg x.
Qed.

Lemma fine_esumZ f c : (forall x, 0 <= f x) ->
  rsum (fun x => c * f x) = c * rsum f.
Proof.
move=> f0.
rewrite (eq_esum _ _ (fun x => (c%:E * (f x)%:E)%E)); first by move=> x _.
rewrite esumZ; first by move=> x _; rewrite lee_fin.
by rewrite fineMl.
Qed.

Lemma fine_esum_option (f : option T -> R) :
  esummable [set: option T] (EFin \o f) ->
  rsum f = rsum (f \o some) + f None.
Proof.
move=> sf; have sfs := esummable_option sf.
rewrite (esum_option sf) fineD //.
by apply: (esummable_esum_fin_num sfs).
Qed.

Lemma fine_esum_approx f (e : R) : (forall x, 0 <= f x) ->
  esummable [set: T] (EFin \o f) -> 0 < e ->
  exists2 r : seq T, uniq r & rsum f - e < \sum_(x <- r) f x.
Proof.
move=> f0 sf e0.
have E : \esum_(x in [set: T]) (f x)%:E
       = ereal_sup [set \sum_(x \in B) (f x)%:E | B in fsets [set: T]].
+ by rewrite ge0_esum // => x _; rewrite lee_fin.
have finsup : ereal_sup [set \sum_(x \in B) (f x)%:E | B in fsets [set: T]]
                \is a fin_num by rewrite -E; exact: esummable_esum_fin_num.
have [x [B [finB _] <-] hlt] := ub_ereal_sup_adherent e0 finsup.
exists (fset_set B); first exact: fset_uniq.
rewrite -lte_fin EFinB (fine_esumE sf) E.
by rewrite -sumEFin -fsbig_finite.
Qed.

Lemma fine_esum_dct (un : nat -> T -> R) (u g : T -> R) :
  (forall x, ((un^~ x) @ \oo --> u x)%classic) ->
  (forall n x, `|un n x| <= g x) ->
  esummable [set: T] (EFin \o g) ->
  ((fun n => rsum (un n)) @ \oo --> rsum u)%classic.
Proof.
move=> cvu bd sg.
have ge0_g x : 0 <= g x by apply: le_trans (bd 0%N x); exact: normr_ge0.
have bdn n x : - g x <= un n x <= g x by rewrite -ler_norml; exact: bd.
have bdu x : `|u x| <= g x.
+ rewrite ler_norml; apply/andP; split.
  - apply: (cvgr_to_ge (cvu x)); apply: nearW => n.
    by case/andP: (bdn n x).
  apply: (cvgr_to_le (cvu x)); apply: nearW => n.
  by case/andP: (bdn n x).
have sm h : (forall x, `|h x| <= g x) -> esummable [set: T] (EFin \o h).
+ move=> hb; rewrite /esummable; apply: (le_lt_trans _ sg).
  apply: le_esum => x _ /=.
  by rewrite !lee_fin (le_trans (hb x)) // ler_norm.
have su := sm _ bdu.
have sn n := sm _ (bd n).
pose Su := (\esum_(x in [set: T]) (u x)%:E)%E.
pose Sn n := (\esum_(x in [set: T]) (un n x)%:E)%E.
have fSu : Su \is a fin_num by exact: (esummable_esum_fin_num su).
have low : (Su <= limn_einf Sn)%E.
+ by apply: (esum_dom_le cvu _ sg su sn) => n x; case/andP: (bdn n x).
(* the [limsup] half is [esum_dom_le] applied to [- un] *)
have upp : (limn_esup Sn <= Su)%E.
+ have cvuN x : (((fun n => - un n x)) @ \oo --> - u x)%classic.
  - by apply: cvgN; exact: cvu x.
  have suN : esummable [set: T] (EFin \o (fun x => - u x)).
  - by apply: sm => x; rewrite normrN; exact: bdu.
  have snN n : esummable [set: T] (EFin \o (fun x => - un n x)).
  - by apply: sm => x; rewrite normrN; exact: bd.
  have := esum_dom_le (un := fun n x => - un n x) (u := fun x => - u x)
                      (g := g) cvuN _ sg suN snN.
  rewrite (esummable_esumN su) -/Su.
  have eN : (fun n => \esum_(x in [set: T]) (- un n x)%:E)%E =1 (-%E \o Sn).
  - by move=> n; rewrite /Sn /= -(esummable_esumN (sn n));
       apply: eq_esum => x _; rewrite /= EFinN.
  rewrite (eq_limn_einf eN) limn_einfN => h.
  rewrite -leeN2; apply: h => n x.
  by rewrite lerN2; case/andP: (bdn n x).
have cvS : (Sn @ \oo --> Su)%classic by exact: (cvg_limn_einf_esup upp low).
have -> : (fun n => rsum (un n)) = fine \o Sn by [].
by apply: fine_cvg; rewrite -(fineK fSu) in cvS.
Qed.

Lemma fine_esum_pair {U : choiceType} (f : T * U -> R) :
  (forall x, 0 <= f x) ->
  (forall x, esummable [set: U] (EFin \o (fun y => f (x, y)))) ->
  rsum f = rsum (fun x => rsum (fun y => f (x, y))).
Proof.
move=> f0 sfx; congr fine.
have dom : ([set: T] `*`` (fun _ : T => [set: U]))%classic
         = @setT (T * U)%type.
+ by rewrite predeqE => -[x y]; split.
transitivity (\esum_(x in [set: T]) \esum_(y in [set: U]) (f (x, y))%:E).
+ rewrite (esum_esum (f := fun x y => (f (x, y))%:E));
    first by move=> ?? _ _; rewrite lee_fin.
  by rewrite dom; apply: eq_esum => -[x y] _.
apply: eq_esum => x _; rewrite fineK //.
exact: (esummable_esum_fin_num (sfx x)).
Qed.

End FineEsum.
