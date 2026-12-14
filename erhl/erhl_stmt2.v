(* -------------------------------------------------------------------- *)
(* erhl2: judgments whose post-expectation observes the realised output  *)
(* masses of both programs (relational analogue of ehl/ehl_stmt2.v).     *)
(* Everything that does not mention the masses is reused from            *)
(* erhl_stmt.v.                                                          *)
(* -------------------------------------------------------------------- *)
From HB                 Require Import structures.
From mathcomp           Require Import boot order algebra.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.reals     Require Import reals constructive_ereal.
From mathcomp.analysis  Require Import esum ereal subpmf
  probability_measure random_variable.
From mathcomp           Require finmap.
From xhl                Require Import misc subpmf_ext.
From xhl.pwhile         Require Import notations inhabited mem pwhile psemantic range.
From xhl.ehl            Require Import ehl_stmt.
From xhl.erhl           Require Import star erhl_stmt.

Import GRing.Theory Order.Theory Num.Theory.

Local Open Scope syn_scope.
Local Open Scope mem_scope.
Local Open Scope sem_scope.
Local Open Scope subpmf_scope.

Local Open Scope ereal_dual_scope.

#[local] Open Scope order_scope.
#[local] Open Scope ring_scope.

Section erhl2.
Context {R : realType} {A B : codeType} {X Xg Y : eqType} {M : memType A B X Xg}.

Local Notation Distr T := R.-pmf T%type.
Local Notation psi    := (Y -> (@cmd_ R A B X Xg M Y)).
Local Notation cmd    := (@cmd_ R A B X Xg M Y).
Local Notation rmem   := (@rmem A B X Xg M).
Local Notation rcond  := (@rcond R A B X Xg M).

(* ==================================================================== *)
(* Mass-observing post-expectations                                      *)
(* ==================================================================== *)

Definition rcond2m := rmem -> \bar R -> \bar R -> rmem -> \bar R.

Implicit Types (f : rcond) (g : rcond2m) (c d : cmd) (ps : psi).

Definition rmass ps c d (g : rcond2m) (m : rmem) : rcond :=
  fun m' => g m (ssem_ ps c m.1 m'.1)%:E (ssem_ ps d m.2 m'.2)%:E m'.

Definition kerhl2_ ps f c d g :=
  forall m : rmem, exists2 nu,
      scoupling (ssem_ ps c m.1) (ssem_ ps d m.2) nu
    & (\E_(nu) [rstar (rmass ps c d g m)] <= f m)%E.

Lemma kerhl2_erhl ps f c d g :
  kerhl2_ ps f c d g <-> (forall s0, erhl_ ps (bound f s0) c d (rmass ps c d g s0)).
Proof.
rewrite /bound; split.
+ move=> h s0 m; case: (h m) => nu hnu hle.
  case: ifP => [/eqP eqm|_]; last first.
  - by exists nu => //; exact: leey.
  by exists nu => //; rewrite -eqm.
+ move=> h m; case: (h m m) => nu hnu; rewrite eqxx => hle.
  by exists nu.
Qed.

Lemma erhl_kerhl2 ps f c d (g : rcond) :
  kerhl2_ ps f c d (fun _ _ _ => g) <-> erhl_ ps f c d g.
Proof. by split=> h m; case: (h m) => nu ??; exists nu. Qed.

Definition rcond2_mono g :=
  forall (r1 r1' r2 r2' : \bar R), (r1 <= r1')%E -> (r2 <= r2')%E ->
    forall m0 m, (g m0 r1 r2 m <= g m0 r1' r2' m)%E.

Definition rcond2_pos g := forall m0 r1 r2 m, (0 <= g m0 r1 r2 m)%E.

Definition rswap2m g : rcond2m :=
  fun m0 r1 r2 m => g (m0.2, m0.1) r2 r1 (m.2, m.1).

Lemma rswap2mK g : forall m0 r1 r2 m, rswap2m (rswap2m g) m0 r1 r2 m = g m0 r1 r2 m.
Proof. by move=> [? ?] ? ? [? ?]. Qed.

Lemma rcond2_mono_swap g : rcond2_mono g -> rcond2_mono (rswap2m g).
Proof. by move=> h r1 r1' r2 r2' h1 h2 m0 m; exact: h. Qed.

Lemma rcond2_pos_swap g : rcond2_pos g -> rcond2_pos (rswap2m g).
Proof. by move=> h m0 r1 r2 m; exact: h. Qed.

(* ==================================================================== *)
(* Relational procedure contracts                                        *)
(* ==================================================================== *)

Definition rclause2 : Type := rcond * rcond2m.

Definition get_pre2  (an : rclause2) := let: (pre, _) := an in pre.
Definition get_post2 (an : rclause2) := let: (_, post) := an in post.

Definition rphi2 : Type := option Y -> option Y -> rclause2.

Definition rphi2_swap (cl : rphi2) : rphi2 :=
  fun o1 o2 => (rswap (get_pre2 (cl o2 o1)), rswap2m (get_post2 (cl o2 o1))).

(** Empty procedure contract **)

Definition empty_rprecondition2  : rcond   := (fun _ => +oo)%E.
Definition empty_rpostcondition2 : rcond2m := (fun _ _ _ _ => 0)%E.

Definition empty_rclause2 : rclause2 :=
  (empty_rprecondition2, empty_rpostcondition2).

Definition rcl2_empty : rphi2 := fun _ _ => empty_rclause2.

(** Properties of procedure contracts **)

Definition rcl2_pre_pos (cl : rphi2) :=
  forall o1 o2 m, (0 <= get_pre2 (cl o1 o2) m)%E.

Definition rcl2_post_pos (cl : rphi2) :=
  forall o1 o2, rcond2_pos (get_post2 (cl o1 o2)).

Definition rcl2_post_mono (cl : rphi2) :=
  forall o1 o2, rcond2_mono (get_post2 (cl o1 o2)).

Definition rcl2_skip_valid (cl : rphi2) :=
  forall s : rmem,
    (get_post2 (cl None None) s 1%E 1%E s <= get_pre2 (cl None None) s)%E.

Lemma rcl2_pre_pos_empty : rcl2_pre_pos rcl2_empty.
Proof. by move=> ???; exact: leey. Qed.

Lemma rcl2_post_pos_empty : rcl2_post_pos rcl2_empty.
Proof. by move=> *; rewrite /= /empty_rpostcondition2. Qed.

Lemma rcl2_post_mono_empty : rcl2_post_mono rcl2_empty.
Proof. by move=> *; rewrite /= /empty_rpostcondition2. Qed.

Lemma rcl2_skip_valid_empty : rcl2_skip_valid rcl2_empty.
Proof. by move=> ?; exact: leey. Qed.

Lemma rcl2_pre_pos_swap cl : rcl2_pre_pos cl -> rcl2_pre_pos (rphi2_swap cl).
Proof. by move=> h o1 o2 m; exact: h. Qed.

Lemma rcl2_post_pos_swap cl : rcl2_post_pos cl -> rcl2_post_pos (rphi2_swap cl).
Proof. by move=> h o1 o2; apply: rcond2_pos_swap; exact: h. Qed.

Lemma rcl2_post_mono_swap cl : rcl2_post_mono cl -> rcl2_post_mono (rphi2_swap cl).
Proof. by move=> h o1 o2; apply: rcond2_mono_swap; exact: h. Qed.

Lemma rcl2_skip_valid_swap cl : rcl2_skip_valid cl -> rcl2_skip_valid (rphi2_swap cl).
Proof. by move=> h [s1 s2]; exact: (h (s2, s1)). Qed.

End erhl2.

(* ==================================================================== *)
(* Contract environments as a structure: the properties needed by the   *)
(* recursion rule are bundled with the contracts (as [isPhi] in ehl2).  *)
(* ==================================================================== *)
HB.mixin Record isRPhi2 {R : realType} {A B : codeType} {X Xg Y : eqType}
  {M : memType A B X Xg}
  (cl : option Y -> option Y -> @rclause2 R A B X Xg M) := {
  rpre_pos2   : rcl2_pre_pos cl;
  rpost_pos2  : rcl2_post_pos cl;
  rpost_mono2 : rcl2_post_mono cl;
  rskip_valid2 : rcl2_skip_valid cl;
}.

HB.structure Definition RPhi2 {R : realType} {A B : codeType} {X Xg Y : eqType}
    {M : memType A B X Xg} :=
  {f of @isRPhi2 R A B X Xg Y M f}.

HB.instance Definition _ {R : realType} {A B : codeType} {X Xg Y : eqType}
    {M : memType A B X Xg} :=
  isRPhi2.Build R A B X Xg Y M (@rcl2_empty R A B X Xg Y M)
    rcl2_pre_pos_empty rcl2_post_pos_empty rcl2_post_mono_empty
    rcl2_skip_valid_empty.

HB.instance Definition _ {R : realType} {A B : codeType} {X Xg Y : eqType}
    {M : memType A B X Xg} (cl : @RPhi2.type R A B X Xg Y M) :=
  isRPhi2.Build R A B X Xg Y M (rphi2_swap cl)
    (rcl2_pre_pos_swap _ (@rpre_pos2 _ _ _ _ _ _ _ cl))
    (rcl2_post_pos_swap _ (@rpost_pos2 _ _ _ _ _ _ _ cl))
    (rcl2_post_mono_swap _ (@rpost_mono2 _ _ _ _ _ _ _ cl))
    (rcl2_skip_valid_swap _ (@rskip_valid2 _ _ _ _ _ _ _ cl)).
