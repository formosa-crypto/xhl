From HB                 Require Import structures.
From mathcomp           Require Import boot order algebra.
From mathcomp           Require  finmap.
From mathcomp.classical Require Import boolp.
From mathcomp.reals     Require Import reals constructive_ereal.
From mathcomp.analysis  Require Import esum ereal subpmf
  probability_measure random_variable.
From xhl.pwhile         Require Import notations mem inhabited pwhile psemantic range.

Import GRing.Theory Order.Theory Num.Theory.

Local Open Scope ereal_scope.
Local Open Scope subpmf_scope.

(* -------------------------------------------------------------------- *)

Reserved Notation "\E_ mu [ f ]" (at level 2, format "\E_ mu  [ f ]").

Notation "\E_( mu ) [ f ]" := ('E_(measure_of_pmf mu)[f]).

(* -------------------------------------------------------------------- *)
Section ehl.
Context {R : realType} {A B : codeType} {X Xg Y : eqType} {mem : memType A B X Xg}.

Local Notation Distr T := R.-pmf T%type.

Definition cond := mem -> \bar R.

Definition cond2 := mem -> mem -> \bar R.

Definition cmd  := (@cmd_ R A B X Xg mem Y).
Definition psi := Y -> cmd.

(* -------------------------------------------------------------------- *)
(* eHoare triple                                                        *)
(* -------------------------------------------------------------------- *)

Implicit Types  (f g h : cond).

Definition ehl_ (ps:psi) f c g := forall m : mem, (\E_(ssem_ ps c m) [g] <= f m)%E.

(* -------------------------------------------------------------------- *)
(* Generic eHoare triple                                                *)
(* -------------------------------------------------------------------- *)

Definition kehl_ (ps:psi) f c (g: cond2) :=
  forall m : mem, (\E_(ssem_ ps c m) [(fun m' => g m m')] <= f m)%E.

Definition bound {T : choiceType} (g : T -> \bar R) m0 m :=
  if (m == m0) then (g m) else +oo%E.

Lemma kehl_ehl ps P c Q :
  kehl_ ps P c Q <-> (forall s0, ehl_ ps (bound P s0) c (fun s => Q s0 s)).
Proof.
rewrite /bound; split.
+ move=> h m0 m.
  case: ifP.
  - by move => /eqP <-.
  - move => _. exact : leey.
+ move => h m.
  have // := (h m m).
  by rewrite eq_refl.
Qed.

Lemma ehl_kehl ps P c Q :
  kehl_ ps P c (fun _ => Q) <-> ehl_ ps P c Q.
Proof.  by split; move => h m; apply h. Qed.

(* -------------------------------------------------------------------- *)
Lemma espe_dlet_ret (mu : Distr mem) (g : cond) m rs :
  (forall m, (0 <= g m)%E) ->
  \E_(\bind_(m' <- mu) pmf_ret (mret m m' rs)) [g]
    = \E_(mu) [fun m'' => g (mret m m'' rs)].
Proof.
  move=> Hg; rewrite expectation_pmf_bind //=.
  by apply /expectation_eq => ?; rewrite expectation_pmf_ret.
Qed.

(* -------------------------------------------------------------------- *)
(* Procedire contract                                                   *)
(* -------------------------------------------------------------------- *)
Definition clause : Type := cond * cond2.

Definition get_pre (an:clause) :=
  let (pre,_) := an in
  pre.

Definition get_post (an:clause) :=
  let (_,post) := an in
  post.

Definition phi : Type := Y -> clause.

(** Empty procedure contract **)

Definition empty_precondition : cond := (fun _ => +oo)%E.

Definition empty_postcondition :  cond2 := (fun _ _ => 0)%E.

Definition empty_clause : clause := (empty_precondition, empty_postcondition).

Definition cl_empty: Y -> clause := fun _ => empty_clause.

(** Properties on procedure contract **)

Definition cl_pre_pos (cl: phi) :=
  forall (f: Y), (forall x , 0 <= (get_pre (cl f)) x )%E.

Definition cl_post_pos (cl: phi) :=
  forall (f: Y), (forall x x', 0 <= (get_post (cl f)) x x')%E.

(* -------------------------------------------------------------------- *)
(* Lift boolean condition to extended reals                             *)
(* -------------------------------------------------------------------- *)
Definition lift (b: mem -> bool) f (m: mem) : \bar R :=
  match (b m) with
  | true => (f m)
  | false => +oo
  end.

End ehl.

(* [clause] does not mention [Y], so it takes [R A X M]; [cl_empty] does,
 * so it takes [R A X Y M]. *)
HB.mixin Record isPhi {R : realType} {A B : codeType} {X Xg Y : eqType}
  {M : memType A B X Xg} (cl : Y -> (@clause R A B X Xg M)) :=
  {
    pre_pos : cl_pre_pos cl;
    post_pos : cl_post_pos cl;
  }.

HB.structure Definition Phi {R : realType} {A B : codeType} {X Xg Y : eqType}
    {M : memType A B X Xg} :=
  {f of @isPhi R A B X Xg Y M f}.

Lemma pre_pos_cl_empty
  {R : realType} {A B : codeType} {X Xg Y : eqType} {M : memType A B X Xg} :
  cl_pre_pos (@cl_empty R A B X Xg Y M).
Proof. by move => f m //=; exact: leey. Qed.

Lemma post_pos_cl_empty
  {R : realType} {A B : codeType} {X Xg Y : eqType} {M : memType A B X Xg} :
  cl_post_pos (@cl_empty R A B X Xg Y M).
Proof.  by []. Qed.

HB.instance Definition _ {R : realType} {A B : codeType} {X Xg Y: eqType}
    {M : memType A B X Xg} :=
  isPhi.Build R A B X Xg Y M (@cl_empty R A B X Xg Y M)
    pre_pos_cl_empty post_pos_cl_empty.
