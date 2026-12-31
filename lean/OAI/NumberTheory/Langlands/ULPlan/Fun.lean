module

public import OAI.NumberTheory.Langlands.ULPlan.Eventually
public import OAI.NumberTheory.Langlands.Serre.Desc
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Functors into and out of measured ultralimits

* `P.into F ok`, from a family of functors.
* `P.desc G h`, Serre descent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v w z

section

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]
variable {D : Ac}

section Into

variable (F : ∀ i, AF D (C i)) (ok : ∀ X, P.ok (fun i => F i X))

@[instance_reducible]
def into : AF D P.cat where
  obj X := P.obj (fun i => F i X) (ok X)
  map f := P.map _ _ fun i => (F i).map f
  map_aid X := (P.map_congr _ _ fun i => (F i).map_aid X).trans (P.map_aid _)
  map_seq f g := by
    rw [← map_seq]
    exact P.map_congr _ _ fun i => (F i).map_seq f g
  map_add f g := by
    rw [← map_add]
    exact P.map_congr _ _ fun i => (F i).map_add f g

@[simp] theorem rep_into (X : D) (i : I) :
    ((P.into F ok) X).rep i = F i X := rfl

theorem into_map {X Y : D} (f : Mor X Y) :
    (P.into F ok).map f =
      P.map (P.into F ok X) (P.into F ok Y) (fun i => (F i).map f) := rfl

variable [Abel D]

theorem into_exact (h : ∀ᶠ i in U.f, (F i).Exact) : (P.into F ok).Exact := by
  intro X Y Z f g e
  rw [into_map, into_map]
  exact P.map_short _ _ _ (h.mono fun i hi => hi e)

theorem into_sub {X : D} (S : Sb X) :
    (P.into F ok).sub S =
      P.sub (P.into F ok X) (fun i => (F i).sub S) :=
  (P.sub_range (P.into F ok S.obj) (P.into F ok X)
    (fun i => (F i).map S.incl)).symm

end Into

section Desc

variable (G : AF P.Seq D) (h : G.Inverts P.negligible.Weak)

@[instance_reducible]
def desc : AF P.cat D := P.quo.desc G h

theorem desc_apply (X : P.cat) : P.desc G h X = G (P.repr X) := rfl

theorem desc_q (X : P.Seq) : P.desc G h (P.q X) = G X := rfl

theorem desc_q_map {X Y : P.Seq} (f : Mor X Y) :
    (P.desc G h).map (P.q.map f) = G.map f :=
  P.quo.desc_map G h f

theorem desc_map (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (P.desc G h).map (P.map X Y f) = G.map (P.raw X Y f) :=
  P.desc_q_map G h (P.raw X Y f)

theorem q_seq_desc : P.q.seq (P.desc G h) = G :=
  P.quo.seq_desc G h

variable [Abel D]

theorem desc_exact (e : G.Exact) : (P.desc G h).Exact :=
  P.quo.desc_exact G h e

theorem desc_q_sub {X : P.Seq} (S : Sb X) :
    (P.desc G h).sub (P.q.sub S) = G.sub S := by
  refine ((P.desc G h).sub_range_of_monic (P.q_exact.map_monic S.incl_monic)).trans ?_
  rewrite [desc_q_map]
  rfl

theorem desc_sub (X : P.cat) (s : ∀ i, Sb (X.rep i)) :
    (P.desc G h).sub (P.sub X s) = G.sub (P.rawSub X s) :=
  P.desc_q_sub G h _

end Desc

/-- To prove strict equality of functors, test on raw arrows. Particularly
useful with definitionally equal object maps. -/
theorem fun_ext {F G : AF P.cat D} (obj : ∀ X, F X = G X)
    (map : ∀ X Y f, HEq (F.map (P.map X Y f)) (G.map (P.map X Y f))) : F = G := by
  obtain ⟨b, f, i, m, a⟩ := F
  obtain ⟨b', g, j, n, c⟩ := G
  have e : b = b' := funext obj
  subst b'
  have e : @f = @g := by
    funext X Y u
    let F : AF P.cat D := ⟨b, f, i, m, a⟩
    let G : AF P.cat D := ⟨b, g, j, n, c⟩
    have h : f u ≫ₐ aid _ = aid _ ≫ₐ g u := by
      refine P.natural F G (fun X => aid (b X)) ?_ u
      intro X Y v
      change f _ ≫ₐ aid _ = aid _ ≫ₐ g _
      rw [Mor.aid_seq, Mor.seq_aid]
      exact eq_of_heq (map X Y v)
    simpa using h
  subst g
  rfl

end

/-! ## Passing between measured ultralimits -/

section

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable {J : Type w} {V : UFrame J} {D : J → Ac.{z}} [∀ j, Abel (D j)]
variable (P : ULPlan U C) (Q : ULPlan V D)

variable (F : ∀ j, AF P.Seq (D j))

structure Pass : Prop where
  ok : ∀ X, Q.ok (fun j => F j X)
  exact : ∀ᶠ j in V.f, (F j).Exact
  mass : ∀ X, Q.mass (fun j => F j X) = P.seqLength X

variable (h : P.Pass Q F) [Serre.Available.{max w z}]

variable {P Q F} in
theorem Pass.inverts : (Q.into F h.ok).Inverts P.negligible.Weak :=
  Serre.inverts (Q.into_exact F h.ok h.exact) fun X k =>
    elen_faithful Q.cat _ ((h.mass X).trans k)

variable [Serre.Available.{max u v}]

@[instance_reducible]
def send : AF P.cat Q.cat :=
  P.desc (Q.into F h.ok) h.inverts

theorem rep_send (X : P.cat) (j : J) :
    (P.send Q F h X).rep j = F j (P.repr X) := rfl

theorem send_map (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (P.send Q F h).map (P.map X Y f) =
      Q.map (P.send Q F h X) (P.send Q F h Y) (fun j => (F j).map (P.raw X Y f)) :=
  P.desc_map _ h.inverts X Y f

theorem send_sub (X : P.cat) (s : ∀ i, Sb (X.rep i)) :
    (P.send Q F h).sub (P.sub X s) =
      Q.sub (P.send Q F h X) (fun j => (F j).sub (P.rawSub X s)) :=
  (P.desc_sub _ h.inverts X s).trans (Q.into_sub F h.ok _)

theorem send_exact : (P.send Q F h).Exact :=
  P.desc_exact _ h.inverts (Q.into_exact F h.ok h.exact)

theorem elen_send (X : P.cat) :
    elen Q.cat (P.send Q F h X) = elen P.cat X :=
  h.mass (P.repr X)

theorem send_scales [P.FiniteMass] [Q.FiniteMass] :
    (P.send Q F h).Scales 1 :=
  AF.scales_one_iff.mpr ⟨P.send_exact Q F h, fun X =>
    congrArg ENNReal.toReal (P.elen_send Q F h X)⟩

theorem send_faithful : (P.send Q F h).Faithful := by
  rw [(P.send_exact Q F h).faithful_iff]
  intro X k
  exact elen_faithful P.cat _ ((P.elen_send Q F h X).symm.trans ((elen Q.cat).isZero k))

end

/-! ## Reindexing -/

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable {J : Type w} {V : UFrame J}
variable (P : ULPlan U C)

theorem pass_reindex (r : V.Reindex U) (Q : ULPlan V (fun j => C (r j)))
    (wt : ∀ j, Q.weight j = P.weight (r j))
    (incl : ∀ x, P.ok x → Q.ok (fun j => x (r j))) :
    P.Pass Q (fun j => P.eval (r j)) where
  ok X := incl _ (P.ok_eval X)
  exact := Eventually.of_forall fun j => P.eval_exact (r j)
  mass X := by
    refine tendsto_nhds_unique (Q.tendsto_mass _) ?_
    simpa only [wt, Function.comp_def] using (P.tendsto_seqLength X).comp r.tendsto

variable [Serre.Available.{max u v}] [Serre.Available.{max w v}]
variable (r : J → I) (Q : ULPlan V (fun j => C (r j)))
variable (h : P.Pass Q (fun j => P.eval (r j)))

local notation "R" => P.send Q (fun j => P.eval (r j)) h

theorem rep_send_eval (X : P.cat) (j : J) :
    (R X).rep j = X.rep (r j) := rfl

theorem send_eval_map (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (R).map (P.map X Y f) =
      Q.map (R X) (R Y) (fun j => f (r j)) :=
  P.send_map Q _ h X Y f

theorem send_eval_sub (X : P.cat) (s : ∀ i, Sb (X.rep i)) :
    (R).sub (P.sub X s) =
      Q.sub (R X) (fun j => s (r j)) :=
  (P.send_sub Q _ h X s).trans
    (Q.sub_congr (R X) fun j => P.eval_rawSub X s (r j))

end OAI.NumberTheory.Langlands.ULPlan
