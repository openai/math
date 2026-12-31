module

public import OAI.NumberTheory.Langlands.ULPlan.Map
public import OAI.NumberTheory.Langlands.ULPlan.SeqSub

/-!
# Subobjects in a measured ultralimit

The raw-sequence operation `P.sub X` is a surjective bounded lattice hom,
commuting with push, pull, range, ker, etc.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]
variable (X Y : P.cat)

/-- Raw sequence of subobjects. -/
def rawSub (s : ∀ i, Sb (X.rep i)) : Sb (P.repr X) :=
  P.seqSub _ s

@[simp] theorem eval_rawSub (s : ∀ i, Sb (X.rep i)) (i : I) :
    (P.eval i).sub (P.rawSub X s) = s i :=
  P.eval_seqSub _ s i

/-- Pass a sequence of subobjects to the limit. -/
def sub (s : ∀ i, Sb (X.rep i)) : Sb X :=
  P.q.sub (P.rawSub X s)

theorem sub_eval {A : P.Seq} (S : Sb A) :
    P.sub (P.q A) (fun i => (P.eval i).sub S) = P.q.sub S :=
  congrArg P.q.sub (P.seqSub_eval S)

theorem sub_surjective : Function.Surjective (P.sub X) := by
  intro T
  obtain ⟨S, h⟩ := P.quo.sub_surj (X := P.repr X) T
  exact ⟨_, (P.sub_eval S).trans h⟩

theorem sub_congr {s t : ∀ i, Sb (X.rep i)} (h : ∀ i, s i = t i) :
    P.sub X s = P.sub X t :=
  congrArg _ (funext h)

/-- Compute `P.sub` using a subobject in the sequence category. -/
theorem sub_eq {s : ∀ i, Sb (X.rep i)} (S : Sb (P.repr X))
    (h : ∀ i, (P.eval i).sub S = s i) : P.sub X s = P.q.sub S :=
  (P.sub_congr X fun i => (h i).symm).trans (P.sub_eval S)

@[simp] theorem sub_top : P.sub X (fun _ => ⊤) = ⊤ :=
  (P.sub_eq X ⊤ fun i => (P.eval i).sub_top).trans P.q.sub_top

@[simp] theorem sub_top' : P.sub X ⊤ = ⊤ := P.sub_top X

@[simp] theorem sub_bot : P.sub X (fun _ => ⊥) = ⊥ :=
  (P.sub_eq X ⊥ fun i => (P.eval i).sub_bot).trans P.q.sub_bot

@[simp] theorem sub_bot' : P.sub X ⊥ = ⊥ := P.sub_bot X

theorem sub_sup (s t : ∀ i, Sb (X.rep i)) :
    P.sub X (fun i => s i ⊔ t i) = P.sub X s ⊔ P.sub X t := by
  refine (P.sub_eq X (P.rawSub X s ⊔ P.rawSub X t) ?_).trans (P.q_exact.sub_sup ..)
  intro i
  rw [(P.eval_exact i).sub_sup]
  simp only [eval_rawSub]

theorem sub_inf (s t : ∀ i, Sb (X.rep i)) :
    P.sub X (fun i => s i ⊓ t i) = P.sub X s ⊓ P.sub X t := by
  refine (P.sub_eq X (P.rawSub X s ⊓ P.rawSub X t) ?_).trans (P.q_exact.sub_inf ..)
  intro i
  rw [(P.eval_exact i).sub_inf]
  simp only [eval_rawSub]

/-- `P.sub` as a lattice hom. -/
def subHom : BoundedLatticeHom (∀ i, Sb (X.rep i)) (Sb X) where
  toFun := P.sub X
  map_sup' := P.sub_sup X
  map_inf' := P.sub_inf X
  map_top' := P.sub_top X
  map_bot' := P.sub_bot X

theorem subHom_apply (s : ∀ i, Sb (X.rep i)) :
    P.subHom X s = P.sub X s := rfl

theorem sub_mono : Monotone (P.sub X) :=
  OrderHomClass.monotone (P.subHom X)

variable (f : ∀ i, Mor (X.rep i) (Y.rep i))

theorem sub_range :
    P.sub Y (fun i => (f i).range) = (P.map X Y f).range :=
  (P.sub_eq Y (P.raw X Y f).range fun i =>
    (P.eval_exact i).sub_range _).trans (P.q_exact.sub_range _)

theorem sub_ker :
    P.sub X (fun i => (f i).ker) = (P.map X Y f).ker :=
  (P.sub_eq X (P.raw X Y f).ker fun i =>
    (P.eval_exact i).sub_ker _).trans (P.q_exact.sub_ker _)

theorem sub_push (s : ∀ i, Sb (X.rep i)) :
    P.sub Y (fun i => (f i).push (s i)) = (P.map X Y f).push (P.sub X s) := by
  refine (P.sub_eq Y ((P.raw X Y f).push (P.rawSub X s)) ?_).trans (P.q_exact.sub_push ..)
  intro i
  rw [(P.eval_exact i).sub_push]
  simp only [eval_raw, eval_rawSub]

theorem sub_pull (t : ∀ i, Sb (Y.rep i)) :
    P.sub X (fun i => (f i).pull (t i)) = (P.map X Y f).pull (P.sub Y t) := by
  refine (P.sub_eq X ((P.raw X Y f).pull (P.rawSub Y t)) ?_).trans (P.q_exact.sub_pull ..)
  intro i
  rw [(P.eval_exact i).sub_pull]
  simp only [eval_raw, eval_rawSub]

theorem sub_prod (s : ∀ i, Sb (X.rep i)) (t : ∀ i, Sb (Y.rep i)) :
    P.sub (bip X Y) (fun i => (s i).prod (t i)) = (P.sub X s).prod (P.sub Y t) := by
  unfold Sb.prod
  rewrite [← P.map_fst X Y, ← P.map_snd X Y, ← sub_pull, ← sub_pull, ← sub_inf]
  rfl

theorem sub_graph :
    P.sub (bip X Y) (fun i => (f i).graph) = (P.map X Y f).graph := by
  rw [← bip.range_graph, ← P.map_aid X, ← map_lift, ← sub_range]
  exact P.sub_congr _ fun i => (bip.range_graph (f i)).symm

end OAI.NumberTheory.Langlands.ULPlan
