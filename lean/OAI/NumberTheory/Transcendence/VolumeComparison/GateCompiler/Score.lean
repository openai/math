module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Base
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Plan

/-!
# Evaluation of a plan

Plans from the common-input compiler are played on a **baseline**.
Its script endpoints are evaluated on this same point.

References and credits as in `Syntax`, `Plan`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice PeriodBounds
variable {ι : Type} {G : Reg ι → Type*} {X Y : Reg ι}

section
variable [OperatorBounds]

/-- Evaluation on a baseline. -/
def planEval (C : PriceSystem ι) (σ : Program C.mood G) (b : Cable X)
    (p : Plan G X) :=
  Sheet.play C.U (endpoint C σ b) p

variable {C : PriceSystem ι} {σ τ : Program C.mood G} {p : Plan G X}

lemma planEval_congr
    (h : p.All fun a _ => a.1.All (fun X g => σ X g = τ X g)) (b : Cable X) :
    planEval C σ b p = planEval C τ b p := by
  refine Sheet.play_congr _ _ _ (h.imp fun _ _ ha => ?_)
  unfold endpoint Script.play
  rw [Script.eval_congr ha]

lemma Plan.Reads.congr {x : Seed G Y} (h : p.Reads x)
    (he : x.All (fun X g => σ X g = τ X g)) (b : Cable X) :
    planEval C σ b p = planEval C τ b p :=
  planEval_congr (h.given he) b

/-- The result of approximating the seed by plan p, then applying the
final gate (extended trivially to auxiliaries). -/
def Operand.mock {F : Reg ι → Type*} {Z : Reg ι}
    (C : PriceSystem ι) (σ : Program C.mood G) (τ : Program C.mood F)
    (b : Cable (X.prod Z)) (p : Plan G (X.prod Z)) (x : Operand G F X) :=
  Script.play C τ (planEval C σ b p) (x.finalGate.tensor (.ident Z))

end

namespace Sheet

variable {α β : Type*}

/-- Apply f to labels, leaving scores unchanged. -/
def relabel (f : α → β) (p : Sheet ι α) : Sheet ι β :=
  p.map fun a => (f a.1, a.2)

@[simp] lemma size_relabel (f : α → β) (p : Sheet ι α) :
    (p.relabel f).size = p.size :=
  Pairing.Term.size_map ..

@[simp] lemma all_relabel (f : α → β) (p : Sheet ι α) (P : β × (ι → ℝ) → ℝ → Prop) :
    (p.relabel f).All P ↔ p.All (fun a => P (f a.1, a.2)) :=
  Pairing.Term.all_map ..

lemma Marks.relabel {p : Sheet ι α} {B : ℝ} (h : Marks B p) (f : α → β) :
    Marks B (p.relabel f) :=
  (all_relabel ..).mpr h

lemma Marks.bump {p : Sheet ι α} {B : ℝ} (h : Marks B p) (s : ℝ) :
    Marks (B + |s|) (p.bump s) := by
  refine (Pairing.Term.all_bump ..).mpr (h.imp fun _ t k i => ?_)
  exact (add_le_add_right (abs_add_le t s) _).trans
    ((add_assoc ..).symm.trans_le (add_le_add_left (k i) _))

lemma sealed_relabel {p : Sheet ι α} {a : α} {w : ℝ} (h : p.Sealed (a,0) w)
    (f : α → β) :
    (p.relabel f).Sealed (f a,0) w := by
  obtain ⟨hw, q, rfl⟩ := h
  exact ⟨hw, relabel f q, rfl⟩

variable {W : Type*} [Lattice W] [Book W] (U : Ultrafilter ι)

lemma play_relabel (f : α → β) (z : β → W) (p : Sheet ι α) :
    (p.relabel f).play U z = p.play U (z ∘ f) :=
  Pairing.Term.interp_map ..

lemma play_bump (p : Sheet ι α) (z : α → W) (s : ℝ) :
    play U z (p.bump s) = shift (p.play U z) s :=
  Pairing.Term.read_bump ..

lemma map_play {V : Type*} [Lattice V] [Book V] (g : W → V)
    (mi : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (ma : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
    (sh : ∀ x t, g (shift x t) = shift (g x) t)
    (p : Sheet ι α) {z : α → W} {z' : α → V}
    (h : p.All fun a _ => g (z a.1) = z' a.1) :
    g (p.play U z) = p.play U z' := by
  refine p.map_interp g mi ma (fun t x => sh x t) (fun a ha => ?_)
  rw [sh, Pairing.Term.all_iff.mp h a ha]

end Sheet

namespace Plan

variable {J K : Type} [Field K]

/-- Plan flattened to a sheet on arithmetic-gate labels. -/
abbrev outfit (p : Plan (Fleet J K) X) : Sheet ι (Fleet J K X) :=
  Sheet.relabel Script.fleet p

end Plan

end OAI.NumberTheory.Transcendence.VolumeComparison
