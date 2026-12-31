module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission

/-!
# Physical opals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Backdrop

open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {W : WireSys B.N}

/-- Physical horizontal cuts, indexed by yaw then sigil word. -/
abbrev Opals (B : Backdrop) (S : FieldSetup F) (W : WireSys B.N) :=
  ℚ → ∀ w, B.Cuts S W w

namespace Opals
variable (o : B.Opals S W)

def gem (c : ℚ) (w : Sigils) :=
  if c = 0 ∨ w = ∅ then ⊥ else o c w

@[simp] lemma gem_zero (w) : o.gem 0 w = ⊥ := by simp [gem]

@[simp] lemma gem_empty (c) : o.gem c ∅ = ⊥ := by simp [gem]

def visit {V} (e : W.Emb V) : B.Opals S V := fun c w => e.app (o c w)

variable {I : Type} {V : I → WireSys B.N}

def Through (j : W.Junction V) (p : ∀ i, B.Opals S (V i)) : Prop :=
  ∀ c w, j.rel (o c w) (fun i => p i c w)

lemma Through.gem {o : B.Opals S W} {j : W.Junction V} {p}
    (h : o.Through j p) {U} (k : j.Valid U) (c w) :
    j.rel (o.gem c w) (fun i => (p i).gem c w) := by
  by_cases b : c = 0 ∨ w = ∅
  · simp only [Opals.gem, ite_eq_left b]; exact k.bot
  · simp only [Opals.gem, ite_eq_right b]; exact h ..

end Opals
end OAI.NumberTheory.Langlands.LatticeModifications.Backdrop
