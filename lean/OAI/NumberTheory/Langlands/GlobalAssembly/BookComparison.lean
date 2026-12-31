module

public import OAI.NumberTheory.Langlands.GlobalAssembly.WeilBase
public import OAI.NumberTheory.Langlands.GlobalAssemblyPower

/-!
# Comparison of books
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open CFT WeilAtlas

variable {F E : GObj} {K L : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Group L] [TopologicalSpace L] [GalCompact L] {X : ClassFamily K} {Y : ClassFamily L}

variable [GlobalFormation]

theorem compare {B : Book K} (n : B.Norm)
    (e : B.ledger.Matches (ledger Y))
    (d : B.ledger.Full ∨ B.ledger.Plenty (ledger Y)) (t : IsWeilBase Y) :
    ∃ p : MotionHom K L, ∀ {F : GObj} (i : Posn F), B.wants i → ∀ x,
      Y.cl i.toClosureHom (p.homF i.toClosureHom x) = B.cl i.toClosureHom x := by
  obtain ⟨u,h⟩ := Ledger.Matches.compare e n.rich n.coherent d (target t)
  let p : MotionHom K L := ⟨u,h.gal⟩
  refine ⟨p,fun i wi x => ?_⟩
  rw [← mark Y i, ← B.mark i]
  have eq : inc L i (p.homF _ x) = u (inc K i x) := p.subtype_homF ..
  rw [eq]
  exact h.mark wi _ ((B.over_iff ..).mpr ⟨_,rfl⟩)

end OAI.NumberTheory.Langlands.GlobalAssembly
