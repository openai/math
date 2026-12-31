module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Stamp

/-!
# Charging fewer edges for a stamp

Often we want all new edges on some vertices, but don't want
extraneous new edges at other vertices (e.g., if going to do a
subsequent reduction via resolution). One can use the stamp
criterion even through such a quota.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

namespace Stamp

open DG

variable {ι : Type} {U : Studio ι}
variable (s : Stamp U)

/-- In the image of the old edges. -/
def Old {x y} (f : s.seed.edge x y) : Prop :=
  ∃ x' y', s.inc.obj x' = x ∧ s.inc.obj y' = y ∧ ∃ f', HEq (@Graph.Map.map _ _ s.inc x' y' f') f

variable (q : s.seed.Obj → Prop)

/-- Keep the enlarged edges at vertex pairs satisfying q; elsewhere only the old edges. -/
abbrev quotaGraph : Graph where
  Obj := s.seed.Obj
  edge x y := { f : s.seed.edge x y // s.Old f ∨ q x ∧ q y }

abbrev quotaMap : (s.quotaGraph q).Map s.seed where
  obj := id
  map f := f.val

abbrev quota : Stamp U where
  heart := s.heart
  ink := s.ink
  seed := s.quotaGraph q
  inc := ⟨s.inc.obj, fun f => ⟨s.inc.map f, .inl ⟨_,_,rfl,rfl,f,.refl _⟩⟩⟩
  roll := s.roll.pre (s.quotaMap q)

theorem kept (inj : Function.Injective s.inc.obj)
    {x y} (f : (s.quota q).seed.edge (s.inc.obj x) (s.inc.obj y)) :
    (∃ g : U.seed.edge x y, (s.quota q).inc.map g = f) ∨ q (s.inc.obj x) ∧ q (s.inc.obj y) := by
  rcases f.property with ⟨x',y',e,d,g,p⟩ | k
  · obtain rfl := inj e
    obtain rfl := inj d
    left
    exact ⟨g, Subtype.ext (eq_of_heq p)⟩
  · exact Or.inr k

variable {s} {r : ℝ}

theorem Good.quota (h : s.Good r) : (s.quota q).Good r where
  pos := h.pos
  exact := h.exact
  mass := h.mass
  cover := h.cover
  agrees := h.agrees
  live := h.live
  natural f := h.natural f.val

end Stamp

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
