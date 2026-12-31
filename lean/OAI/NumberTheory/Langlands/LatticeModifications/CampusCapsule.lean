module

public import OAI.NumberTheory.Langlands.LocalGeneric
public import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook

/-!
# Generic inputs for SaleBooks

A capsule consists of formal bundles and a generic cut for each site,
with positive mass scale independent of the site. It can be used to
manufacture offers for any width scale; see `CapsuleBook`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac

variable {I : Type*}

/-- Probe depth unit, together with a window wider by an unlimited factor. -/
structure Viewport (U : UFrame I) where
  width : I → ℝ
  width_pos (i) : 0 < width i
  W : I → ℝ
  W_pos (i) : 0 < W i
  wide (H : ℝ) : ∀ᶠ i in U.f, width i * H ≤ W i

variable [GenericKit.{0}]

structure Capsule (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] (sites : I → Type*) where
  bundle : ∀ i, FB (C i)
  cut (i : I) : sites i → Sb (gen (C i) (bundle i))
  mass : I → ℝ
  unit : I → ℝ
  mass_pos (i) : 0 < mass i
  unit_pos (i) : 0 < unit i

namespace Capsule

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    {sites : I → Type*} (c : Capsule C sites)

structure Valid (U : UFrame I) : Prop where
  mass_le : ∃ k, ∀ᶠ i in U.f, c.mass i ≤ k * c.unit i
  cut_le : ∃ k, ∀ᶠ i in U.f, ∀ x, rk (c.cut i x) ≤ k * c.mass i

/-- Optional sharp cost. -/
def Efficient (U : UFrame I) : Prop :=
  ∀ k : ℝ, 1 < k → ∀ᶠ i in U.f, ∀ x, rk (c.cut i x) ≤ k * c.mass i

variable {U : UFrame I}

abbrev sound (v : Viewport U) : Sound U :=
  ⟨v.width,c.unit,v.width_pos,c.unit_pos⟩

abbrev bus (v : Viewport U) (i : I) := win (v.W i) (c.bundle i)

def reindex {J : Type*} (f : J → I) :
    Capsule (fun j => C (f j)) (fun j => sites (f j)) where
  bundle j := c.bundle (f j)
  cut j := c.cut (f j)
  mass := c.mass ∘ f
  unit := c.unit ∘ f
  mass_pos _ := c.mass_pos _
  unit_pos _ := c.unit_pos _

lemma Valid.reindex {c : Capsule C sites} {J : Type*} {V : UFrame J} {f : J → I}
    (h : c.Valid U) (hf : Tendsto f V.f U.f) : (c.reindex f).Valid V where
  mass_le := h.mass_le.imp fun _ => hf.eventually
  cut_le := h.cut_le.imp fun _ => hf.eventually

end Capsule

end OAI.NumberTheory.Langlands.LatticeModifications
