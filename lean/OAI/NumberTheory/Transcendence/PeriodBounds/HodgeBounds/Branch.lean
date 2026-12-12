module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.EmbeddingPackets
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-!
# Packets and return on an affine chart

*Arithmetic estimates*, setup for §§5 and 10 (cf. also the packets in H,
where algebraic data needn't be over one Hall, and the images needn't
all converge to a single point).

See `Leaf` for comparison with prior work.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open MarkedSystems OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter
open scoped _root_.Topology

/-- Base data at a single scale. In `leaf.Has`, restrict the automorphism
to the data field to test membership in a packet. -/
structure Branch (H : Hall) (I : Type) where
  leaf : Leaf I
  le : H.E ≤ leaf.D
  pt : H.Pt
  mem (x : H.A) : pt x ∈ leaf.D
  fixes ⦃i σ⦄ (h : leaf.Has i σ) (x : H.E) : σ x = x

variable {H J : Hall} {I ι : Type} {u : Ultrafilter ι}

namespace Branch
variable (B : Branch H I)

def returnPt {i : I} {σ : ℂ ≃+* ℂ} (h : B.leaf.Has i σ) : H.Pt :=
  ⟨σ.toRingHom.comp B.pt.toRingHom, fun x => by
    rw [RingHom.comp_apply, Sol.coe_toRingHom, B.pt.commutes]
    exact B.fixes h x⟩

@[simp] theorem returnPt_apply {i σ} (h : B.leaf.Has i σ) (x : H.A) :
    B.returnPt h x = σ (B.pt x) := rfl

def map (f : Hom H J) : Branch J I where
  leaf := B.leaf
  le := f.le.trans B.le
  pt := f.pt B.pt
  mem _ := B.mem _
  fixes _ _ h x := B.fixes h (IntermediateField.inclusion f.le x)

@[simp] theorem map_leaf (f : Hom H J) : (B.map f).leaf = B.leaf := rfl
@[simp] theorem map_pt (f : Hom H J) : (B.map f).pt = f.pt B.pt := rfl
theorem returnPt_map (f : Hom H J) {i σ} (h : B.leaf.Has i σ) :
    (B.map f).returnPt (i := i) (σ := σ) h = f.pt (B.returnPt h) := rfl

/-- Uniform convergence to anchor, along ultrafilter. -/
def Returns (u : Ultrafilter ι) (b : ι → Branch H I) : Prop :=
  ∀ V ∈ 𝓝 H.a, ∀ᶠ n in u, ∀ i σ (h : (b n).leaf.Has i σ), (b n).returnPt h ∈ V

theorem Returns.map {b : ι → Branch H I} (h : Returns u b)
    {f : Hom H J} (hf : f.Anchored) : Returns u (fun n => (b n).map f) := by
  intro V hV
  have := f.pt.continuous.continuousAt (x := H.a)
  rw [ContinuousAt, hf] at this
  exact h _ (this hV)

end Branch

/-- Packet return plus height condition, allowing constant factors, imposed
on all affine coordinates. Compare (M1), (K1). Tangential-cusp conditions
etc. not included. We have not bounded `α` here since that will be a
separate part of the setup. -/
structure BranchHeight (k : LogScale u) (b : ι → Branch H I) (α : ℝ) : Prop where
  returns : Branch.Returns u b
  log : (fun n => Real.log (k.height n)) =O[↑u] (fun n => (k.height n)^α * (b n).leaf.δ)
  cost (x : H.A) :
    (fun n => Arith.height ((b n).pt x)) =O[↑u] (fun n => (k.height n)^α * (b n).leaf.δ)

theorem BranchHeight.map {k : LogScale u} {b : ι → Branch H I} {α : ℝ} (h : BranchHeight k b α)
    {f : Hom H J} (hf : f.Anchored) :
    BranchHeight k (fun n => (b n).map f) α where
  returns := h.returns.map hf
  log := h.log
  cost _ := h.cost _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
