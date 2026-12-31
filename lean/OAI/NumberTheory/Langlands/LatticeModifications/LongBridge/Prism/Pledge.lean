module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.Average
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Error
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Complete
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Fence

/-! The cell pledge and regional payment. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter Pane
open scoped ENNReal Topology
variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

namespace Prism

/-- Sends the main lattice and, up to picker errors, sends leaf zero. -/
structure Pledge (p q : Prism A d) (c : Clock) (s : Scope μ Ω) (j : ℚ)
    (f : Mor p.X q.X) : Prop where
  base : f.push p.m ≤ q.m
  cell : ∀ k, Covers s k
    (fun t => f.push (p.leaf c j (s.mask k t) t.1 0))
    (fun t => q.leaf c j (s.mask k t) t.1 0)

variable {p q : Prism A d} {c : Clock} {s : Scope μ Ω} {j : ℚ} {f : Mor p.X q.X}

lemma Fenced.lens (h : p.Fenced μ j) : Lens p.M p.L μ :=
  let ⟨_,_,k⟩ := h.law
  k.toLens

lemma Fenced.leaf_sup (h : p.Fenced μ j) {n X}
    (hi : 0 ≤ c.ask j n X) (ht : 0 ≤ c.t n) (a b) :
    p.leaf c j (a ⊔ b) n X = p.leaf c j a n X ⊓ p.leaf c j b n X := by
  unfold leaf edge
  rw [h.lens.join hi ht, Dial.get_inf]

variable [g.U.CI]

lemma Fenced.leaf_null (h : p.Fenced μ j) {n X}
    (hi : c.ask j n X ∈ Set.Ioo 0 (j : ℝ)) (ht : 0 ≤ c.t n) {a} (z : μ a = 0) :
    p.leaf c j a n X = p.m := by
  obtain ⟨b,o,k⟩ := h.law
  unfold leaf edge m
  rw [(k.fence a).null ⟨hi.1.le,hi.2.le.trans o.2⟩ ht z]

lemma Pledge.payment (hp : p.Fenced μ j) (hq : q.Fenced μ j)
    (hc : c.Valid) (pos : 0 < j) (h : Pledge p q c s j f)
    {a} (le : a ≤ Ω) :
    Tendsto (fun t : s.R.T => error (f.push (p.leaf c j a t.1 0))
      (q.leaf c j a t.1 0)) s.R.U.f (𝓝 0) := by
  refine s.piece_price_zero (fun t b => error (f.push (p.leaf c j b t.1 0))
    (q.leaf c j b t.1 0)) h.cell ?_ le
  filter_upwards [s.season.eventually hc.pos_t, s.season.eventually (hc.inside pos 0)]
    with t ht hi
  constructor
  · intro b z
    rw [hp.leaf_null hi ht.le z, hq.leaf_null hi ht.le z, error_zero]
    exact h.base
  · intro b b'
    rw [hp.leaf_sup hi.1.le ht.le, hq.leaf_sup hi.1.le ht.le]
    exact (error_inf ..).trans (add_le_add
      (error_mono (f.push_mono inf_le_left) le_rfl)
      (error_mono (f.push_mono inf_le_right) le_rfl))

end Prism
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
