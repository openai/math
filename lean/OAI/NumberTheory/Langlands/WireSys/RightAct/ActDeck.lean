module

public import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
public import OAI.NumberTheory.Langlands.WireSys.Act
public import Mathlib.Topology.Algebra.Group.Basic
import OAI.NumberTheory.Langlands.Meter.ShiftReflect

/-!
# Extract a continuous deck character
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac


open Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C}
  {K G : Type*} [Group K] [TopologicalSpace K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G] {X : C}
  (a : S.RightAct K)

/-- The action transports the label by a specified shift.
The inverse is due to right actions on predicates. -/
def HasDeck (u : S.Label X G) (φ : K →ₜ* G) : Prop :=
  ∀ k, (a.act k).label u = u.shift (φ k)⁻¹

variable [S.Complete] [S.Independent]

theorem HasDeck.edge {a : S.RightAct K} {u : S.Label X G} {φ : K →ₜ* G} (h : a.HasDeck u φ) (k : K) :
    (a.act k).label u.edge = u.edge := by
  rw [Emb.label_edge, h k]
  exact u.cross_shift u _

omit [S.Complete] [S.Independent] in
/-- If all shifts exist, they are the inverse of a continuous homomorphism. -/
theorem exists_hasDeck_of_shifts (ha : a.IsContinuous)
    (u : S.Label X G) (hx : 0 < S.mass X)
    (h : ∀ k, ∃ g, u.shift g = (a.act k).label u) : ∃ φ, a.HasDeck u φ := by
  choose d hd using h
  have := mass_pos_iff.mp hx
  have hc : Continuous d := by
    refine continuous_iff_continuousAt.mpr fun k => u.tendsto_of_shift_cell fun s => ?_
    simp only [hd]
    exact (ha (u.cell s)).tendsto k
  have hm (k l) : d (k * l) = d l * d k := by
    apply u.shift_injective
    rw [hd, a.act_mul, Emb.comp_label, ← hd k, ← Meter.shift_shift, hd l]
    exact Meter.push_shift ..
  have ho : d 1 = 1 := by simpa using (hm 1 1).symm
  let φ : K →ₜ* G :=
    ⟨⟨⟨fun k => (d k)⁻¹, by simp [ho]⟩, fun k l => by simp [hm]⟩, hc.inv⟩
  refine ⟨φ, fun k => ?_⟩
  change _ = u.shift (d k)⁻¹⁻¹
  rw [inv_inv, hd]

theorem exists_hasDeck (ha : a.IsContinuous)
    (u : S.Label X G) (hx : 0 < S.mass X)
    (h : ∀ k, (a.act k).label u.edge = u.edge) : ∃ φ, a.HasDeck u φ := by
  refine a.exists_hasDeck_of_shifts ha u hx fun k => ?_
  have hu : S.Splits X u.edge u := rfl
  have hk := hu.emb (a.act k)
  rw [h] at hk
  exact hu.exists_shift hk hx

variable {a}

theorem HasDeck.cross_fixed_iff {Y : C} {u : S.Label X G} {v : S.Label Y G} {φ ψ : K →ₜ* G}
    (hu : a.HasDeck u φ) (hv : a.HasDeck v ψ) (hx : 0 < S.mass X) (hy : 0 < S.mass Y)
    (g : G) (k : K) :
    (a.act k).label ((u.shift g).cross v) = (u.shift g).cross v ↔ φ k * g = g * ψ k := by
  have sh : (a.act k).label (u.shift g) = ((a.act k).label u).shift g := Meter.push_shift ..
  rw [Emb.label_cross, sh, hu k, hv k]
  let r := φ k
  let s := ψ k
  have eq : r * g = g * s ↔ g * s⁻¹ = r⁻¹ * g := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  rw [eq]
  constructor
  · intro h
    obtain ⟨d, h₁, h₂⟩ := Meter.cross_unique hx hy h.symm
    have := mass_pos_iff.mp hx
    have := mass_pos_iff.mp hy
    rw [Meter.shift_shift, Meter.shift_shift, v.shift_injective h₂] at h₁
    exact u.shift_injective h₁
  · intro h
    rw [Meter.shift_shift, ← h, ← Meter.shift_shift]
    exact Meter.cross_shift ..

end OAI.NumberTheory.Langlands.WireSys.RightAct
