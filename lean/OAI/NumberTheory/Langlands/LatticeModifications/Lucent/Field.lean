module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Transport
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Smooth
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Extremal propagation with a family of tangent measures.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology RankMetric

open Crystal MeasureTheory

variable {ι : Type} [Fintype ι] {α : Type*} [Lattice α] [Ranked α] [OrderBot α]
  {K : Set (ι → ℝ)} {D : (ι → ℝ) → ℝ → α}
  {z : ι → ℝ} {b c : ℝ}

def Solid (D : (ι → ℝ) → ℝ → α) (z : ι → ℝ) (b : ℝ) :=
  ∀ t > 0, gap (D (t • z) (t*b)) ⊥ = t * gap (D z b) ⊥

/-- Tangent measures, with cost and translation inequalities. -/
structure Mosaic (K : Set (ι → ℝ)) (D : (ι → ℝ) → ℝ → α) where
  μ {z : ι → ℝ} {b : ℝ} (p : Center K D z b) : Measure (ι → ℝ)
  fin {z : ι → ℝ} {b : ℝ} (p : Center K D z b) : IsFiniteMeasure (μ p)
  mass {z : ι → ℝ} {b : ℝ} (p : Center K D z b) :
    HasDerivAt (fun h => gap (D z h) ⊥) ((μ p).real univ) b
  supp {z : ι → ℝ} {b : ℝ} (p : Center K D z b) : ∀ᵐ x ∂(μ p), x ∈ domain z b
  step {z : ι → ℝ} {b B : ℝ} (p : Center K D z b) (p' : Center K D z B) :
    b < B → Moves z (B-b) (μ p) (μ p')
  foot {z : ι → ℝ} {b : ℝ} (p : Center K D z b) :
    Solid D z b → ∀ y ∈ K, Foot (μ p) y (fun h => gap (D y h) ⊥)

attribute [instance] Mosaic.fin

namespace Mosaic

variable (m : Mosaic K D) (k : GoodCone K)

include k in
lemma uniform (hc : 0 ≤ c)
    (cen : ∀ b > 0, Center K D z b)
    (eqn : ∀ h, gap (D z h) ⊥ = c * simplexCall z h)
    (p : Center K D z b) :
    m.μ p = ENNReal.ofReal c • volume.restrict (simplex z b) := by
  have ht {B} (p' : Center K D z B) :
      (m.μ p').real univ = c * simplexVol z B := by
    apply (m.mass p').unique
    simp only [eqn]
    exact (call_deriv z p'.pos).const_mul c
  apply uniform_of_moves (k.pos p.depth) p.pos hc (ht p) (m.supp p)
  intro B h
  have p' := cen B (p.pos.trans h)
  exact ⟨m.μ p', m.fin p', ht p', m.step p p' h⟩

variable [Lowers α] (q : Outline K D)
include m k q

lemma touch (hc : 0 ≤ c) (s : SoftCap K D c) (hz : z ∈ K)
    (exactly : ∀ h > 0, gap (D z h) ⊥ = c * simplexCall z h) : Clear K D c := by
  have eqn (h) : gap (D z h) ⊥ = c * simplexCall z h := by
    rcases le_or_gt h 0 with hh|hh
    · rw [q.free hz hh, gap_self, call_free z hh, mul_zero]
    · exact exactly h hh
  have cen (b) (hb : 0 < b) := center_touch k q s hz hb (eqn b)
  intro y hy t
  apply (cap_le s q.toDeclines hy t).antisymm
  refine uniform_foot (P := fun h => gap (D y h) ⊥) (z := z) (k.pos hy)
    (fun _ => gap_nonneg ..) hc ?_ t
  intro b hb
  rw [← m.uniform k hc cen eqn (cen b hb)]
  exact m.foot _ (fun _ => radial_cost_touch k q s hz b (eqn b)) y hy

lemma recession (hc : 0 ≤ c) (s : SoftCap K D c)
    (radial : ∀ z ∈ K, ∀ b > 0, Solid D z b) :
    ∃ a, 0 ≤ a ∧ SoftCap K D a ∧ ∀ z ∈ K,
      Tendsto (fun t => gap (D z t) ⊥ / simplexCall z t) atTop (𝓝 a) := by
  let f (p : regularSet K D) :=
    (m.μ p.property.1).real univ / simplexVol p.val.1 p.val.2
  let S := insert 0 (range f)
  have eqn (p : regularSet K D) (u) :
      f p ≤ u ↔ TailLE (D p.val.1 p.val.2) ⊥ (u * simplexVol p.val.1 p.val.2) := by
    rw [tail_deriv q.toDeclines p.property.1.depth (m.mass p.property.1)]
    exact div_le_iff₀ (simplexVol_pos (k.pos p.property.1.depth) p.property.1.pos)
  have bd : BddAbove S := by
    use c
    rintro _ (rfl|⟨p,rfl⟩)
    · exact hc
    · exact (eqn p c).mpr (s _ p.property.1.depth _)
  have mem : 0 ∈ S := mem_insert ..
  have soft : SoftCap K D (sSup S) :=
    soft_of_regular k q fun p hp => (eqn ⟨p,hp⟩ _).mp (le_csSup bd (Or.inr ⟨_,rfl⟩))
  refine ⟨_, le_csSup bd mem, soft, ?_⟩
  intro y hy
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨u,hu,lt⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_, mem⟩) hr
    rcases hu with rfl|⟨⟨⟨z,b⟩,p,h⟩,rfl⟩
    · exact Eventually.of_forall fun _ => lt.trans_le
        (div_nonneg (gap_nonneg ..) (call_nonneg (k.pos hy) _))
    refine eventually_lt_pressure (P := fun t => gap (D y t) ⊥) (k.pos p.depth)
      p.pos (m.supp p) (k.pos hy) (fun _ => gap_nonneg ..) ?_ lt
    intro w
    obtain ⟨B,hB,p'⟩ := h (max b (b+w))
    obtain ⟨bb,bw⟩ := max_lt_iff.mp hB
    refine ⟨m.μ p', m.fin _, ?_, m.foot p' (radial _ p'.depth _ p'.pos) y hy⟩
    exact fun l hl => m.step p p' bb l
      (simplex_mono z (show w ≤ B-b by linarith) hl)
  · intro r hr
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact ((div_le_iff₀ (call_pos (k.pos hy) ht)).mpr (cap_le soft q.toDeclines hy t)).trans_lt hr

end Mosaic


omit [Fintype ι] in
private lemma fork [Lowers α] (q : Outline K D) {y y'} (hz : z ∈ K)
    (hy : y ∈ K) (hy' : y' ∈ K) (b h h' : ℝ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (he : u+v = 1) :
    gap (D (u • z + v • y) (u*b + v*h) ⊔ D (u • z + v • y') (u*b + v*h')) ⊥ ≤
      u * gap (D z b) ⊥ + v * gap (D y h ⊔ D y' h') ⊥ := by
  let X := (q.toDeclines.beam hz).fee b
  let Y := ((q.toDeclines.beam hy).fee h).join ((q.toDeclines.beam hy').fee h')
  have e (A : α)
      (H : ∀ t, A ≤ D z (b+v*t) ⊔ (D y (h-u*t) ⊔ D y' (h'-u*t))) :=
    X.chord Y A ⊥ hu hv (fun t => by
      rw [sup_bot_eq, neg_mul]
      exact H t)
  have hx0 : X 0 = D z b := congrArg _ (add_zero b)
  have hy0 : Y 0 = D y h ⊔ D y' h' :=
    congrArg₂ _ (congrArg _ (add_zero h)) (congrArg _ (add_zero h'))
  rw [← hx0, ← hy0, ← one_mul (gap (_ ⊔ _) _), ← he]
  refine e _ fun t => sup_le ?_ ?_
  · exact (q.balance hz hy _ _ hu.le hv.le he t).trans (sup_le_sup le_rfl le_sup_left)
  · exact (q.balance hz hy' _ _ hu.le hv.le he t).trans (sup_le_sup le_rfl le_sup_right)

/-- The elementary estimate leading to `Foot` at a smooth center. -/
lemma Solid.bound [Lowers α] (p : Solid D z b) (k : GoodCone K) (q : Outline K D)
    (hz : z ∈ K) {y} (hy : y ∈ K) (h : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    gap (D (z + t • y) (b+t*h)) (D z b) ≤ t * gap (D y h) ⊥ := by
  let a := 1-t
  have ha := sub_pos.mpr ht'
  have ha' : 0 < a⁻¹ := inv_pos.mpr ha
  let A := D (z + t • y) (b+t*h)
  let := Ranked.metricSpace α
  have g : gap (A ⊔ D z b) ⊥ ≤ gap (D z b) ⊥ + t * gap (D y h) ⊥ := by
    have f : Tendsto (fun r => z + t • r • z) (𝓝[>] (0:ℝ)) (𝓝 z) := by
      simpa using (show Continuous (fun r : ℝ => z + t • r • z) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    have mem := f.eventually (show ∀ᶠ x in 𝓝 z, x ∈ K from k.isOpen.mem_nhds hz)
    have lim := tends_depth (region k) q hz mem f (tendsto_const_nhds (x := b))
    apply le_of_tendsto (tends_gap ((tendsto_const_nhds (x := A)).sup_nhds lim) tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have m := k.smul_mem (show 0 < r from hr) hz
    have e := fork q (k.smul_mem ha' hz) hy m (a⁻¹*b) h 0
      (show 0 < a from ha) ht (sub_add_cancel _ _)
    rw [smul_inv_smul₀ ha.ne', mul_inv_cancel_left₀ ha.ne', mul_zero, add_zero, q.zero m,
      sup_bot_eq, p _ ha', mul_inv_cancel_left₀ ha.ne'] at e
    exact e
  change gap A (D z b) ≤ _
  simp only [gap_eq, sup_bot_eq] at g ⊢
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
