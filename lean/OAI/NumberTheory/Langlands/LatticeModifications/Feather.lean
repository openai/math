module

public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLow
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mount.Ramp

/-!
# Peak chamber palette

Width pigment of a face at a spire. Linear painting into
horizontal and reserve coordinates. This splits geometry input
(`rent`) from additional chamber conditions.

* `Good` needs an overhead. This allows healthy pricing on Wing.
* `Fit` for prescribed rulers gives a good overhead and pays for
  monic drop coefficients.

No disjointness of faces needed here.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Wall PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Filter _root_.Topology Peak
open ClockData ClockData.PeakWidth

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
variable {p : Nat.Primes} {l : S.Scope p} {s : Spire l}

namespace Spire

variable {x y : S.clock.Jump → ℝ}

lemma band.add (h : s.band x) (g : s.band y) : s.band (x+y) := by
  unfold Spire.band at *
  rw [map_add]
  exact h.add g

lemma band.smul (h : s.band x) {t : ℝ} (ht : 0 < t) : s.band (t • x) := by
  unfold Spire.band at *
  rw [map_smul]
  exact h.smul ht

lemma band.eventually (h : s.band x) : ∀ᶠ y in 𝓝 x, s.band y := by
  unfold Spire.band at *
  have c : Continuous (fun y : S.clock.Jump → ℝ =>
      S.clock.span y ∘ (s.q.arr false).panelEquiv) :=
    continuous_pi fun i => (continuous_apply ((s.q.arr false).panelEquiv i)).comp
      (S.clock.span (R := ℝ)).continuous_of_finiteDimensional
  exact c.continuousAt.eventually h.eventually

end Spire

namespace PeakRent

variable {r : PeakRent s} {z w : S.clock.PeakWidth}

lemma Wide.add (h : r.Wide z) (g : r.Wide w) : r.Wide (z+w) where
  pos := by rw [map_add]; exact add_pos h.pos g.pos
  x := by rw [map_add, map_add, mul_add]; exact add_lt_add h.x g.x
  y := by rw [map_add, map_add, mul_add]; exact add_lt_add h.y g.y
  band := by
    rw [map_add, map_add, add_smul, add_sub_add_comm]
    exact h.band.add g.band

lemma Wide.smul (h : r.Wide z) {t : ℝ} (ht : 0 < t) : r.Wide (t • z) where
  pos := by rw [map_smul]; exact mul_pos ht h.pos
  x := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm r.k]
    exact mul_lt_mul_of_pos_left h.x ht
  y := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm r.k]
    exact mul_lt_mul_of_pos_left h.y ht
  band := by
    rw [map_smul, map_smul, smul_eq_mul, mul_smul, ← smul_sub]
    exact h.band.smul ht

/-- Adding a horizontal width, e.g. via road. -/
lemma Wide.add_flat (h : r.Wide z) (hr : 0 ≤ r.k)
    (hj : ap w = 0) (hx : 0 ≤ mx w) (hy : 0 ≤ my w)
    (hb : total w = 0 ∨ s.band (total w)) : r.Wide (z+w) where
  pos := by rw [map_add, hj, add_zero]; exact h.pos
  x := by
    rw [map_add, hj, add_zero, map_add, mul_add]
    exact h.x.trans_le (le_add_of_nonneg_right (mul_nonneg hr hx))
  y := by
    rw [map_add, hj, add_zero, map_add, mul_add]
    exact h.y.trans_le (le_add_of_nonneg_right (mul_nonneg hr hy))
  band := by
    rw [map_add, map_add, hj, add_zero, add_sub_right_comm]
    rcases hb with e|hw
    · rw [e,add_zero]; exact h.band
    · exact h.band.add hw

lemma Wide.eventually (h : r.Wide z) : ∀ᶠ w in 𝓝 z, r.Wide w := by
  have ha : Continuous (ap (c := S.clock)) := ap.continuous_of_finiteDimensional
  have ht : Continuous (fun w => total w - ap w • r.v) :=
    total.continuous_of_finiteDimensional.sub (ha.smul continuous_const)
  have hx : Continuous (fun w : S.clock.PeakWidth => r.k * mx w) :=
    continuous_const.mul mx.continuous_of_finiteDimensional
  have hy : Continuous (fun w : S.clock.PeakWidth => r.k * my w) :=
    continuous_const.mul my.continuous_of_finiteDimensional
  filter_upwards [
    ha.continuousAt.eventually (lt_mem_nhds h.pos),
    (isOpen_lt ha hx).mem_nhds h.x,
    (isOpen_lt ha hy).mem_nhds h.y,
    ht.continuousAt.eventually h.band.eventually
  ] with _ p x y b
  exact ⟨p,x,y,b⟩

end PeakRent

structure Feather (_s : Spire l) (F : Face) where
  horiz : (F → ℝ) →ₗ[ℝ] (S.clock.Jump → ℝ)
  x : (F → ℝ) →ₗ[ℝ] ℝ
  y : (F → ℝ) →ₗ[ℝ] ℝ

namespace Feather

variable {F G J : Face} (f : Feather s F)

def paint : ((F → ℝ) × ℝ) →ₗ[ℝ] S.clock.PeakWidth :=
  assemble (f.horiz.comp (LinearMap.fst ..)) (LinearMap.snd ..)
    (f.x.comp (LinearMap.fst ..)) (f.y.comp (LinearMap.fst ..))

lemma paint_apply (v) :
    f.paint v = PeakWidth.mk (f.horiz v.1) v.2 (f.x v.1) (f.y v.1) := rfl

@[simp] lemma paint_total (v) : total (f.paint v) = f.horiz v.1 := total_mk ..
@[simp] lemma paint_ap (v) : ap (f.paint v) = v.2 := ap_mk ..
@[simp] lemma paint_mx (v) : mx (f.paint v) = f.x v.1 := mx_mk ..
@[simp] lemma paint_my (v) : my (f.paint v) = f.y v.1 := my_mk ..

/-- Painting the panels of a subface. -/
def cover (G : Face) : (G → ℝ) →ₗ[ℝ] (S.clock.Panel → ℝ) :=
  S.clock.span.comp (f.horiz.comp (G.extendTo F))

structure Good (r : PeakRent s) (d : F → ℚ) : Prop where
  horiz {v} : 0 ≤ v → f.horiz v = 0 ∨ s.band (f.horiz v)
  x {v} : 0 ≤ v → 0 ≤ f.x v
  y {v} : 0 ≤ v → 0 ≤ f.y v
  overhead : 0 ≤ d
  clear : r.Wide (f.paint (qr d,1))

def overhead (F : Face) (hx : G → ℚ) (hy : J → ℚ) (C : ℚ) : F → ℚ :=
  C • (G.extendTo F hx + J.extendTo F hy)

structure Fit (r : PeakRent s) (hx : G → ℚ) (hy : J → ℚ) (C : ℚ) (μ : ℝ) : Prop where
  left : G ⊆ F
  right : J ⊆ F
  union : ∀ i ∈ F, i ∈ G ∨ i ∈ J
  pos_x : ∀ i, 0 < hx i
  pos_y : ∀ i, 0 < hy i
  pos : 0 < C
  μ_pos : 0 < μ
  good : f.Good r (overhead F hx hy C)
  aligned : f.cover G (qr hx) = f.cover J (qr hy)
  panel (i) : ∃ u, f.cover G u = Pi.single i 1 ∧ ∀ a, |u a| ≤ s.w i * (μ * hx a)

/-- Nominal expansion of a Wing. -/
def spread (d : F → ℚ) : (Wing F → ℝ) →ₗ[ℝ] ((F → ℝ) × ℝ) :=
  let j := LinearMap.proj (R := ℝ) (φ := fun _ : Wing F => ℝ) (.inr ())
  let h : (Wing F → ℝ) →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun i => LinearMap.proj (.inl i)
  (h + j.smulRight (qr d)).prod j

def pigment (d : F → ℚ) : (Wing F → ℝ) →ₗ[ℝ] S.clock.PeakWidth :=
  f.paint.comp (spread d)

lemma spread_apply (d : F → ℚ) (w) :
    spread d w = ((fun i => w (.inl i)) + w (.inr ()) • qr d, w (.inr ())) := rfl

section
variable {R : Roster} {T : Shape R} (m : Mount T F)

lemma spread_mount (w) : spread m.overhead w = m.nominal.symm w := rfl

lemma pigment_nominal (v) :
    f.pigment m.overhead (m.nominal v) = f.paint v := by
  rw [pigment,LinearMap.comp_apply,spread_mount,LinearEquiv.symm_apply_apply]

lemma pigment_inlet (v) :
    f.pigment m.overhead (m.inlet G v) = f.paint (G.extendTo F v,0) :=
  pigment_nominal f m _

end

lemma pigment_expand (d : F → ℚ) (w) :
    f.pigment d w =
    f.paint ((fun i => w (.inl i)),0) + w (.inr ()) • f.paint (qr d,1) := by
  rw [pigment,LinearMap.comp_apply,← map_smul, ← map_add]
  congr 1
  exact Prod.ext rfl (by simp [spread_apply])

variable {f} {r : PeakRent s} {d : F → ℚ}

lemma Good.wide (h : f.Good r d) (hr : 0 ≤ r.k)
    {w : Wing F → ℝ} (hw : 0 ≤ w) (hp : 0 < w (.inr ())) :
    r.Wide (f.pigment d w) := by
  rw [pigment_expand,add_comm]
  refine (h.clear.smul hp).add_flat hr (by simp) ?_ ?_ ?_
  · rw [paint_mx]; exact h.x fun _ => hw _
  · rw [paint_my]; exact h.y fun _ => hw _
  · rw [paint_total]; exact h.horiz fun _ => hw _

end Feather

end OAI.NumberTheory.Langlands.LatticeModifications
