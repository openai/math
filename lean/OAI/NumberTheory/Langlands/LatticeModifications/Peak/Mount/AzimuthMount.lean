module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Azimuth
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Saddle
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-! Aperture coordinates of a saddle. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mount
open Lab Wall Supply PIT

variable {R : Roster} {S : Shape R} {F G J : Face} (m : Mount S F)

def arm (hx : G → ℚ) := m.Q.hor (m.inlet G (qr hx))

lemma Good.arm_nn {m : Mount S F} (g : m.Good)
    {x : G → ℝ} (hx : 0 ≤ x) : m.Q.cone.NN (m.Q.hor (m.inlet G x)) :=
  g.healthy.nn.mpr (g.healthy.hor_silver (m.inlet_nonneg hx))

def compass (hx : G → ℚ) (hy : J → ℚ) (sat : ℚ) : Azimuth m.Q.ι where
  E := m.Q.hor m.xi
  V := m.Q.hor (Sum.elim (fun _ => 0) (fun _ => 1))
  H := (1/2 : ℝ) • (m.arm hx + m.arm hy)
  sat := sat

lemma wing (hx : G → ℚ) (hy : J → ℚ) (a t r : ℚ) :
    qr (m.tag ((t • G.extendTo F hx + r • J.extendTo F hy, a), 0)) =
      (a:ℝ) • m.Q.hor m.xi + (t:ℝ) • m.arm hx + (r:ℝ) • m.arm hy := by
  let H := m.nominal (0,(1:ℚ))
  have e : qr H = m.xi := by simpa [xi,H] using (m.nominal_qr 0 1).symm
  rw [m.tag_zero,← m.Q.hor_qr,arm,arm,m.inlet_qr,m.inlet_qr,← e]
  have w : m.nominal (t • G.extendTo F hx + r • J.extendTo F hy,a) =
      a • H + t • m.inlet G hx + r • m.inlet J hy := by
    change _ = a • m.nominal (0,(1:ℚ)) + t • m.nominal (G.extendTo F hx,0) +
      r • m.nominal (J.extendTo F hy,0)
    simp only [← map_smul m.nominal, ← map_add m.nominal]
    exact congrArg m.nominal (Prod.ext (by simp) (by simp))
  rw [w]
  simp only [← map_smul m.Q.hor, ← map_add m.Q.hor]
  refine congrArg m.Q.hor (funext fun i => ?_)
  simp

variable {m} {X : Counter S G} {Y : Counter S J}
  {hx : G → ℚ} {hy : J → ℚ} {C : ℚ} {s : Saddle m X Y}

lemma pair (g : s.Good hx hy C) (sat : ℚ) :
    (m.compass hx hy sat).Pair m.Q.cone (2*C) (m.arm hx) (m.arm hy) where
  mid := rfl
  left := g.mount.arm_nn (fun i => Rat.cast_nonneg.mpr (g.pos_x i).le)
  right := g.mount.arm_nn (fun i => Rat.cast_nonneg.mpr (g.pos_y i).le)
  vert := g.mount.healthy.nn.mpr (g.mount.healthy.hor_silver (by rintro (_|_); exact le_rfl; exact zero_le_one))
  overhead := by
    simp only [compass,arm,m.inlet_qr]
    rw [smul_smul,show 2*(C:ℝ)*(1/2) = C by ring,← map_add,← map_smul,← map_sub]
    refine congrArg m.Q.hor (funext ?_)
    rintro (i | i)
    · change 0 - 1 * (m.overhead i:ℝ) = _
      rw [g.overhead]
      simp [inlet_inl,mul_add]
      rfl
    · simp [inlet_inr]
      rfl

private lemma Good.arm_le (g : m.Good)
    {x y : G → ℝ} (h : x ≤ y) :
    m.Q.cone.Le (m.Q.hor (m.inlet G x)) (m.Q.hor (m.inlet G y)) := by
  have n := g.arm_nn (sub_nonneg.mpr h)
  rw [map_sub,map_sub] at n
  exact n

lemma wing_fit (g : s.Good hx hy C) (sat : ℚ) {μ : ℝ} (hm : 0 ≤ μ)
    {x : G → ℝ} (h : ∀ i, |x i| ≤ μ * hx i) :
    m.Q.cone.Fits (m.Q.hor (m.inlet G x))
      ((2*μ) • (m.compass hx hy sat).H) := by
  have p := pair g sat
  rw [p.mid,smul_smul,show 2*μ*(1/2) = μ by ring,smul_add]
  have n := (p.right.smul hm).fits_zero
  suffices t : m.Q.cone.Fits (m.Q.hor (m.inlet G x)) (μ • m.arm hx) from
    by simpa only [add_zero] using t.add n
  rw [arm,← map_smul,← map_smul]
  refine ⟨g.mount.arm_le (fun i => (le_abs_self _).trans (h i)), ?_⟩
  rw [← map_neg, ← map_neg]
  exact g.mount.arm_le (fun i => (neg_le_abs _).trans (h i))

lemma cert (g : s.Good hx hy C) (sat : ℚ)
    {d : ℕ} {μ : ℝ} (hm : 0 ≤ μ) (h : m.Monic d hx μ)
    {W : Venue m.Q.cone}
    (zero : ∀ a, m.Q.desk.ZeroOn [m.Q.desk.top] a → ∀ X,
      Euler.diff a (W.P.χ X) = 0) :
    Climb.Cert (m.compass hx hy sat).path W d (2*C) (2*μ) := by
  obtain ⟨I,s,r,x,n,b,z⟩ := h
  refine ⟨I,s,r,fun i => m.Q.hor (m.inlet G (x i)),n,fun i hi => ?_,?_⟩
  · rw [Azimuth.hor]
    exact wing_fit g sat hm (b i hi)
  · rw [(pair g sat).ξ]
    exact zero _ z

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mount
