module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Meromorphic

/-!
# Meromorphic calibration: landing the return disks

Assembly of the analytic input to Leakage (`AnalyticData`) from
the geometric input (`Ports`). See `DiskCalibration`.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)
open Curves
open Meromorphic (Point Core)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L}
variable {H J : ℝ}

lemma RadiusOK.le_one {a : ℝ} (h : RadiusOK H a) (hH : 4 ≤ H) : a ≤ 1 :=
  h.upper.trans (Real.exp_le_one_iff.mpr (by linarith))

lemma RadiusOK.dist {a : ℝ} (h : RadiusOK H a) (x : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    dist (x + z * a) x = a := by
  rw [add_comm x, dist_add_self_left, norm_mul, hz, Complex.norm_of_nonneg h.pos.le, one_mul]

lemma landing {a : ℝ} (h : RadiusOK H a) {t x : ℂ} (ht : dist t x ≤ exp (-3 * H) / 4) :
    ∃ z : ℂ, ‖z‖ ≤ exp (-H) ∧ t = x + z * a := by
  refine ⟨(t - x) / a, ?_, ?_⟩
  · rw [norm_div, ← dist_eq_norm, Complex.norm_of_nonneg h.pos.le, div_le_iff₀ h.pos]
    calc
      _ ≤ exp (-H) * (radius H / 2) := by
        rw [show -3 * H = -H + -2*H by ring, Real.exp_add] at ht
        unfold radius
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h.1 (Real.exp_pos _).le
  · rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne')]
    abel

variable {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}

namespace Chart

variable {i : ι} {K : ℝ} {p q r : Point A (V i)} {band : Band (V i)}
    {a b B : ℝ} {D : ℕ} (c : Chart H K p q band a b B D)

section

variable {m : Mask V} {u : ℂ → ℂ} {l : ℂ → Point A (V i)} {s : ℂ}
    (leg : Leg i H K p r s m u l)
include leg

lemma disk_norm {t : ℂ} (ht : t ∈ closedBall (0:ℂ) 1) :
    ‖c.psi (u t) (l t)‖ ≤ 1 / 2 :=
  c.norm_psi (leg.away t ht) _ (leg.coord t ht) (leg.core t ht)

lemma disk_calm : Calm (fun t => c.psi (u t) (l t)) where
  analytic t ht := c.analytic_psi (leg.analytic t ht) (leg.coord t ht) (leg.flat t ht)
    (leg.away t ht)
  norm_le _ ht := (c.disk_norm leg (mem_closedBall_zero_iff.mpr ht)).trans (by norm_num)

lemma disk_band (hr : Meromorphic.Band p r ≤ band) (t : Circle) :
    InRow band (c.psi (u t) (l t)) := by
  have ht : (t : ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  exact c.psi_band ((band_le rfl (range_following leg.toFollowing ht)).trans hr)

lemma disk_good (t : Circle) (ht : t ∈ m.good) :
    ∃ (z : ℂ) (d : Fin D → ℂ), ‖z‖ ≤ exp (-H) ∧ (∀ j, ‖d j‖ ≤ 1) ∧
      c.psi (u t) (l t) = (m.perm t i).pmat ℂ * (c.g z + ribbon (V i) d) := by
  have away := leg.away t (by simp)
  have close := leg.close t ht
  have near : dist (u t) p.z ≤ 1 := by
    have : exp (-3 * H) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [c.height])
    linarith only [close, this]
  obtain ⟨z, hz, eq⟩ := landing c.aOK close
  refine ⟨z, c.corr (u t), hz, c.corr_one away near, ?_⟩
  rw [leg.exit t ht, c.psi_shift, c.psi_source away eq]

end

lemma source {menu : Finset (Mask V)} (h : ready i H K p p a menu) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.g z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ f, Return i band H c.g c.F false z m f := by
  have dist_eq := c.aOK.dist p.z hz
  obtain ⟨m, hm, u, l, leg⟩ := h.2 _ dist_eq
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  have away := leg.away _ h0
  have near : dist (u 0) p.z ≤ 1 := by
    rw [leg.center, dist_eq]
    exact c.aOK.le_one c.height
  have eq : c.psi (u 0) (l 0) = c.g z + ribbon (V i) (c.corr (u 0)) := by
    rw [leg.start, c.psi_source away leg.center]
  constructor
  · rw [eq_sub_iff_add_eq.mpr eq.symm]
    exact (norm_sub_le ..).trans ((add_le_add
      (c.disk_norm leg h0) (c.ribbon_half away near)).trans (by norm_num))
  · exact ⟨m, hm, _, c.disk_calm leg,
      fun _ => ⟨_, c.corr_one away near, eq⟩, by simp, c.disk_band leg c.xBand, c.disk_good leg⟩

lemma target {menu : Finset (Mask V)} (h : ready i H K p q b menu) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.F z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ f, Return i band H c.g c.F true z m f := by
  have dist_eq := c.bOK.dist q.z hz
  obtain ⟨m, hm, u, l, leg⟩ := h.2 _ dist_eq
  have away := leg.away 0 (by simp)
  have near : dist (u 0) q.z ≤ 1 := by
    rw [leg.center, dist_eq]
    exact c.bOK.le_one c.height
  have eq : c.F z = c.cut (u 0) • c.psi (u 0) (l 0) := by
    rw [leg.start, c.cut_psi away leg.center]
  constructor
  · rw [eq, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (c.cut_one near)).trans
      ((c.disk_calm leg).norm_le 0 (by simp))
  · exact ⟨m, hm, _, c.disk_calm leg, by simp, fun _ => ⟨_, c.cut_one near, eq⟩,
      c.disk_band leg c.yBand, c.disk_good leg⟩

lemma sheet {menu : Bool → Finset (Mask V)}
    (x : ready i H K p p a (menu false)) (y : ready i H K p q b (menu true))
    {η : ℝ} (cost : B + 1313*H*D + 1 ≤ 10000 * η / w.temp i) :
    Sheet V i D band η H menu (Meromorphic.exactTransport p q D) c.g c.F where
  source_calm := ⟨c.analytic_g, analytic_disk_bound c.analytic_g fun z h => (c.source x z h).1⟩
  target_calm := ⟨c.analytic_F, analytic_disk_bound c.analytic_F fun z h => (c.target y z h).1⟩
  band z _ := c.g_band z
  returns := by
    rintro (_|_) z hz
    · exact (c.source x z hz).2
    · exact (c.target y z hz).2
  target_jet := ⟨_, fun j => (c.norm_diag j).trans (Real.exp_le_exp.mpr cost), c.diag_jet⟩

end Chart

lemma cost (B : ℝ) {η : ℝ} {D : ι → ℕ}
    (hη : 0 < η) (hD : ∀ᶠ i in w.U, w.temp i * D i * H ≤ 4 * η) :
    ∀ᶠ i in w.U, B + 1313*H*D i + 1 ≤ 10000 * η / w.temp i := by
  have temp : Tendsto w.temp w.U (𝓝 0) :=
    squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim
  have h := temp.const_mul (B+1)
  rw [mul_zero] at h
  filter_upwards [hD, h.eventually (ge_mem_nhds hη)] with i hi hi'
  rw [le_div_iff₀ (w.temp_pos i)]
  change (B+1) * w.temp i ≤ η at hi'
  linarith

lemma analyticData_of_eventually {η : ℝ} {D : ι → ℕ} {band : ∀ i, Band (V i)}
    {menu : Bool → Finset (Mask V)} {target : ∀ i, ModeMat (V i) (D i)}
    (h : ∀ᶠ i in w.U, ∃ g F, Sheet V i (D i) (band i) η H menu (target i) g F) :
    Nonempty (AnalyticData V D band η H menu target) := by
  obtain ⟨s, hs, h⟩ := eventually_iff_exists_mem.mp h
  choose! g F spec using h
  exact ⟨g, F, eventually_of_mem hs spec⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open DiskCharts

theorem DiskCalibration.of_estimates (sheetTransport : Meromorphic.TransportEstimates.{0}) : DiskCalibration where
  deck hA H _ _ _ _ _ ports := by
    obtain ⟨menu, ok, K, geom⟩ := geometry ports
    refine ⟨menu, ok, ?_⟩
    intro D band η p q hb hη hD dp dq
    have h := ports.height
    obtain ⟨B, hB, bounds⟩ := sheetTransport.bounds hA (H+1) K (by linarith)
    apply analyticData_of_eventually
    filter_upwards [geom p q band dp dq hb, cost B hη hD] with i hi limit
    obtain ⟨a, b, setup, x, y⟩ := hi
    have c : Chart _ K (p i) (q i) (band i) a b B (D i) :=
      ⟨setup, sheetTransport.laws hA, hB, bounds _⟩
    exact ⟨_, _, c.sheet x y limit⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
