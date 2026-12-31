module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Lift
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Star.Bands
import OAI.AlgebraicGeometry.Langlands.Berk.BoxCurve
import OAI.AlgebraicGeometry.Langlands.FiniteSurj

/-!
# Star comparison via curve levels

-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open AlgebraicGeometry.Langlands

open Berk Set Filter Topology

variable {α ι K : Type} [Fintype ι] [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A : AffinoidAlg K} {s : Star K ι} {t : A}

omit [IsAlgClosed K] in
private lemma harmonic (u : ℝ) (v : ι → ℝ) :
    HarmOn (line K t ⁻¹' s.band s.t) (fun z => -s.interp u v (z t)) := by
  intro x hx
  apply HarmAt.neg
  let w (i : ι) (z : A →ₐ[K] K) :=
    ((Star.mean u v - v i) / s.t) * Real.log ‖z t - s.hole i‖
  refine HarmAt.add (HarmAt.const (Star.mean u v)) (HarmAt.sum (w := w) ?_)
  intro i _
  apply HarmAt.const_mul
  simpa using (HarmAt.log (K := K) (x := x) (t - algebraMap K A (s.hole i))
    ((Real.exp_pos _).trans_le (hx.2 i)))

private lemma compare_star (model : BoxModel K t s.box)
    {g : (A →ₐ[K] K) → ℝ} (hg : WPSHOn (inner K A) (fun z => -g z))
    {o : A →ₐ[K] K} (ho : o t = s.o)
    {u : ℝ} {v : ι → ℝ}
    (outer : ∀ z : A →ₐ[K] K, ‖z t‖ = Real.exp s.t → u ≤ g z)
    (inner : ∀ i (z : A →ₐ[K] K), ‖z t - s.hole i‖ = Real.exp (-s.t) → v i ≤ g z) :
    u + ∑ i, v i ≤ (1 + Fintype.card ι : ℝ) * g o := by
  rw [← Star.mean_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← s.interp_center, ← ho, ← neg_le_neg_iff]
  have cf := continuous_line K t
  refine (hg.mono ?_).compare_level ((s.closed s.t).preimage cf).isCompact
    (harmonic u v) ?_ o ?_
  · exact fun _ hx => model.mem_inner (s.thin hx)
  · intro x hx
    rcases s.edge cf hx with e | ⟨i,e⟩
    · have ht : x t = Real.exp s.t := by simpa [line] using e
      use t
      rw [ht]
      refine ⟨Real.exp_pos _, s.strict, Eventually.of_forall fun z hz => ?_⟩
      rw [s.interp_outer u v hz]
      exact neg_le_neg (outer z hz)
    · use t - algebraMap K A (s.hole i)
      change x (t - algebraMap K A (s.hole i)) = _ at e
      rw [e]
      refine ⟨Real.exp_pos _, s.strict_neg, Eventually.of_forall fun z hz => ?_⟩
      have hz' : ‖z t - s.hole i‖ = Real.exp (-s.t) := by simpa using hz
      rw [s.interp_inner u v hz']
      exact neg_le_neg (inner i z hz')
  · simpa [line_pt, ho] using s.center_band s.pos.le

private lemma variation (model : BoxModel K t s.box)
    {δ : K → α → K} (safe : s.Safe δ) :
    ∃ a : α → A, ∀ (z : A →ₐ[K] K) i, z (a i) = δ (z t) i := by
  rcases safe.shape with ⟨b,eq⟩ | ⟨⟨j,hj⟩,b,n,eq⟩
  · exact ⟨fun i => algebraMap K A (b i) * t, by simp [eq]⟩
  have ht : IsUnit t := by
    apply Berk.isUnit K
    intro x
    have hx := model.mem x
    rw [s.box_set] at hx
    have := (Real.exp_pos _).trans_le (hx.2 j)
    have : 0 < x t := by simpa [line, hj] using this
    exact this.ne'
  refine ⟨fun i => algebraMap K A (b i) * (↑(ht.unit ^ n i) - 1), fun z i => ?_⟩
  have hz : z ↑(ht.unit ^ n i) = z t ^ n i := by
    change z.toMonoidHom _ = _
    rw [← Units.coe_map, map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map,
      IsUnit.unit_spec]
    rfl
  simp [eq, hz]

public theorem liftLaw : LiftLaw := by
  intro α X Y K _ _ _ _ P W p lift y hy ι _ s δ safe u v outer inner
  obtain ⟨A,t,m,c⟩ := exists_box_curve s.box
  let o := m.point s.o
  have ho : o t = s.o := m.point_apply s.center_box
  obtain ⟨a,ha⟩ := variation m safe
  have van (i) : o (a i) = 0 := by rw [ha, ho, safe.van]; rfl
  have small (z : A →ₐ[K] K) (i) : ‖z (a i)‖ ≤ 1 := by
    rw [ha]
    exact safe.small _ (s.pt_wide (by rw [← line_pt]; exact m.mem _)) i
  obtain ⟨f, fo, step, w⟩ := lift y hy A c m.covered_inner o a van small
  simp only [ha] at step
  rw [← fo]
  exact compare_star (g := p ∘ f) m w ho
    (fun z hz => outer _ hz _ (step z))
    (fun i z hz => inner i _ hz _ (step z))

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
