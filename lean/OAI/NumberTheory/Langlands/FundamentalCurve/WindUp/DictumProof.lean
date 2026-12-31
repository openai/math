module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Clarity
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Track
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Mixed
public import OAI.NumberTheory.Langlands.FundamentalCurve.PennantRates
import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Projection

/-! # Putting the exact-mixed proof together -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace

open Filter Topology Width
variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {R : Arith} [R.Full] {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R} {close : Bool}
variable {d : Type} [Fintype d]
variable [PencilExtension.{0}]

open Schatten InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] [PencilExtension.{0}] in
lemma omega_height {Q : QuatStr (m.height s close)}
    (q : s.skew.Fits (m.height s close).subtypeₗᵢ Q)
    (x y : m.height s close) :
    s.omega x y = ⟪Q.J x,y⟫_ℂ := by
  rw [Scalar.omega_apply, show s.skew.J x = _ from q x]
  rfl

variable [SetupPricesAPI] [RatesAPI]

set_option backward.isDefEq.respectTransparency.types false in
omit [PencilExtension.{0}] in
lemma parade_audible (h : l.RunSetup m)
    {v : (d → ℂ) →ₗ[ℂ] m.height s close} {F : Parade P L G d}
    (f : F.Realizes l m s v) {w} (hw : 0 < w) :
    Audible l m s v w (F.domain w) (F.T w) := by
  have z := f.score.zero_mem hw
  have u := f.score.upper ⟨_,z⟩
  refine ⟨f.tape ⟨_,z⟩,z, fun b => by rw [← f.shift_eq]; exact b, u.completed_eq.symm ▸ u, ?_⟩
  intro g _ ok pos _
  refine ⟨F.slot w g, F.eval w g, ?_, f.vec w ok pos, f.eval w ok, ?_⟩
  · exact ⟨f.slot w ok, lt_of_lt_of_eq pos
      ((f.obj 0).slot h (ok.all_width (w + (F 0).shift))).1.symm⟩
  · intro W _
    exact ⟨F W, IsoA.refl _, IsoA.refl _, ⟨_,h.toUnitPhase,(f.obj W).toUnitPhase⟩,
      congrFun f.shift_eq _, by simp⟩

variable [Division.Laws] [EvalSlopeAPI] [SkewAPI] [VH] [DeviationAPI]

theorem dictum (h : l.RunSetup m) (hs : s.Valid) (k : DanceFloor m)
    (fx : FixedClaims l m s)
    (q : ∃ Q : QuatStr (m.height s close), s.skew.Fits (m.height s close).subtypeₗᵢ Q) :
    Dictum l m s close where
  ready := h
  valid := hs
  fixed := fx
  quat := q
  audible f _ hw := parade_audible h f hw
  boosts b := b.boosts h hs
  clear_parade f w hw := by
    have b := parade_audible h f hw
    have e := (f.score.upper ⟨_,f.score.zero_mem hw⟩).completed_eq
    have z := (b.boosts h hs).2
    unfold Boosts at z
    rw [e] at z
    exact z _ ⟨b.pencil, .refl⟩
  approaches := approaches k hs
  by_peaks := by_peaks k hs
  cost_eq c _ a := cost_eq hs c.vertical a
  cost_limit := by
    intro e ι _ _ w Q q v A ap b y hw B
    have proj := projection4 Q b (fun i => v (y i))
    refine ⟨proj.1, ?_⟩
    let a := ap.tracks hs
    have lim : Tendsto (fun n =>
        w * bdeg (A n 0) - ∑ i, ∑ j,
          (⟪b j,b i⟫_ℂ * star (gram (A n) (y i) (y j)) +
            ⟪Q.J (b i),b j⟫_ℂ * star (s.homega (A n) (y i) (y j))).re)
        atTop (𝓝 (-4 * hsNorm (Q.proj B)^2)) := by
      rw [neg_mul, show 4 * hsNorm (Q.proj B)^2 = _ from proj.2,
        ← zero_sub (G := ℝ), ← mul_zero w]
      refine (ap.base.const_mul _).sub
        (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_)))
      rw [← omega_height q (v _) (v _)]
      apply (Complex.continuous_re.tendsto _).comp
      exact (((a.gram_limit hs (y i) (y j)).star).const_mul _).add
        ((a.omega_limit hs (y i) (y j)).star.const_mul _)
    intro N hN
    filter_upwards [lim.ofReal.eventually hN] with n hn
    intro d _ u D T c x xb
    subst b
    have r : brank (T 0) = w := by
      rw [c.rank c.vertical.zero, (isScore_score u).zero, add_zero]
    rw [mixed hs c.vertical (by rw [r]; exact hw) (ap.horizontal n), r, ap.rank, one_mul]
    simp only [c.gram, c.omega, omega_height q]
    exact hn

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
