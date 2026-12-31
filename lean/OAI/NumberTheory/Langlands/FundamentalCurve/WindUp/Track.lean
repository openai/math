module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Fidelity
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Dictum
public import OAI.NumberTheory.Langlands.Floor
import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Axis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic
import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic

/-! # Reading horizontal approximations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace

open Filter Topology Width
variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {L : ℝ} {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {t : Tape P L}
variable {m : PrimeMotion P G} {s : Scalar R} {close : Bool}
variable {d : Type} [Fintype d]
variable [PencilExtension.{0}]

omit [R.NeutralTensor] in
theorem Approaches.tracks {v : (d → ℂ) →ₗ[ℂ] s.H} {A}
    (h : Approaches s v A) (hs : s.Valid) :
    Tracks s v A := by
  refine ⟨h.horizontal,h.vectors,?_⟩
  intro i
  dsimp only
  rw [← score_axis]
  have along := (h.along (Pi.basisFun ℚ d i)).sub h.base
  rw [sub_zero] at along
  apply along.congr
  intro n
  have r := ((h.horizontal n).family hs).isDegree
  rw [gram,dxy,zero_add, ← mat_axis,r.eval (Set.mem_univ _), ← mat_zero,
    r.eval (Set.mem_univ _), h.rank, Complex.ofReal_one, div_one]
  rfl

variable {v : (d → ℂ) →ₗ[ℂ] s.H} {A : ℕ → Diagram d (m.horiz close).R.B}

theorem by_peaks (k : DanceFloor m) (hs : s.Valid)
    (h : ∀ n, (m.scalar s close).Horizontal (A n))
    (r : ∀ n, brank (A n 0) = 1)
    (b : ∀ i, let x := Pi.basisFun ℂ d i
              Tendsto (fun n => s.vec ((A n).post (m.horiz close).realize.bundleAF) x)
                atTop (𝓝 (v x)))
    (p : ∀ y : d → ℚ,
      Tendsto (fun n => Bundle.dAbs (R := (m.horiz close).R)
        (A n (diag y)) (score v (diag y))) atTop (𝓝 0)) :
    Approaches s v (fun n => (A n).post (m.horiz close).realize.bundleAF) := by
  let := k.compatible close
  have vld := m.D.sub.scalar_valid hs close
  have sim := m.D.sub.realize_similarity hs close
  have cost (y) : Tendsto
      (fun n => bdeg (((A n).post (m.horiz close).realize.bundleAF) (diag y)))
      atTop (𝓝 (score v (diag y))) := by
    have c : Peaks (R := (m.horiz close).R) atTop (fun n => A n (diag y))
        (fun _ => score v (diag y)) :=
      ⟨tendsto_const_nhds.congr (fun n => (((h n).rank vld _).trans (r n)).symm),p y⟩
    exact c.deg.congr (fun n => ((sim.degree _).trans (one_mul _)).symm)
  refine ⟨fun n => sim.horiz (h n), fun n => (sim.rank _).trans (r n),
    ?_, by simpa [(isScore_score v).zero] using cost 0, cost⟩
  intro x
  rw [← (Pi.basisFun ℂ d).sum_repr x]
  simp only [map_sum,map_smul]
  exact tendsto_finsetSum _ (fun i _ => (b i).const_smul _)

theorem approaches (k : DanceFloor m) (hs : s.Valid)
    (h : Approximates m s close A 0 v) :
    Approaches s v (fun n => (A n).post (m.horiz close).realize.bundleAF) := by
  apply by_peaks k hs h.horizontal (fun n => h.rank n _) (fun _ => h.vec _)
  intro y
  simpa [(isScore_score v).zero] using (h.peaks (diag y)).dAbs

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
