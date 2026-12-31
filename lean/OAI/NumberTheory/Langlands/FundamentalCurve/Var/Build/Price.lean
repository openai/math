module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Report
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Scope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Entry


/-!
# Prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

variable (f : A.pos ↪ m.A.pos) (E : World R clock)

omit [Ready t] [Serre.Available] in
lemma pressure_lip {B : R.Bundle} (J : List (MaskJob B)) (X : B.Cut) (x y : ℝ) :
    |MaskJob.pressure J X x - MaskJob.pressure J X y| ≤ |x-y| * B.rank :=
  (Degree.abs_capacity_sub_le ..).trans (mul_le_mul_of_nonneg_left
    ((rk_mono le_top).trans (Sb.rk_top _).le) (abs_nonneg _))

lemma jobs_valid {J : Folio (marks m E)} {v w} (h : J.Fits v) (l : v ≤ w) (i) :
    MaskJob.ValidList (jobs m E J i) w := by
  constructor
  · intro p hx
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,b,c⟩ := h.1 j jm
    exact ⟨a,b,c.trans l,R.clear_sub_nGen _⟩
  exact List.pairwise_map.mpr h.2

variable [Network t]

lemma price (p : Pulse T A) (J : Folio (marks m E)) (k i) :
    (radar T).read p m f E J k i =
      MaskJob.pressure (jobs m E J i) (response m f E p i) (p.cost i + k) := by
  simp only [Radar.read, MaskJob.pressure, MaskJob.fees, jobs, Folio.fees,
    CutTilt.refMap,List.map_map]
  rfl

lemma Bid.approx (b : Bid T A) (J : Folio (marks m E)) (h : J.Fits b.v) :
    Tendsto (fun i ↦ dist (rk (b.reading m f E J i)) ((radar T).read b.pulse m f E J b.k i))
      later (𝓝 0) := by
  let r i := (cabin m E i).rank
  have l : Tendsto r later _ := tendsto_len (ferry m E)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (g := fun i ↦ i.δ * (1 + J.length) * r i + i.δ * r i) ?_ ?_
  · filter_upwards [b.chip.raw,b.grows.eventually (eventually_ge_atTop b.v)] with i raw high
    have e : b.w i = b.k + b.pulse.cost i - i.δ := raw
    have d : |b.w i - (b.pulse.cost i + b.k)| = i.δ := by
      rw [e,add_comm,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos i.pos]
    rw [Real.dist_eq,price]
    have a := (T.deal i).pressure (b.chip.pos i) (R.neutral_ofN _)
      (core_response m f E b.pulse i) (jobs_valid m E h high i)
    have j : (jobs m E J i).length = J.length := List.length_map _
    rw [j] at a
    exact (abs_sub_le ..).trans (add_le_add a ((pressure_lip ..).trans (by rw [d])))
  · simpa using ((fine.mul_const (1 + J.length : ℝ)).mul l).add (fine.mul l)

lemma Bid.prices (b : Bid T A) :
    ∃ x, (radar T).Prices (meter T) (scene T) b.pulse b.k b.v x := by
  obtain ⟨w⟩ := b.win
  refine ⟨w.pin, rfl, query_refl w.stamp, ?_, w.length, fun h ↦ h, ?_⟩
  · change 1 + T.M.a * ((b.k - 1) / T.M.a) = b.k
    rw [mul_div_cancel₀ _ T.M.a_pos.ne']; ring
  · intro m f E J h
    exact (w.report_limit m f E J h).congr_dist (b.approx m f E J h)

lemma radar_sound (T : System t) :
    (radar T).Sound (meter T) (scene T) (π T) :=
  radar_sound_of_prices fun p k v l h g ↦ Bid.prices ⟨p,l,k,v,h,g⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
