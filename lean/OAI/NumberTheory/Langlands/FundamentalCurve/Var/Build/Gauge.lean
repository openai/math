module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.System


/-!
# Static gauges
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

open _root_.MeasureTheory

lemma slack (T : System t) {m ε : ℝ} (h : 0 < m) (e : 0 < ε) :
    ∃ N, T.pure N ∧ N.coord T.mode = 0 ∧ N.mass < ε ∧ N.moment = m := by
  obtain ⟨P,p,z,u,_,v,_⟩ := T.wave.slack T.wave.zero e
  have l : 0 < P.moment := by
    apply P.moment_nonneg.lt_of_ne
    intro n
    obtain ⟨x,k⟩ := ((integral_eq_zero_iff_of_nonneg
      (fun x : TimeGroup G ↦ (mul_pos (Real.exp_pos x.1.toAdd) (v x)).le) P.integrable_weight).mp n.symm).exists
    exact (mul_pos (Real.exp_pos _) (v x)).ne' k
  let x : TimeGroup G := (.ofAdd (Real.log (m / P.moment)),1)
  exact ⟨P.right x,T.wave.right p x,by simp [z],by simpa,
    by simp [x,Real.exp_log (div_pos h l),l.ne']⟩

lemma cheap_above (X : T.M.Mat) {ε : ℝ} (e : 0 < ε) :
    ∃ a, ∀ m > a, ∃ N, T.pure N ∧ T.coord N = X ∧ N.mass ≤ ε ∧ N.moment = m := by
  obtain ⟨P,h,x,b⟩ := T.wave.onto_tiny X.property e
  refine ⟨P.moment, fun m l ↦ ?_⟩
  obtain ⟨Q,p,z,q,k⟩ := slack T (sub_pos.mpr l) (sub_pos.mpr b)
  refine ⟨P+Q,T.wave.add h p,ModeAlg.Mat.ext (by simp [x,z]),?_,by simp [k]⟩
  rw [LProfile.mass_add]; linarith

lemma grows {c : ℝ} (hc : 0 < c) (d : ℝ) : Tendsto (fun z ↦ c*z+d) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hc)

lemma gauge (b : Bool) (X : T.M.Mat) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    ∃ r : Ray T b, r.tip = X ∧ r.Static ∧ r.cost =ᶠ[later] (fun i ↦ c*i.H+d) := by
  choose a h using fun i ↦ cheap_above ((dilution b i)⁻¹ • X)
    (div_pos i.pos (Nat.cast_pos.mpr (spread_pos b i)))
  let A (i : Tick) := a { i with H := 0 }
  let target (i : Tick) := (c*i.H+d) / i.n
  let m i := max (A i + 1) (target i)
  have gt (i : Tick) : A i < m i := (lt_add_one _).trans_le (le_max_left ..)
  choose w p x e k using fun i ↦ h _ (m i) (gt i)
  have q i : dilution b i • T.coord (w i) = X := by
    rw [x]; exact smul_inv_smul₀ (dilution_pos b i).ne' _
  refine ⟨⟨w,p,?_,X,by simp [q]⟩,rfl,q,?_⟩
  · intro i; rw [mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (spread_pos b i))).mp (e i)
  · have g : ∀ᶠ i in later, (A i+1)*i.n ≤ c*i.H+d :=
      eventually_later (Eventually.of_forall fun j ↦ Eventually.of_forall fun k ↦
        tendsto_atTop.mp (grows hc d) ((A ⟨j,k,0⟩+1) * (Tick.mk j k 0).n))
    filter_upwards [g] with i l
    change _ * (w i).moment = _
    have pos := Nat.cast_pos (α := ℝ) |>.mpr i.npos
    rw [k]; unfold m target; rw [max_eq_right ((le_div_iff₀ pos).mpr l)]
    exact mul_div_cancel₀ _ pos.ne'

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
