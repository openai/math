module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Curtain.Convert
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Crop

/-!
# A criterion using calendar averages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower ED TimeGroup _root_.MeasureTheory
open scoped InnerProductSpace

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [SecondCountableTopology T.K]
    [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table] [B.R.TraceKit]

variable {I : Type} [Fintype I]

def melody (m : Profile T.K) (w : T.high.height) (z : T.Z) :=
  m z • T.high.hPull z w

/-- Calendar response. -/
structure Sings (m : Profile T.K) (A : Diagram I T.high.H.B) (x : I → ℂ) (w : T.high.height) :
    Prop where
  pencil : StageFamily T.high A
  sound : 0 < m.mass →
    Integrable (melody m w) (kappa T.K) ∧
    ∃ v, T.high.Photo A x v ∧ m.mass • v = ∫ z, melody m w z ∂kappa T.K

/-- A criterion to mount the festival: arbitrarily short calendars. -/
def Sonata (s : Stair T) :=
  ∃ r : ℝ, 0 < r ∧ ∀ b : Beat, b.t ≤ r →
    ∃ j, ∃ d : CarrierDrum T s j, Curtain d ∧
      ∀ {I : Type} [Fintype I] {P : Diagram I T.high.H.B} {x w}, T.high.Photo P x w →
        T.low.hScalar.Horizontal (dub j P) ∧
        ∀ e, Thin e → Sings (b.bark e) (dub (d.b e) P) x w

omit [Division] in
lemma Beat.shorter {r : ℝ} (hr : 0 < r) : ∃ b : Beat, b.t ≤ r := by
  obtain ⟨a,k,l⟩ := exists_between
    (lt_min (lt_min zero_lt_one hr) (Real.log_pos (show (1:ℝ) < 2 by norm_num)))
  simp only [lt_min_iff] at l
  exact ⟨⟨a,k,l.1.1.le,l.2⟩,l.1.2.le⟩

lemma Sonata.festival [T.high.Outlook] [Meshes] [T.high.WindowDepth]
    {s : Stair T} (h : Sonata s) (k : Reach T.high.wire) : Festival s := by
  obtain ⟨r,hr,h⟩ := h
  constructor
  · obtain ⟨b,l⟩ := Beat.shorter hr
    obtain ⟨j,_,c,g⟩ := h b l
    obtain ⟨_,_,P,_,_,n,_⟩ := Level.Outlook.efficient (0 : T.high.height) zero_lt_one
    exact ⟨j.bundle (P 0),(g n).1.2,⟨c.negative k (P 0)⟩⟩
  intro S y py inv
  let f := Complex.reCLM.comp ((innerSL ℂ y).restrictScalars ℝ)
  have hy : 0 < f y := by
    change 0 < (⟪y,y⟫_ℂ).re
    simpa [inner_self_eq_norm_sq_to_K, pow_two] using sq_pos_of_pos (norm_pos_iff.mpr py)
  obtain ⟨δ,p,q⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const f.continuous).mem_nhds hy)
  obtain ⟨I,_,P,x,w,a,o,_⟩ := Level.Outlook.efficient y p
  have cont : Continuous fun z : T.Z => f (T.high.hPull z w) :=
    f.continuous.comp ((Complex.continuous_ofReal.comp continuous_scale.sqrt).smul
      ((T.high.heightRep.continuous_ρ w).comp continuous_inv))
  have pos : ∀ u, T.canvas.proj S u = 1 → 0 < f (T.high.hPull (1,u) w) := by
    intro u hu
    apply q
    rw [Metric.mem_ball,dist_comm,← inv u hu]
    have scale : TimeGroup.scale ((1,u) : T.Z) = 1 := by simp [TimeGroup.scale]
    unfold Level.hPull
    rw [scale,Real.sqrt_one,Complex.ofReal_one,one_smul,one_smul]
    let m : T.high.height →ₗᵢ[ℂ] T.high.height :=
      ⟨(T.high.heightRep.ρ (1,u)⁻¹).toLinearMap, T.high.unitary_heightRep _⟩
    exact (m.dist_map y w).trans_lt o
  obtain ⟨b,le,e,t,m,n⟩ := crop (T.canvas.proj S) cont pos hr
  obtain ⟨j,d,c,g⟩ := h b le
  obtain ⟨l,Y⟩ := g a
  obtain ⟨i,v,vv,eq⟩ := (Y _ (Shown.pull t).thin).sound m
  refine ⟨_,_,_,c.ticket k P l (fun _ te => (Y _ te).pencil) e t x v vv ?_⟩
  intro z
  have p := harvest m i f n
  have p' := p.trans_eq (congrArg f eq.symm)
  rw [map_smul, show f v = 0 from congrArg Complex.re z,smul_zero] at p'
  exact (lt_irrefl _ p').elim
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
