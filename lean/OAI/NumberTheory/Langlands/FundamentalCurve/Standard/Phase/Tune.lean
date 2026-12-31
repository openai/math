module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Sonata
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightHeightSlot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Coherence

/-!
# Hearing a slot transform
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower ED TimeGroup _root_.MeasureTheory

/-- Integration rule for the mean. -/
class Means : Prop where
  sound {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
      [SecondCountableTopology G] (p : Profile G) (V : HilbRep.{0} (TimeGroup G))
      (_ : V.Unitary) (w : V) :
    Integrable (fun z => p.signal z • V.ρ z⁻¹ w) (kappa G) ∧
      p.mean V w = ∫ z, p.signal z • V.ρ z⁻¹ w ∂kappa G

variable [Division] [Means] [HeightAPI]
    {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [SecondCountableTopology T.K]

variable (m : Profile T.K)
lemma melody_stage (h : T.HeightSetup) {v : T.high.stageHeight false}
    {w : T.high.height} (e : v.val = w.val) :
    Integrable (melody m w) (kappa T.K) ∧
      (m.mean (T.high.stageRep false) v : T.high.stageHeight false).val =
        (∫ z, melody m w z ∂kappa T.K).val := by
  let l := (T.high.stageHeight false).subtypeL
  let r := T.high.height.subtypeL
  let a z := m.signal z • ((T.high.stageRep false).ρ z⁻¹ v : T.high.stageHeight false)
  obtain ⟨p,q⟩ := Means.sound m (T.high.stageRep false)
    (T.high.D.unitary_heightRep _ _) v
  change Integrable a _ at p
  have eq : melody m w = fun z => m.signal z • (T.high.heightRep.ρ z⁻¹ w : T.high.height) := by
    funext z
    rw [melody,Level.hPull,m.signal_apply, Complex.coe_smul,
      ← mul_smul,mul_comm _ (m z),scale,Real.exp_half]
  have i : l ∘ a = r ∘ melody m w := by
    rw [eq]
    funext z
    exact congrArg (fun y => m.signal z • y)
      (h.rep_eq_any_stage T.high false z⁻¹ w v e.symm).symm
  have b : Integrable (melody m w) (kappa T.K) := by
    rw [eq]
    exact (Means.sound m _ T.high.unitary_heightRep w).1
  refine ⟨b,?_⟩
  change l _ = r _
  erw [q]
  erw [← l.integral_comp_comm p, ← r.integral_comp_comm b]
  exact integral_congr_ae (.of_forall (congrFun i))

variable [T.high.Outlook]

lemma tune (h : T.HeightSetup) {j : T.high.H.AddMap T.high.H} {a b : ℝ}
    (t : SlotTransform T.high.D T.high.D.sub false false B.heightScalar j a b m)
    {I : Type} [Fintype I] {P : Diagram I T.high.H.B} {x w} (p : T.high.Photo P x w) :
    Sings m (dub j P) x w where
  pencil := p.horizontal.pencil.post Level.Outlook.valid.effective
    { linear a X := t.linear a (T.high.H.obj X)
      exact := fun {_ _ _ i k} => @j.exactC _ _ _ (T.high.H.obj.map i) (T.high.H.obj.map k) }
  sound y := by
    obtain ⟨i,e⟩ := melody_stage m h (show
      (T.high.D.sub.hvec B.heightScalar false P x).val = w.val from
      (T.high.D.sub.coe_hvec _ _ p.horizontal x).trans p.vec)
    let v := m.mass⁻¹ • ∫ z, melody m w z ∂kappa T.K
    have hv : m.mass • v = ∫ z, melody m w z ∂kappa T.K :=
      smul_inv_smul₀ y.ne' _
    have s := t.horizontal p.horizontal y
    have eq : B.heightScalar.vec (T.high.realDiagram (dub j P)) x = v.val := by
      rw [← hv] at e
      erw [← T.high.D.sub.coe_hvec _ _ s x]
      have q := t.hvec p.horizontal x
      rw [Complex.coe_smul] at q
      exact smul_right_injective _ y.ne' (q.trans e)
    exact ⟨i,v,⟨s,eq,h.action_realize T.high s x v eq⟩,hv⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
