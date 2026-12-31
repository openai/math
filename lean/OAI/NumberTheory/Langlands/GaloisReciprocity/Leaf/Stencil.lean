module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.GapPrice
public import OAI.Analysis.Langlands.Energy.SizedAPI.Sized
import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Badge
import OAI.Analysis.Langlands.Energy.Control
import OAI.NumberTheory.Langlands.TimeGroup.Box
import OAI.NumberTheory.Langlands.TimeGroup.Measure

/-! Construct a stencil for the leaf method from a sized gap grid. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open _root_.MeasureTheory Analysis.Langlands.Energy Set Real Tiles Angular FundamentalCurve TimeGroup LieQuotient

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}

/-- A regular, binary-encodable partition with a small gap. -/
structure Stencil (h : q ≤ c.q) (X : Shape c.sky) (P M J : ℝ) where
  n : ℕ
  stamps : Stamps c.sky (Option (Fin n))
  size : (n : ℝ) ≤ exp M
  regular : X.Regular
  reg (u) : ((stamps.part u).shape X).Regular
  initial : overhead (stamps.part {none}) (stamps.part {none}ᶜ) X ≤ J
  tiny : (stamps.pixel X).wt none ≤ exp (-P) / 4
  close {z w} (hz : X.thick z ≠ 0) (hg : stamps.tag z ≠ none)
    (hw : stamps.tag z = stamps.tag w) : Close h P z w
  sep {u v} (hu : none ∉ u) (hv : none ∉ v) (hd : Disjoint u v) :
    Sep h M (stamps.part u) (stamps.part v)


end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
end

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open _root_.MeasureTheory Analysis.Langlands.Energy Set Real Tiles Angular FundamentalCurve TimeGroup LieQuotient

private theorem trans_control {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {α : Type} {f : TimeGroup G → α} {b : ℝ}
    (hf : Control f b) (a : TimeGroup G) :
    Control (fun z => f (a*z)) b := by
  refine ⟨hf.nonneg, fun x r hr hr' => le_trans ?_ (hf.bound (a.1.toAdd + x) hr hr')⟩
  rw [← measure_preimage_mul (kappa G) a (unstable f _ _)]
  apply measure_mono
  rintro z ⟨⟨lo,hi⟩,w,hw,e⟩
  exact ⟨⟨add_le_add le_rfl lo, (add_le_add le_rfl hi).trans_eq (add_assoc ..).symm⟩, a*w,
    by simpa [mul_assoc] using hw, e⟩

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}
    {h : q ≤ c.q} {b : Band} {P D C : ℝ} {r : Ribbon c.sky}

/-- Make the gap stencil. -/
public theorem stencil (hr : Based h r) (s : Side) (hb : b.Good)
    (hc : StageBudget q C)
    (hD : 1 ≤ D) (hP : 1 ≤ P)
    (g : GapGrid q.G D (gran b P) 1) (hg : (g.n : ℝ) ≤ exp (D * gran b P)) :
    Nonempty (Stencil h (r.slot s b) P (D * gran b P) (first D C * rate r s b)) := by
  classical
  have hH := gran_big hb hP
  have hH' : 1 ≤ gran b P := by linarith
  have hw : b.w ≤ 1 := hb.ws.trans (by norm_num)
  let p := TimeGroup.map (projOfLE h)
  let x : TimeGroup q.G := (.ofAdd (-b.t),1)
  let e (z : c.sky.Z) := x * p z
  have hmp : MeasurePreserving e c.sky.κ (kappa q.G) :=
    (measurePreserving_mul_left _ x).comp (kappa_preserving _ (projOfLE_surjective h))
  have em (z w : c.sky.Z) : (e z)⁻¹ * e w = p (z⁻¹ * w) := by simp [e,mul_assoc]
  let mark (i) := if i ∈ g.gap then none else some i
  let a : Stamps c.sky (Option (Fin g.n)) :=
    ⟨mark ∘ g.code ∘ e, fun i => (Set.toFinite (mark ⁻¹' {i})).measurableSet.preimage
      (g.measurable.comp hmp.measurable)⟩
  have mt (z) (hz : a.tag z ≠ none) :
      g.code (e z) ∉ g.gap ∧ a.tag z = some (g.code (e z)) := by
    have ht : g.code (e z) ∉ g.gap := fun h => hz (ite_eq_left h)
    exact ⟨ht, ite_eq_right ht⟩
  have sparse : Sparse (a.part {none}) b.t (gran b P) := by
    let U := band 0 1 ∩ (g.code ⁻¹' g.gap)
    have mu : MeasurableSet U := (measurableSet_band ..).inter
      ((Set.toFinite _).measurableSet.preimage g.measurable)
    have eu : (a.part {none}).set ∩ band b.t 1 = e ⁻¹' U := by
      rw [inter_comm]
      ext z
      refine and_congr ?_ ?_
      · change z.1.toAdd ∈ Icc _ _ ↔ -b.t + z.1.toAdd ∈ Icc _ _
        simp only [mem_Icc]
        constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> linarith only [lo,hi]
      · simp [a,mark]
    rw [Sparse, eu, hmp.measureReal_preimage mu.nullMeasurableSet]
    exact g.gap_bound 0
  obtain ⟨f, hf, hf'⟩ := badge hr
  let label (z : c.sky.Z) := (g.code (e z), f (p z))
  have hm : MeshBudget c.sky.energy label (D*gran b P+1) C := by
    have f₁ := (trans_control g.control x).prodMk hf'
    rw [max_eq_left g.control.nonneg] at f₁
    exact (hc.mesh c h).budget f₁
  have hl : Reads label r := fun z w e => hf z w (congrArg Prod.snd e)
  have hp (u) : ∀ z w, label z = label w → (z ∈ (a.part u).set ↔ w ∈ (a.part u).set) :=
    fun z w e => by
      have ht : a.tag z = a.tag w := congrArg mark (congrArg Prod.fst e)
      simp [ht]
  refine ⟨⟨g.n,a,hg,(slot_pay r s hb hl hm).1,?_,?_,
    sparse.small r s hb hP,?_,?_⟩⟩
  · intro u
    have hs := veil_piece (slot_piece r s hb hl) (a.part u).meas (hp u)
    exact ⟨hm.jordan hs hw, hm.finite hs hw⟩
  · exact sparse.overhead_le r s (by ext; simp) hb hD hH' hm hl (hp _)
  · intro z w hz hne e'
    have ej := Option.some.inj (((mt z hne).2.symm.trans e').trans (mt w (e' ▸ hne)).2)
    obtain ⟨lo,hi⟩ := (slot_in r s hb).2 z hz
    have hm : |(e z).1.toAdd| ≤ 1 := by
      change |-b.t + z.1.toAdd| ≤ 1
      rw [abs_le]; constructor <;> linarith only [lo,hi,hw]
    change p (z⁻¹ * w) ∈ _
    rw [← em]
    exact expBox_mono (exp_le_exp.mpr (by linarith only [hH])) (g.small hm ej)
  · intro u v hu hv hd z hz w hw
    have mtz := mt z (fun h => hu (h ▸ (show a.tag z ∈ u from hz)))
    have mtw := mt w (fun h => hv (h ▸ (show a.tag w ∈ v from hw)))
    have ne : g.code (e z) ≠ g.code (e w) := by
      intro ej
      have ej' : a.tag z = a.tag w := congrArg mark ej
      exact Finset.disjoint_left.mp hd (show a.tag z ∈ u from hz)
        (ej' ▸ (show a.tag w ∈ v from hw))
    simpa only [em,p,neg_mul] using g.sep ne mtz.1 mtw.1
      (e z) (subset_closure rfl) (e w) (subset_closure rfl)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
