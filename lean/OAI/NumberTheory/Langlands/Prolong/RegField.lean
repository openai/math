module

public import OAI.NumberTheory.Langlands.RegBasic
public import OAI.NumberTheory.Langlands.FieldContact
import OAI.NumberTheory.Langlands.PointRestrict

/-! # Regularization and restriction to a field -/

public section

namespace OAI.NumberTheory.Langlands.Prolong

open _root_.MeasureTheory Set TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
variable {v : Place F} (P : Prolong K ι v)

lemma map_unlambda_fieldContact :
    (unlambda P.fieldContact).map (incl (KF K ι)) =
      (absDegree v.Comp : ENNReal) • P.pt.symContact.restrict (range (incl (KF K ι))) := by
  rw [fieldContact_eq, unlambda_nsmul]
  have hm : MeasurableEmbedding (TimeGroup.map (KF.subtype K ι)) := measurableEmbedding_incl _
  rw [show ZF.subtype K ι = TimeGroup.map (KF.subtype K ι) from rfl,
    unlambda_comap _ _ hm, Measure.map_smul _ (by fun_prop), Nat.cast_smul_eq_nsmul]
  exact congrArg _ (hm.map_comap _)

lemma integral_time_cut (δ : ℝ) (f : ZF K ι → ℂ) :
    (∫ z in {z | δ < |z.1.toAdd|}, f z ∂(unlambda P.fieldContact)) =
    absDegree v.Comp *
      ∫ z in {z | δ < |z.1.toAdd|}, extend (KF K ι) f z ∂P.pt.symContact := by
  let s : Set (TimeGroup K) := {z | δ < |z.1.toAdd|}
  have hs : MeasurableSet s := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hi := measurableEmbedding_incl (KF K ι)
  calc
    _ = ∫ z in s, extend (KF K ι) f z ∂((unlambda P.fieldContact).map (incl (KF K ι))) := by
      rw [Measure.restrict_map hi.measurable hs, hi.integral_map]
      simp only [extend_incl]
      rfl
    _ = _ := by
      rw [map_unlambda_fieldContact, Measure.restrict_smul, integral_smul_measure,
        Measure.restrict_comm hs, ← integral_indicator hi.measurableSet_range]
      have e : (range (incl (KF K ι))).indicator (extend (KF K ι) f) = extend (KF K ι) f :=
        indicator_eq_self.mpr fun z hz => by
          by_contra hn
          exact hz (extend_eq_zero _ f (mt (mem_range_incl _ _).mpr hn))
      rw [e]
      simp [s]

lemma reg_extend_finite (v : FinPlace F) (P : Prolong K ι v.toPlace) (f : ZF K ι → ℂ)
    (hf : Integrable (regSub P.pt.rational (extend (KF K ι) f)) P.pt.symContact) :
    Integrable (fun z => f z - if z.1 = 1 then f 1 else 0) (unlambda P.fieldContact) ∧
      (absDegree v.toPlace.Comp : ℂ) * P.pt.reg (extend (KF K ι) f) =
      (∫ z, f z - (if z.1 = 1 then f 1 else 0) ∂(unlambda P.fieldContact)) -
      (absDegree v.toPlace.Comp : ℂ) * (P.pt.contact.real {z | z.1 = 1 ∧ z.2 ∉ KF K ι}) * f 1 := by
  let g := regSub P.pt.rational (extend (KF K ι) f)
  have hp : ∃ p : FinPlace ℚ, P.pt.rational = p.toPlace := by
    rw [← P.pt.restrict_rational ι, P.place]
    exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := hp
  have hg (z) : g z = extend (KF K ι) f z - if z.1 = 1 then f 1 else 0 := by
    simp only [g, regSub, hp, regCut, extend_one]
    by_cases h : z.1 = 1 <;> simp [h]
  have hg' (z) : f z - (if z.1 = 1 then f 1 else 0) = g (incl (KF K ι) z) := by
    rw [hg, extend_incl]
    rfl
  have hi := measurableEmbedding_incl (KF K ι)
  simp_rw [hg']
  constructor
  · apply (hi.integrable_map_iff (g := g)).mp
    rw [map_unlambda_fieldContact]
    exact hf.restrict.smul_measure (by simp)
  rw [← hi.integral_map, map_unlambda_fieldContact, integral_smul_measure, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_natCast, PlacePt.reg,
    show regCoeff P.pt.rational = 0 from by rw [hp]; rfl, zero_smul, zero_add]
  let s := range (incl (KF K ι))
  let A : Set (TimeGroup K) := {z | z.1 = 1 ∧ z.2 ∉ KF K ι}
  have hs : MeasurableSet s := hi.measurableSet_range
  have hA : MeasurableSet A := (measurableSet_eq_fun measurable_fst measurable_const).inter
    (((KF K ι).isOpen.measurableSet.preimage measurable_snd).compl)
  have e : sᶜ.indicator g = A.indicator (fun _ => -(f 1)) := by
    ext z
    by_cases h : z.2 ∈ KF K ι
    · have hs : z ∉ sᶜ := not_not_intro ((mem_range_incl _ _).mpr h)
      have ha : z ∉ A := fun hz => hz.2 h
      rw [indicator_of_notMem hs, indicator_of_notMem ha]
    have hs : z ∈ sᶜ := mt (mem_range_incl _ _).mp h
    rw [indicator_of_mem hs, hg, extend_eq_zero _ _ h]
    simp [indicator, A, h]
    split <;> simp
  rw [← integral_add_compl hs hf, ← integral_indicator hs.compl, e, integral_indicator hA,
    setIntegral_const, Complex.real_smul,
    show P.pt.symContact.real A = P.pt.contact.real A from
      congrArg ENNReal.toReal (unlambda_time_zero _ hA (fun _ h => h.1))]
  dsimp [A, s, g]
  ring

end OAI.NumberTheory.Langlands.Prolong
