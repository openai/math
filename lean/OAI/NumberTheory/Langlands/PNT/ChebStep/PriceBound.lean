module

public import OAI.NumberTheory.Langlands.PNT.ChebStep.Price
public import OAI.NumberTheory.Langlands.GlobalReciprocity
public import OAI.NumberTheory.Langlands.LocalRamificationLaw.Ramification
import all OAI.NumberTheory.Langlands.PNT.Cyclic
import OAI.NumberTheory.Langlands.Ram.ExtensionSize
import OAI.NumberTheory.Langlands.FinPlace.FrobProjection
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict
import OAI.NumberTheory.Langlands.LocalChar.Conductor

/-!
# Pricing reciprocity
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.ChebStep

open GroupTheory.Langlands

open scoped IsMulCommutative Topology
open _root_.Filter GlobalReciprocity LocalReciprocity FinPlace

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsAbelianGalois F K]
    [Algebra K (AlgClosure F)] [IsScalarTower F K (AlgClosure F)]

private def res : AbsGal F →ₜ* Gal(K/F) :=
  ⟨AlgEquiv.restrictNormalHom K, by
    refine continuous_of_continuousAt_one (AlgEquiv.restrictNormalHom K : AbsGal F →* Gal(K/F)) ?_
    let b := Field.powerBasisOfFiniteOfSeparable F K
    let x := algebraMap K (AlgClosure F) b.gen
    unfold ContinuousAt
    rw [map_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(stabilizer_isOpen_of_isIntegral (K := F) x).mem_nhds
      (show (1 : AbsGal F) ∈ MulAction.stabilizer _ x from Subgroup.one_mem _)]
      with σ hσ
    symm
    refine AlgEquiv.coe_toAlgHom_injective (b.algHom_ext ?_)
    apply (algebraMap K (AlgClosure F)).injective
    exact (σ.restrictNormal_commutes K b.gen).trans hσ⟩

variable [GlobalReciprocity]

private def proj : ClassQuotient F Gal(K/F) where
  pr := ((TopAb.lift (res F K)).comp (artGlobal F)).toMonoidHom
  lc := fun s => (isOpen_discrete s).preimage
    ((TopAb.lift (res F K)).comp (artGlobal F)).continuous
  surj := by
    intro g
    obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgClosure F) g
    obtain ⟨x,hx⟩ := surjective_artGlobal F (TopAb.mk _ σ)
    exact ⟨x, show TopAb.lift (res F K) (artGlobal F x) = _ by rw [hx, TopAb.lift_mk]; rfl⟩

variable {F}

private theorem single (v : FinPlace F) (x : v.Compˣ) (t : AbsGal v.Comp)
    (e : artLocal _ x = TopAb.mk _ t) :
    (proj F K).pr (IdeleClass.single v.toPlace x) =
      AlgEquiv.restrictNormalHom K (v.loc.galMap t) := by
  change TopAb.lift _ (artGlobal _ _) = _
  rw [artGlobal_single, e, TopAb.map_mk, TopAb.lift_mk]
  rfl

private theorem frob [LocalReciprocity] : (proj F K).Frobenius := by
  intro v hu
  let i := v.loc.bar.comp (algebraMap K (AlgClosure F))
  obtain ⟨w,hw⟩ := exists_induces v.loc.base v.toPlace.denseRange i (fun x => by
    rw [show i = _ from rfl, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, v.loc.commutes])
  have hwv : w.restrict (algebraMap F K) = v :=
    Place.finite.inj (Place.ext fun x =>
      (hw.norm_base x).symm.trans (v.toPlace.norm_algebraMap x))
  have h (x : v.Compˣ) (hx : (ordHom _ x).toAdd = 1) :
      (proj F K).pr (IdeleClass.single v.toPlace x) = w.arFrob F := by
    obtain ⟨t,e⟩ := TopAb.surjective_mk _ (artLocal _ x)
    have hn : AbsGal.degree _ t = Multiplicative.ofAdd 1 :=
      Multiplicative.toAdd.injective (by rw [degree_artLocal _ x t e.symm, hx, Int.cast_one]; rfl)
    rw [single K v x t e.symm]
    exact arFrob_unique (hu w hwv) (hw.isArithFrobAt (fun y =>
      (v.loc.bar_galMap t _).symm.trans
        (congrArg _ ((v.loc.galMap t).restrictNormal_commutes K y).symm)) hn)
  let y := uniformizer v.Comp
  have hy : (ordHom _ y).toAdd = 1 := by simp [y,ordHom_apply]
  constructor
  · intro x hx
    have hx' : (ordHom _ x).toAdd = 0 := by
      change ordInt _ = 0
      rw [← WithTop.coe_eq_coe, coe_ordInt x.ne_zero, WithTop.coe_zero, ord_eq_zero]
      exact hx
    apply mul_right_cancel (b := (proj F K).pr (IdeleClass.single v.toPlace y))
    rw [one_mul, ← map_mul, ← map_mul, h y hy, h (x*y) (by rw [map_mul,toAdd_mul,hx',hy,zero_add])]
  · intro u hu'
    refine (h y hy).trans ?_
    obtain ⟨g,hg⟩ := isConj_iff.mp (isConj_arFrob (hwv.trans hu'.symm))
    rw [← hg, mul_comm g, mul_inv_cancel_right]

omit [GlobalReciprocity] [NumberField F] [NumberField K] in
private theorem trivial {k : Type} [Field k]
    (f : ClosureHom F k) (i : K →+* k) (h : i.comp (algebraMap F K) = f.base)
    (σ : AbsGal k) :
    AlgEquiv.restrictNormalHom K (f.galMap σ) = 1 := by
  have gal := (RingHom.isGalois_algebraMap F K).mpr (by infer_instance)
  obtain ⟨g,hg⟩ := gal.exists_pre ((algebraMap k (AlgClosure k)).comp i)
    (f.bar.comp (algebraMap K (AlgClosure F))) (by
      rw [RingHom.comp_assoc,h]
      ext x
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,f.commutes])
  ext x
  apply (algebraMap K (AlgClosure F)).injective
  apply f.bar.injective
  refine (congrArg f.bar ((f.galMap σ).restrictNormal_commutes K x)).trans ?_
  change _ = f.bar (algebraMap K (AlgClosure F) x)
  rw [f.bar_galMap]
  have e : f.bar (algebraMap K (AlgClosure F) x) = algebraMap k (AlgClosure k) (i (g x)) :=
    (hg x).symm
  rw [e,AlgEquiv.commutes]

open scoped Place.CompAlgebra
variable [LocalRamificationLaw]

private theorem high (v : FinPlace F) (w : FinPlace K)
    [Fact (w.restrict (algebraMap F K) = v)]
    (r : ℝ) (hr : Ram.upperSize v.Comp w.Comp r = 1)
    (χ : Gal(K/F) →* ℂˣ) :
    (((proj F K).char χ).localComponent v.toPlace).conductor ≤ ⌈r⌉₊ := by
  rw [LocalChar.conductor_le]
  intro x hx
  obtain ⟨t,ht,e⟩ := (LocalRamificationLaw.artLocal_upper v.Comp r).le
    (Subgroup.mem_map_of_mem _ hx)
  let f := ClosureHom.of (algebraMap v.Comp w.Comp)
  have hf : Continuous f.base := continuous_algebraMap ..
  obtain ⟨σ,rfl⟩ := (Ram.upper_le_range_iff f hf r).mpr hr ht
  change ((proj F K).char χ).localComponent v.toPlace x = 1
  rw [HeckeChar.localComponent_apply, ClassQuotient.char_apply,
    single K v _ (f.galMap σ) e.symm,
    ← ClosureHom.comp_galMap_apply,
    trivial K _ (algebraMap K w.Comp), map_one]
  ext y
  change _ = algebraMap v.Comp w.Comp (algebraMap F v.Comp y)
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

variable [LocalReciprocity]

omit [GlobalReciprocity] [LocalRamificationLaw] [LocalReciprocity] in
private theorem cost_bound (e h d c : ℕ) (he : 2 ≤ e) (hd : h + e ≤ d + 1)
    (hc : ∀ r : ℝ, 2 * h < e * r → c ≤ ⌈r⌉₊) :
    c * e ≤ 4 * d := by
  let r := (2:ℝ) * d / e
  have ep : (0:ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have eq : (e:ℝ) * r = 2 * d := mul_div_cancel₀ _ ep.ne'
  have hcr := hc r (by rw [eq]; exact_mod_cast (show 2 * h < 2 * d by omega))
  have b := (Nat.cast_le (α := ℝ)).mpr hcr |>.trans (Nat.ceil_lt_add_one
    (by unfold r; positivity)).le
  have ed : (e:ℝ) ≤ 2*d := by exact_mod_cast (show e ≤ 2*d by omega)
  have : (c:ℝ) * e ≤ 4 * d := by nlinarith
  exact_mod_cast this

private theorem cheap (χ : Gal(K/F) →* ℂˣ) : Cheap K ((proj F K).char χ) := by
  intro v w hw
  have := Fact.mk hw
  by_cases hu : v.Unram K
  · rw [(LocalChar.conductor_eq_zero _).mpr
      ((proj F K).unramified v χ (frob K v hu).1),zero_mul]
    exact Nat.zero_le _
  rw [← ramIndex_comp hw]
  refine cost_bound _ (traceLoss v.Comp w.Comp) _ _ ?_ ?_ (fun r h =>
    high K v w r (Ram.upperSize_high _ _ h) χ)
  · rw [ramIndex_comp hw]
    rw [unram_iff hw] at hu
    have := ramIdx_pos F w
    omega
  · rw [absDiffExp_tower v.Comp w.Comp, ← diffExp_add_one]
    omega

theorem priced : PricedReciprocity := by
  intro L M _ _ _ _ _ _
  let f : M →ₐ[L] AlgClosure L := IsAlgClosed.lift
  let := f.toRingHom.toAlgebra
  have : IsScalarTower L M (AlgClosure L) :=
    .of_algebraMap_eq (fun x => (f.commutes x).symm)
  exact ⟨_,frob M,cheap M⟩

end OAI.NumberTheory.Langlands.PNT.ChebStep
