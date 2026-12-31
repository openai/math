module

public import OAI.AlgebraicGeometry.Langlands.CFF.Net
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! Modeling finite data in an algebraically closed curve field. -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands
open CategoryTheory Set IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k]

omit [IsAlgClosed k] in
lemma element (hd : Algebra.trdeg k K = 1) : ∃ x : K, Transcendental k x := by
  have : Algebra.Transcendental k K := trdeg_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
  exact Algebra.Transcendental.transcendental

omit [IsAlgClosed k] in
private lemma curve [Algebra.EssFiniteType k K] (hd : Algebra.trdeg k K ≤ 1)
    (x : K) (hx : Transcendental k x) : CFF.Curve k K := by
  have ai : AlgebraicIndependent k (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have hb := ai.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa)
  have : Algebra.IsAlgebraic k⟮x⟯ K := by
    rw [← show range (fun _ : Unit => x) = {x} by ext; simp [eq_comm]]
    exact hb.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k k⟮x⟯ K
  refine ⟨x,hx,?_⟩
  obtain ⟨s,hs⟩ := fg_top k⟮x⟯ K
  have : FiniteDimensional k⟮x⟯ (⊤ : IntermediateField k⟮x⟯ K) := by
    rw [← hs]
    exact finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  exact topEquiv.toLinearEquiv.finiteDimensional

lemma model [PerfectField K] (hd : Algebra.trdeg k K = 1)
    (U : Set K) (hu : U.Finite) :
    ∃ (D : CFF.FunctionField k) (f : D.Gen ⟶ CommAlgCat.of k K), U ⊆ range f := by
  obtain ⟨x,hx⟩ := element hd
  let F := adjoin k (insert x U)
  have hm : x ∈ F := subset_adjoin _ _ (mem_insert _ _)
  have : Algebra.EssFiniteType k F :=
    essFiniteType_iff.mpr ⟨(hu.insert x).toFinset, by rw [Finite.coe_toFinset]⟩
  have : CFF.Curve k F := curve
    ((trdeg_le_of_injective F.val F.val.injective).trans hd.le)
    ⟨x,hm⟩ (fun h => hx (h.algHom F.val))
  let E := perfectClosure F K
  refine ⟨{F := F, Generic := E}, CommAlgCat.ofHom (E.val.restrictScalars k), ?_⟩
  intro y hy
  have h : y ∈ F := subset_adjoin _ _ (mem_insert_of_mem x hy)
  exact ⟨algebraMap F E ⟨y,h⟩,rfl⟩

variable (V : CFF.Place k K) {D : CFF.FunctionField k}

lemma induce (f : D.Gen ⟶ CommAlgCat.of k K)
    (h : ∃ x, f x ∉ V.ring) :
    ∃ w : D.Places, ∀ x, f x ∈ V.ring ↔ x ∈ D.localRing w := by
  let v : CFF.Place k D.Generic := {
    ring := V.ring.comap f.hom
    proper := fun e => by
      obtain ⟨x,hx⟩ := h
      exact hx (show x ∈ V.ring.comap f.hom by rw [e]; trivial)
    valuation := fun x => by
      change f.hom x ∈ V.ring ∨ f.hom x⁻¹ ∈ V.ring
      rw [map_inv₀]
      exact V.valuation _
  }
  refine ⟨D.ordinaryPlace v,fun x => ?_⟩
  change _ ↔ x ∈ (D.perfectPlace _).ring
  rw [D.perfect_ordinary]
  rfl

lemma pointed [PerfectField K] (hd : Algebra.trdeg k K = 1)
    (U : Set K) (hu : U.Finite) :
    ∃ (D : CFF.FunctionField k) (f : D.Gen ⟶ CommAlgCat.of k K) (w : D.Places),
      U ⊆ range f ∧ (∀ x, f x ∈ V.ring ↔ x ∈ D.localRing w) := by
  obtain ⟨x,hx⟩ : ∃ x, x ∉ V.ring := by
    by_contra! h; exact V.proper (top_unique fun x _ => h x)
  obtain ⟨D,f,hf⟩ := model hd _ (hu.insert x)
  obtain ⟨a,rfl⟩ := hf (mem_insert x U)
  obtain ⟨w,hw⟩ := induce V f ⟨a,hx⟩
  exact ⟨D,f,w,(subset_insert _ _).trans hf,hw⟩

open IsLocalRing

lemma approximation [PerfectField K] (hd : Algebra.trdeg k K = 1) (x : V.ring) :
    ∃ a : k, x - algebraMap k V.ring a ∈ maximalIdeal V.ring := by
  obtain ⟨D,f,w,h,hw⟩ := pointed V hd _ (finite_singleton (x : K))
  obtain ⟨b,hb⟩ := h (mem_singleton (x : K))
  let y : D.localRing w := ⟨b,(hw b).mp (hb ▸ x.2)⟩
  let a := D.residue w y
  let z := y - algebraMap k _ a
  have hz : ¬ IsUnit z := fun h =>
    (h.map (D.residue w)).ne_zero (by simp [z,a])
  refine ⟨a, fun hx => hz ?_⟩
  have he : f.hom (z : D.Generic) = ((x - algebraMap k _ a : V.ring) : K) := by
    change f.hom (b - algebraMap k _ a) = _
    rw [map_sub,AlgHom.commutes]
    exact congrArg (· - algebraMap k K a) hb
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hx
  have m : f.hom (z : D.Generic) * u.1 = 1 := by rw [he]; exact congrArg Subtype.val hu
  have hi : f.hom ((z : D.Generic)⁻¹) = u.1 := by rw [map_inv₀]; exact inv_eq_of_mul_eq_one_right m
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨_,(hw _).mp (hi ▸ u.2)⟩,Subtype.ext (f.hom.injective ?_)⟩
  change f.hom (z.val * z.val⁻¹) = f.hom 1
  rw [map_mul,hi,map_one,m]

lemma reduction [PerfectField K] (hd : Algebra.trdeg k K = 1) :
    ∃ f : V.ring →ₐ[k] k, IsLocalHom f := by
  let i := Algebra.ofId k (ResidueField V.ring)
  have hi : Function.Surjective i := by
    intro b
    obtain ⟨x,rfl⟩ := residue_surjective b
    obtain ⟨a,h⟩ := approximation V hd x
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero] at h
    exact ⟨a,h.symm⟩
  let e := AlgEquiv.ofBijective i ⟨i.injective,hi⟩
  refine ⟨e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k _ _),⟨fun x hx => ?_⟩⟩
  by_contra h
  exact hx.ne_zero (show e.symm (residue _ x) = 0 by
    rw [(residue_eq_zero_iff x).mpr h,map_zero])

omit [IsAlgClosed k] in
lemma place (hd : Algebra.trdeg k K = 1) : Nonempty (CFF.Place k K) := by
  obtain ⟨x,hx⟩ := element hd
  have hx' : x ∉ (integralClosure k K).toSubring :=
    fun h => hx (show IsIntegral k x from h).isAlgebraic
  have : IsIntegrallyClosedIn (integralClosure k K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)
  obtain ⟨w,h,hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  let S : Subalgebra k K :=
    { w.toSubring with algebraMap_mem' := fun a => h ((integralClosure k K).algebraMap_mem a) }
  exact ⟨S,fun e => hx (show x ∈ S by rw [e]; trivial),w.mem_or_inv_mem⟩

variable {A F : Type} [CommRing A] [Field F] [Algebra k A] [Algebra k F] [Algebra A F]
  [IsScalarTower k A F] [IsDomain A] [ValuationRing A] [IsFractionRing A F]

omit [IsAlgClosed k] in
lemma ocean (hd : Algebra.trdeg k K = 1) (i : K →ₐ[k] F) :
    ∃ (V : CFF.Place k K) (f : V.ring →ₐ[k] A), ∀ x, algebraMap A F (f x) = i x := by
  let j := IsScalarTower.toAlgHom k A F
  let S := j.range.comap i
  obtain ⟨V,h⟩ : ∃ V : CFF.Place k K, V.ring ≤ S := by
    by_cases e : S = ⊤
    · exact ⟨(place hd).some,by rw [e]; exact le_top⟩
    refine ⟨⟨S,e,fun x => ?_⟩,le_rfl⟩
    change i x ∈ j.range ∨ i x⁻¹ ∈ j.range
    rw [map_inv₀]
    exact ValuationRing.isInteger_or_isInteger A (i x)
  let e := AlgEquiv.ofInjective j (IsFractionRing.injective A F)
  let f := (i.comp V.ring.val).codRestrict j.range fun x => h x.2
  refine ⟨V,e.symm.toAlgHom.comp f,fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f x))

@[expose] section

abbrev Bay := CommAlgCat.of k V.ring

def sea : Bay V ⟶ CommAlgCat.of k K := CommAlgCat.ofHom V.ring.val

structure Dry (D : CFF.FunctionField k) where
  f : D.Gen ⟶ CommAlgCat.of k K
  w : D.Places
  mem (x : D.Generic) : f x ∈ V.ring ↔ x ∈ D.localRing w

lemma dry [PerfectField K] (hd : Algebra.trdeg k K = 1)
    (U : Set K) (hu : U.Finite) :
    ∃ D, ∃ b : Dry V D, U ⊆ range b.f := by
  obtain ⟨D,f,w,h,e⟩ := pointed V hd U hu
  exact ⟨D,⟨f,w,e⟩,h⟩

variable {V}
namespace Dry

variable (b : Dry V D) {T : Finset D.Places}

def loc : D.Loc b.w ⟶ Bay V :=
  CommAlgCat.ofHom (((D.locGen _ ≫ b.f).hom).codRestrict _ fun x => (b.mem _).mpr x.2)

def reg (h : b.w ∉ T) : D.Reg T ⟶ Bay V := D.regLoc h ≫ b.loc

lemma reg_inj (h : b.w ∉ T) : Function.Injective (b.reg h) :=
  fun _ _ e => Subtype.ext (b.f.hom.injective (congrArg Subtype.val e))

lemma reg_sea (h : b.w ∉ T) : b.reg h ≫ sea V = D.regGen T ≫ b.f := rfl

lemma bigger (h : b.w ∉ T) (U : Set V.ring) (hu : U.Finite)
    (hh : ∀ x ∈ U, x.1 ∈ range b.f) :
    ∃ T' : Finset D.Places, ∃ h' : b.w ∉ T',
      T ⊆ T' ∧ T'.Nonempty ∧ U ⊆ range (b.reg h') := by
  classical
  choose x hx using (show ∀ y : U, ∃ x, b.f x = y.1.1 from fun y => hh y y.2)
  have := hu.fintype
  let S : Set D.Places := ⋃ y, {v | x y ∉ D.localRing v}
  have hs : S.Finite := finite_iUnion fun y => D.regular_cofinite (x y)
  have hw : b.w ∉ S := by
    intro a
    obtain ⟨y,e⟩ := mem_iUnion.mp a
    exact e ((b.mem _).mp (hx y ▸ y.1.2))
  obtain ⟨v,hv⟩ := exists_ne b.w
  refine ⟨insert v (T ∪ hs.toFinset), by simp [hv.symm,h,hw], ?_, ⟨v,by simp⟩, ?_⟩
  · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  intro y hy
  refine ⟨⟨x ⟨y,hy⟩,D.mem_reg.mpr ?_⟩,Subtype.ext (hx ⟨y,hy⟩)⟩
  intro u hu
  by_contra e
  have : u ∈ S := mem_iUnion.mpr ⟨⟨y,hy⟩,e⟩
  exact hu (by simp [this])

lemma wider (h : b.w ∉ T) (x : D.Reg T) (hx : IsUnit (b.reg h x)) :
    ∃ T' : Finset D.Places, ∃ h' : T ⊆ T',
      b.w ∉ T' ∧ T'.Nonempty ∧ IsUnit (D.regReg h' x) := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  have e : b.f.hom x.1 * y.1 = 1 := congrArg Subtype.val hy
  have ey : b.f.hom x.1⁻¹ = y.1 := by rw [map_inv₀]; exact inv_eq_of_mul_eq_one_right e
  obtain ⟨T',h',hT,hn,m⟩ := b.bigger h _ (finite_singleton y) (by
    rintro _ rfl; exact ⟨_,ey⟩)
  obtain ⟨z,hz⟩ := m (mem_singleton y)
  refine ⟨T',hT,h',hn,isUnit_iff_exists_inv.mpr ⟨z,b.reg_inj h' ?_⟩⟩
  rw [map_mul,hz,map_one]
  exact hy

end Dry

end

/-! Placing one satellite over another, not requiring any finiteness statement
for the generic extension. The restricted valuation, if trivial, allows us
to choose the underlying satellite arbitrarily. -/

lemma beneath (f : D.Gen ⟶ CommAlgCat.of k K) (V : CFF.Place k K) :
    ∃ (w : D.Places) (g : D.Loc w ⟶ Bay V), g ≫ sea V = D.locGen w ≫ f := by
  obtain ⟨w,h⟩ : ∃ w, ∀ x ∈ D.localRing w, f x ∈ V.ring := by
    by_cases e : ∃ x, f x ∉ V.ring
    · obtain ⟨w,h⟩ := induce V f e; exact ⟨w,fun x => (h x).mpr⟩
    · push Not at e
      exact ⟨Classical.ofNonempty,fun x _ => e x⟩
  exact ⟨w,CommAlgCat.ofHom ((D.locGen w ≫ f).hom.codRestrict _ fun x => h x x.2),rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
