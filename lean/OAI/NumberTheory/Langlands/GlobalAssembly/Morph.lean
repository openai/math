module

public import OAI.NumberTheory.Langlands.GlobalAssembly.WeilBase
public import OAI.NumberTheory.Langlands.GlobalAssembly.Ledger.Conjugate

/-!
# Uniqueness and surjectivity for morphisms to a Weil group
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open CFT WeilAtlas

variable {F E : GObj} {K L : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Group L] [TopologicalSpace L] [GalCompact L] {X : ClassFamily K} {Y : ClassFamily L}

theorem proper_onto (f : TimeGroup K →ₜ* Multiplicative ℝ) (s : Function.Surjective f) :
    IsProperMap f := by
  have cf : Continuous f := f.continuous
  have le (k) : (f (1,k)).toAdd ≤ 0 := by
    have c : Continuous (fun z => (f (1,z)).toAdd) :=
      cf.comp (continuous_const.prodMk continuous_id)
    obtain ⟨x,-,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.continuousOn
    have l : (f (1,x*k)).toAdd ≤ (f (1,x)).toAdd := h (Set.mem_univ _)
    rwa [show ((1,x*k) : TimeGroup K) = (1,x) * (1,k) by simp,map_mul,toAdd_mul,
      add_le_iff_nonpos_right] at l
  have trivial_k (k) : f (1,k) = 1 := by
    have l := le k⁻¹
    rw [show ((1,k⁻¹) : TimeGroup K) = (1,k)⁻¹ by simp,map_inv,toAdd_inv,neg_nonpos] at l
    exact Multiplicative.toAdd.injective (le_antisymm (le k) l)
  let g : ℝ →+ ℝ := {
    toFun t := (f (.ofAdd t,1)).toAdd
    map_zero' := congrArg Multiplicative.toAdd (map_one f)
    map_add' x y := by rw [← toAdd_mul,← map_mul]; simp }
  have cg : Continuous g :=
    cf.comp ((show Continuous (Multiplicative.ofAdd : ℝ → _) from continuous_id).prodMk
      continuous_const)
  have mul (x) : (f x).toAdd = x.1.toAdd * g 1 := by
    have e : f x = f (x.1,1) := by
      calc f x = f (x.1,1) * f (1,x.2) := by rw [← map_mul]; simp
           _ = _ := by rw [trivial_k,mul_one]
    rw [e]
    change g x.1.toAdd = _
    simpa using map_real_smul g cg x.1.toAdd 1
  have nz : g 1 ≠ 0 := by
    intro eq
    obtain ⟨x,hx⟩ := s (.ofAdd 1)
    have h := mul x
    rw [hx,toAdd_ofAdd,eq,mul_zero] at h
    exact one_ne_zero h
  let e : Multiplicative ℝ ≃ₜ Multiplicative ℝ := .mulRight₀ (α := ℝ) (g 1) nz
  rw [show (f : _ → _) = e ∘ Prod.fst from funext (fun x =>
    Multiplicative.toAdd.injective (mul x))]
  exact e.isProperMap.comp isProperMap_fst_of_compactSpace

variable [GlobalFormation]

theorem promote (t : IsWeilBase Y) (p : MotionHom K L)
    (s : ∀ {F : GObj} (f : High F) (c), ∃ x,
      Y.cl f.toClosureHom (p.homF f.toClosureHom x) = c) :
    IsProperMap p.hom ∧ Function.Surjective p.hom := by
  have proper : IsProperMap p.hom := by
    apply isProperMap_of_comp_of_t2 (by fun_prop) continuous_fst
    apply proper_onto ((ContinuousMonoidHom.fst _ _).comp p.hom)
    intro r
    obtain ⟨x,hx⟩ := s base (Y.cl base.toClosureHom (r,1))
    refine ⟨ZF.subtype K _ x,?_⟩
    change (p.hom _).1 = _
    rw [← p.subtype_homF]
    exact (t.time_cl _ _).symm.trans (by rw [hx,t.time_cl])
  refine ⟨proper,fun z => (target t).promotion p.hom.toMonoidHom.range
    proper.isClosed_range ?_ z⟩
  intro F f
  constructor
  · intro g
    obtain ⟨σ,rfl⟩ := f.onto g
    obtain ⟨x,rfl⟩ := TimeGroup.gal_surjective K σ
    exact ⟨_,⟨x,rfl⟩,congrArg f.q (p.gal x)⟩
  · intro c
    obtain ⟨x,rfl⟩ := s f c
    exact ⟨_,⟨_,(p.subtype_homF _ x).symm⟩,inc_mem Y _ _,mark Y _ _⟩

theorem conjugate (t : IsWeilBase X) {D : Type} [Group D]
    (l r : D →* TimeGroup K)
    (g : ∀ x, TimeGroup.gal K (l x) = TimeGroup.gal K (r x))
    (m : ∀ {F : GObj} (f : High F), ∃ (E : GObj) (h : High E), h.range ≤ f.range ∧
      ∀ x y z, inc K h.toArrow y = l x → inc K h.toArrow z = r x →
        X.cl _ y = X.cl _ z) :
    ∃ w, TimeGroup.gal K w = 1 ∧ ∀ x, w * l x / w = r x := by
  refine Ledger.conjugate (target t) (isCompact_singleton (x := (1 : Multiplicative ℝ)) |>.prod
    isCompact_univ) ?_ l r g ?_
  · intro z
    refine ⟨(1,z.2),⟨rfl,trivial⟩,rfl,fun x => Prod.ext ?_ rfl⟩
    simp [mul_comm z.1]
  · intro F f
    obtain ⟨E,h,le,e⟩ := m f
    refine ⟨E,h,le,fun x hx => ?_⟩
    obtain ⟨y,hy⟩ := (over_iff ..).mp hx
    obtain ⟨z,hz⟩ := (over_iff h.toArrow (r x)).mp (by
      change TimeGroup.gal K _ ∈ h.range
      rw [← g]
      exact hx)
    rw [← hy,← hz,mark,mark]
    exact e x _ _ hy hz

end OAI.NumberTheory.Langlands.GlobalAssembly
