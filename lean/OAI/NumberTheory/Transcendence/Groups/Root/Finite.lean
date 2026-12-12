module

public import OAI.NumberTheory.Transcendence.Groups.Root.Frame
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finiteness of π₁/D

A functional on the lattice killing coroots corresponds to a central
element in Lie L by trace duality. Via the Levi projection, extend to
an invariant functional on Lie G. If it also kills D, it vanishes by
generation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

def traceDual (G : Subgroup (GL n ℂ)) : lieOf G →ₗ[ℂ] Module.Dual ℂ (lieOf G) where
  toFun x := {
    toFun := fun y => (x.val * y.val).trace
    map_add' := by simp [mul_add]
    map_smul' := by simp
  }
  map_add' x y := LinearMap.ext fun z => by simp [add_mul]
  map_smul' c x := LinearMap.ext fun z => by simp

variable [TorusTheory]

lemma traceDual_onto (ht : IsTorus T) : Surjective (traceDual T) := by
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm]
  intro x y h
  exact Subtype.ext (eq_of_trace_torus ht x.prop y.prop (DFunLike.congr_fun h))

lemma extend_form (ht : IsTorus T) (f : cocharacters T →+ ℂ) :
    ∃ l : Module.Dual ℂ (lieOf T), ∀ y, l (incl y) = f y := by
  obtain ⟨d,b,a,e⟩ := TorusTheory.basis ht
  let l := b.constr ℂ (f ∘ a)
  have h : (l.toAddMonoidHom.comp incl).toIntLinearMap = f.toIntLinearMap := by
    refine a.ext fun i => ?_
    change l (incl (a i)) = f (a i)
    rw [← show b i = incl (a i) from Subtype.ext (e i), b.constr_basis]
    rfl
  exact ⟨l, DFunLike.congr_fun h⟩

namespace Base

variable (b : Base L T)
include b

lemma trace_coroot_self_ne_zero {χ : T →* ℂˣ} {h : cocharacters T} (hh : IsCoroot L χ h) :
    (h.val * h.val).trace ≠ 0 := by
  intro hz
  have e : incl h = 0 := by
    apply Subtype.ext
    apply b.torus.closed.lieMore.trace_ext b.torus.reductive (incl h).prop
    intro y hy
    exact (mul_eq_zero.mp ((b.trace_coroot hh ⟨y,hy⟩).trans
      (by rw [hz,mul_zero]))).resolve_left two_ne_zero
  have hd := b.diff_coroot hh
  rw [e,map_zero] at hd
  exact two_ne_zero hd.symm

lemma lie_central (x : lieOf T)
    (hx : ∀ χ (h : cocharacters T), IsCoroot L χ h → (x.val * h.val).trace = 0)
    (y : lieOf L) :
    ⁅x.val,y.val⁆ = 0 := by
  have hy : y ∈ ⨆ χ, adjWeight b.torus.le χ := by
    rw [iSup_adjWeight b.torus.toIsTorus b.torus.le]; trivial
  refine Submodule.iSup_induction (motive := fun z => ⁅x.val,z.val⁆ = 0) _ hy ?_ (by simp)
    (fun _ _ h₁ h₂ => by simp [h₁,h₂])
  · intro χ y hy
    by_cases hz : y.val = 0
    · rw [hz, lie_zero]
    rw [mem_adjWeight] at hy
    rw [hy.act b.torus.le]
    obtain rfl|hne := eq_or_ne χ 1
    · simp [diff_one]
    have hr : IsRoot L χ := ⟨hne,hy.regular b.torus.le hz, y.val,hz,hy⟩
    obtain ⟨h,hh⟩ := b.exists_coroot hr
    have he := b.trace_coroot hh x
    rw [trace_mul_comm _ x.val, hx χ h hh, mul_zero] at he
    rw [(mul_eq_zero.mp he.symm).resolve_right (b.trace_coroot_self_ne_zero hh), zero_smul]

lemma group_central (x : lieOf T)
    (hx : ∀ χ (h : cocharacters T), IsCoroot L χ h → (x.val * h.val).trace = 0)
    (g : L) :
    g.val.val * x.val * (g.val⁻¹).val = x.val := by
  let y : lieOf L := ⟨x, lieOf_mono b.torus.le x.prop⟩
  change _ * y.val * _ = y.val
  rw [← coe_lieConj, ← adjointRep_apply]
  rw [b.closed.lieAPI.fixed b.connected coeffRegular_adjointRep y _ g]
  intro z
  rw [lieDeriv_adjointRep, ← lie_skew, show ⁅y,z⁆ = 0 from
    Subtype.ext (b.lie_central x hx z), neg_zero]

end Base

namespace Frame

variable (F : Frame G)

lemma extend_pi (f : F.PiOne →+ ℂ) :
    ∃ l : Module.Dual ℂ (lieOf G),
      (∀ g y, l (lieConj g y) = l y) ∧
      ∀ ν, ∀ a (ha : F.IsClass ν a),
        l ⟨_,cocharDeriv_mem ha.1.hom ha.1.regular_hom ha.1.mem⟩ = f a := by
  obtain ⟨l₀,he⟩ := extend_form F.torus.toIsTorus (f.comp F.mkClass)
  obtain ⟨x,rfl⟩ := traceDual_onto F.torus.toIsTorus l₀
  have hc : ∀ χ (h : cocharacters F.T), IsCoroot F.L χ h → (x.val * h.val).trace = 0 := by
    intro χ h hh
    have hz : F.mkClass h = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨χ,hh⟩)
    exact (he h).trans (by rw [AddMonoidHom.comp_apply,hz,map_zero])
  let z : lieOf F.L := ⟨x,lieOf_mono F.torus.le x.prop⟩
  let q := lieMap F.p F.regular_p
  let l := (traceDual F.L z).comp q.toLinearMap
  have hi (g : G) (y) : l (lieConj g y) = l y := by
    change (x.val * (q (lieConj g y)).val).trace = (x.val * (q y).val).trace
    rw [lieMap_conj,coe_lieConj]
    conv => lhs; rw [← F.base.group_central x hc (F.p g)]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [trace_mul_comm, mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨l,hi,?_⟩
  rintro ν _ ⟨hν,g,hg,hm,y,hy,rfl⟩
  let d : lieOf G := ⟨_,cocharDeriv_mem hν.hom hν.regular_hom hν.mem⟩
  rw [← hi ⟨g,hg⟩ d]
  have h := hν.conj hg
  have hd : cocharLie h.restrict h.regular_restrict = lieConj ⟨g,hg⟩ d := by
    apply Subtype.ext
    rw [coe_cocharLie,coe_lieConj]
    exact cocharDeriv_conj hν.regular g
  change (x.val * (q _).val).trace = _
  have e : (q (lieConj ⟨g,hg⟩ d)).val = y.val := by
    rw [← hd, lieMap_cocharLie, coe_cocharLie, hy]
    exact congrArg _ (funext fun t => F.p_self (F.torus.le (hm t)))
  rw [e]
  exact he y

lemma vanishing {μ} (hg : Generates G μ) (f : F.Bound μ →+ ℂ) : f = 0 := by
  let p := QuotientAddGroup.mk' (F.dGroup μ)
  obtain ⟨l,hi,he⟩ := F.extend_pi (f.comp p)
  have hle : (lieOf G).toSubmodule ≤
      (LinearMap.ker l).map (lieOf G).toSubmodule.subtype := by
    apply F.closed.lieAPI.lieOf_le_of_cochar
      (fun σ => (hg.twisted σ).hom) (fun σ => (hg.twisted σ).regular_hom) hg.closure
    intro σ g hg'
    obtain ⟨a,ha⟩ := F.exists_class (hg.twisted σ)
    let y : lieOf G := ⟨_,cocharDeriv_mem ha.1.hom ha.1.regular_hom ha.1.mem⟩
    have hz : p a = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨σ,ha⟩)
    refine ⟨lieConj ⟨g,hg'⟩ y, ?_, coe_lieConj _ _⟩
    change l (lieConj ⟨g,hg'⟩ y) = 0
    rw [hi, he _ a ha, AddMonoidHom.comp_apply,hz,map_zero]
  have hl (y) : l y = 0 := by
    obtain ⟨x,hx,e⟩ := hle y.prop
    rwa [← (show x = y from Subtype.ext e)]
  apply AddMonoidHom.ext
  intro a
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨ν,hν⟩ := F.class_surjective a
  exact (he _ a hν).symm.trans (hl _)

omit [TorusTheory] in
private lemma finite_aux (A : Type) [AddCommGroup A] [AddGroup.FG A]
    (h : ∀ f : A →+ ℂ, f = 0) : Finite A := by
  classical
  obtain ⟨d,ι,iι,p,hp,e,⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_injective (fun x => fun i => x i) (fun _ _ h => DFinsupp.ext (congrFun h))
  apply Finite.of_injective (fun a => (f a).2)
  intro a b hab
  refine f.injective (Prod.ext (Finsupp.ext fun i => ?_) hab)
  let g : A →+ ℂ := {
    toFun := fun x => ((f x).1 i : ℂ)
    map_add' := by simp
    map_zero' := by simp
  }
  exact Int.cast_injective (α := ℂ) (show g a = g b by rw [h g]; rfl)

lemma pi_fg : AddGroup.FG F.PiOne := by
  obtain ⟨_,_,b,_⟩ := TorusTheory.basis F.torus.toIsTorus
  have := Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_basis b)
  exact AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective _)

lemma finite_bound {μ} (hg : Generates G μ) : Finite (F.Bound μ) := by
  have := F.pi_fg
  have : AddGroup.FG (F.Bound μ) :=
    AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective _)
  exact finite_aux _ (F.vanishing hg)

end Frame

end OAI.NumberTheory.Transcendence.Groups.Root
