module

public import OAI.NumberTheory.Langlands.SmRep.DualBasic
public import OAI.NumberTheory.Langlands.SmRep.Admissible
public import OAI.NumberTheory.Langlands.SmRep.ExactOp

/-!
# Exactness, separation and reflexivity of smooth duals
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable [IsTopologicalGroup G] {K : Subgroup G}

section

variable (π : SmRep G)

def smoothDualAvg (hK : IsCO K) : Module.Dual ℂ π →ₗ[ℂ] π.dual where
  toFun l := π.mkDual (l.comp (π.avg K)) (by
    filter_upwards [hK.mem_nhds] with g hg x
    simp only [LinearMap.comp_apply, π.avg_ρ hK.isCompact hg])
  map_add' _ _ := π.dual_ext fun _ => rfl
  map_smul' _ _ := π.dual_ext fun _ => rfl

@[simp] lemma eval_smoothDualAvg (hK : IsCO K) (l : Module.Dual ℂ π) (x : π) :
    π.eval (π.smoothDualAvg hK l) x = l (π.avg K x) := rfl

lemma smoothDualAvg_mem (hK : IsCO K) (l : Module.Dual ℂ π) :
    π.smoothDualAvg hK l ∈ π.dual.fixed K :=
  (π.dual_fixed_iff ..).mpr fun _ hg x => by simp [π.avg_ρ hK.isCompact hg]

lemma eval_avg_of_mem (hK : IsCompact (K : Set G))
    {l : π.dual} (hl : l ∈ π.dual.fixed K) (x : π) :
    π.eval l (π.avg K x) = π.eval l x := by
  rw [← π.eval_avg hK, π.dual.avg_fixed hK hl]

/-- Averages identify the fixed space of the smooth dual
with the full algebraic dual of the fixed space. -/
def fixedDualEquiv (hK : IsCO K) :
    π.dual.fixed K ≃ₗ[ℂ] Module.Dual ℂ (π.fixed K) :=
  LinearEquiv.ofBijective
    ((π.fixed K).subtype.dualMap.comp (π.eval.comp (π.dual.fixed K).subtype)) (by
      constructor
      · intro l m he
        apply Subtype.ext
        apply π.dual_ext
        intro x
        rw [← π.eval_avg_of_mem hK.isCompact l.property x,
          ← π.eval_avg_of_mem hK.isCompact m.property x]
        exact DFunLike.congr_fun he ⟨_,π.avg_mem hK.isCompact x⟩
      · intro l
        obtain ⟨m,rfl⟩ := LinearMap.dualMap_surjective_of_injective
          (π.fixed K).subtype_injective l
        refine ⟨⟨_,π.smoothDualAvg_mem hK m⟩,LinearMap.ext fun x => ?_⟩
        exact congrArg m (π.avg_fixed hK.isCompact x.property))

@[simp] lemma fixedDualEquiv_apply (hK : IsCO K) (l : π.dual.fixed K) (x : π.fixed K) :
    π.fixedDualEquiv hK l x = π.eval l x := rfl

lemma finrank_fixed_dual (hK : IsCO K) :
    Module.finrank ℂ (π.dual.fixed K) = Module.finrank ℂ (π.fixed K) :=
  (π.fixedDualEquiv hK).finrank_eq.trans Subspace.dual_finrank_eq

end

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable {π σ τ : SmRep G}

lemma exists_dual {x : π} (hx : x ≠ 0) : ∃ l : π.dual, π.eval l x = 1 := by
  obtain ⟨_,hK,hx'⟩ := π.exists_isCO_fixed x
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  exact ⟨π.smoothDualAvg hK l, by rw [eval_smoothDualAvg, π.avg_fixed hK.isCompact hx', hl]⟩

lemma ext_dual (π : SmRep G) {x y : π} (h : ∀ l, π.eval l x = π.eval l y) : x = y := by
  by_contra ne
  obtain ⟨l,hl⟩ := exists_dual (sub_ne_zero.mpr ne)
  rw [map_sub, h, sub_self] at hl
  exact zero_ne_one hl

lemma toBidual_injective (π : SmRep G) : Function.Injective π.toBidual :=
  fun _ _ h => π.ext_dual (by intro; rw [← eval_toBidual, h, eval_toBidual])

lemma subsingleton_dual_iff (π : SmRep G) : Subsingleton π.dual ↔ Subsingleton π := by
  refine ⟨fun h => ?_, subsingleton_dual⟩
  have := subsingleton_dual h
  exact π.toBidual_injective.subsingleton

lemma nontrivial_dual_iff (π : SmRep G) : Nontrivial π.dual ↔ Nontrivial π := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    subsingleton_dual_iff]

namespace Hom

lemma mem_range_dual (f : π.Hom σ) (l : π.dual) :
    l ∈ f.dual.range ↔ ∀ x ∈ f.ker, π.eval l x = 0 := by
  rw [Hom.mem_range]
  constructor
  · rintro ⟨m,rfl⟩ x hx
    rw [eval_dual, (f.mem_ker x).mp hx, map_zero]
  · intro h
    have hm : π.eval l ∈ LinearMap.range (f.toLinearMap.dualMap) := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun x hx => h x hx
    obtain ⟨m,he⟩ := hm
    obtain ⟨_,hK,hl⟩ := π.dual.exists_isCO_fixed l
    refine ⟨σ.smoothDualAvg hK m, π.dual_ext (fun x => ?_)⟩
    rw [eval_dual, eval_smoothDualAvg, ← f.map_avg hK.isCompact,
      ← π.eval_avg_of_mem hK.isCompact hl x]
    exact DFunLike.congr_fun he _

lemma dual_surjective_iff (f : π.Hom σ) :
    Function.Surjective f.dual ↔ Function.Injective f := by
  constructor
  · intro hf
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply π.ext_dual
    intro l
    rw [map_zero]
    exact (f.mem_range_dual l).mp (hf l) x hx
  · intro hf l
    refine (f.mem_range_dual l).mpr ?_
    rw [f.ker_eq_bot.mpr hf]
    rintro x hx
    rw [(Sub.mem_bot x).mp hx,map_zero]

lemma dual_injective_iff (f : π.Hom σ) :
    Function.Injective f.dual ↔ Function.Surjective f := by
  refine ⟨fun hf y => ?_, f.dual_injective_of_surjective⟩
  let S := f.range
  apply (S.proj_eq_zero y).mp
  apply (σ.quot S).ext_dual
  intro l
  have he : S.proj.dual l = 0 := by
    apply hf
    apply π.dual_ext
    intro x
    rw [eval_dual, eval_dual, eval_dual, (S.proj_eq_zero _).mpr (f.mem_range_self x)]
    simp
  rw [map_zero, ← eval_dual, he]; simp

end Hom

lemma SES.dual {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) : SES p.dual i.dual where
  injective := p.dual_injective_iff.mpr h.surjective
  surjective := i.dual_surjective_iff.mpr h.injective
  exact l := by
    rw [← Hom.mem_range, Hom.mem_range_dual, ← h.range_eq_ker]
    constructor
    · rintro he _ ⟨x,rfl⟩
      rw [Hom.coe_toLinearMap, ← Hom.eval_dual, he]
      simp
    · intro hl
      apply π.dual_ext
      intro x
      rw [Hom.eval_dual, hl _ (i.mem_range_self x)]
      simp

variable (G) in
lemma exactOp_dual : ExactOp (fun π : SmRep G => π.dual) where
  zero := subsingleton_dual
  ses h := .inr h.dual.extension

namespace Admissible

lemma dual (h : π.Admissible) : π.dual.Admissible := by
  apply of_isCO
  intro K hK
  have := h K hK.isOpen
  exact Module.Finite.equiv (π.fixedDualEquiv hK).symm

lemma toBidual_surjective (h : π.Admissible) : Function.Surjective π.toBidual :=
  (π.toBidual.injective_iff_surjective h h.dual.dual
    (fun _ hK => by rw [finrank_fixed_dual _ hK, finrank_fixed_dual _ hK])).mp
    π.toBidual_injective

def bidualIso (h : π.Admissible) : π.Iso π.dual.dual :=
  π.toBidual.ofBijective ⟨π.toBidual_injective, h.toBidual_surjective⟩

@[simp] lemma bidualIso_apply (h : π.Admissible) (x : π) :
    h.bidualIso x = π.toBidual x := rfl

lemma isIso_bidual (h : π.Admissible) : π.IsIso π.dual.dual := h.bidualIso.isIso

lemma isIso_dual_iff (hp : π.Admissible) (hs : σ.Admissible) :
    π.dual.IsIso σ.dual ↔ π.IsIso σ :=
  ⟨fun e => (hp.isIso_bidual.trans e.dual).trans hs.isIso_bidual.symm, IsIso.dual⟩

end Admissible

lemma admissible_dual_iff (π : SmRep G) : π.dual.Admissible ↔ π.Admissible :=
  ⟨fun h => h.dual.of_injective π.toBidual_injective, Admissible.dual⟩

namespace Hom

lemma dual_eq_iff {f g : π.Hom σ} : f.dual = g.dual ↔ f = g := by
  refine ⟨fun h => Hom.ext fun x => σ.ext_dual fun l => ?_, fun h => h ▸ rfl⟩
  rw [← f.eval_dual, h, g.eval_dual]

lemma surjective_iff_flip_injective (f : π.Hom σ.dual) (hs : σ.Admissible) :
    Function.Surjective f ↔ Function.Injective f.flip := by
  rw [← dual_injective_iff]
  have e (x : σ) : f.dual (σ.toBidual x) = f.flip x :=
    π.dual_ext fun _ => rfl
  constructor
  · intro h x y he
    exact σ.toBidual_injective (h (by rw [e,e,he]))
  · intro h x y he
    obtain ⟨x,rfl⟩ := hs.toBidual_surjective x
    obtain ⟨y,rfl⟩ := hs.toBidual_surjective y
    rw [e,e] at he
    rw [h he]

lemma bijective_of_injective_flip (f : π.Hom σ.dual) (hs : σ.Admissible)
    (hl : Function.Injective f) (hr : Function.Injective f.flip) : Function.Bijective f :=
  ⟨hl,(f.surjective_iff_flip_injective hs).mpr hr⟩

def dualEquiv (hs : σ.Admissible) : π.Hom σ ≃ₗ[ℂ] σ.dual.Hom π.dual :=
  .ofBijective (dualLinear π σ) (by
    refine ⟨fun _ _ he => dual_eq_iff.mp he, ?_⟩
    intro g
    let f := hs.bidualIso.symm.toHom.comp g.flip
    have he x : σ.toBidual (f x) = g.flip x := hs.bidualIso.apply_symm_apply _
    refine ⟨f, show f.dual = g from ext_eval fun l x => ?_⟩
    rw [eval_dual, ← eval_toBidual, he, eval_flip])

@[simp] lemma dualEquiv_apply (hs : σ.Admissible) (f : π.Hom σ) :
    dualEquiv hs f = f.dual := rfl

end Hom

end OAI.NumberTheory.Langlands.SmRep
