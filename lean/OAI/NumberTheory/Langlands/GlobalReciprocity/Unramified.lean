module

public import OAI.NumberTheory.Langlands.GlobalReciprocity
import OAI.NumberTheory.Langlands.AdeleLevel
import OAI.NumberTheory.Langlands.FinitePlace

/-!
# Unramified characters
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalReciprocity

open GroupTheory.Langlands

open Topology Filter

variable {F : Type} [Field F] [NumberField F] {A : Type*} [CommGroup A]
  [TopologicalSpace A] [T2Space A]

private theorem kill_level (φ : IdeleClass F →ₜ* A)
    (h : ∀ (v : Place F), ∀ x ∈ v.ringUnits, φ (IdeleClass.single v x) = 1)
    (x : IdeleClass F) (hx : x ∈ IdeleClass.level ∅) : φ x = 1 := by
  classical
  obtain ⟨x,hx',rfl⟩ := IdeleClass.mem_level.mp hx
  let y := Idele.equiv F x
  let ψ := (φ.comp (IdeleClass.mk F))
  have tend := ((show Continuous (fun z => ψ ((Idele.equiv F).symm z)) from
    ψ.continuous.comp (Idele.equiv F).symm.continuous).tendsto y).comp
      (RestrictedProduct.tendsto_mulCut y)
  rw [← (Idele.equiv F).symm_apply_apply x]
  refine isClosed_singleton.mem_of_tendsto tend (Eventually.of_forall ?_)
  intro t
  change ψ ((Idele.equiv F).symm (RestrictedProduct.mulCut (t : Set _) y)) = 1
  induction t using Finset.induction with
  | empty => simp
  | @insert v t hv ih =>
    rw [Finset.coe_insert,RestrictedProduct.mulCut_insert hv,map_mul,map_mul,ih,mul_one]
    have e : ψ (Idele.single v (x v)) = 1 := by
      change φ (IdeleClass.mk F _) = _
      rw [IdeleClass.mk_single]
      exact h _ _ (Idele.mem_level.mp hx' v (Set.notMem_empty _))
    exact e

/-- An everywhere finitely unramified torsion-free abelian character is trivial. -/
theorem trivial_unramified [LocalReciprocity] [GlobalReciprocity] [IsMulTorsionFree A]
    (χ : AbsGal F →ₜ* A)
    (h : ∀ (v : FinPlace F), ∀ g ∈ AbsGal.inertia v.Comp, χ (v.loc.galMap g) = 1)
    (σ : AbsGal F) : χ σ = 1 := by
  let f := TopAb.lift χ
  have loc (v : Place F) (x) (hx : x ∈ v.ringUnits) :
      f (artGlobal F (IdeleClass.single v x)) = 1 := by
    obtain ⟨g,hg⟩ := TopAb.surjective_mk _ (artLocal _ x)
    unfold f
    rw [artGlobal_single, ← hg, TopAb.map_mk, TopAb.lift_mk]
    cases v with
    | finite v =>
      apply h v
      rw [AbsGal.mem_inertia, ← Multiplicative.toAdd.injective.eq_iff,
        LocalReciprocity.degree_artLocal _ x g hg.symm, (v.mem_ringUnits_iff_ordHom _).mp hx]
      simp
    | infinite v =>
      let K := (Place.infinite v).Comp
      have := AbsGal.finite_arch K
      apply pow_left_injective (Nat.card_pos (α := AbsGal K)).ne'
      dsimp only
      rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one, one_pow]
  let H := f.toMonoidHom.ker
  have op : IsOpen (H : Set (TopAb (AbsGal F))) := by
    apply H.isOpen_of_mem_nhds (g := artGlobal F 1)
    refine mem_of_superset ((isOpenQuotientMap_artGlobal F).isOpenMap.image_mem_nhds
      ((IdeleClass.isOpen_level ∅).mem_nhds (Subgroup.one_mem _))) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact kill_level (f.comp (artGlobal F)) loc x hx
  have := H.quotient_finite_of_isOpen op
  have nz : H.index ≠ 0 := Nat.card_pos.ne'
  rw [← TopAb.lift_mk]
  apply pow_left_injective nz
  dsimp only
  rw [← map_pow,one_pow]
  exact H.pow_index_mem _

end OAI.NumberTheory.Langlands.GlobalReciprocity
