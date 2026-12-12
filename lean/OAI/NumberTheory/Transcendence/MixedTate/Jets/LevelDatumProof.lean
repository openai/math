module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Stab
import OAI.NumberTheory.Transcendence.Groups.Arith.Neat
import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaSystem
import OAI.NumberTheory.Transcendence.MixedTate.Jets.Special

/-!
# Arithmetic levels: effective freeness from neatness, holomorphicity

Building on commensurability with full level, and isolation of powers of
neat elements. Leads to the level theory theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Analytic Exponential.Siegel Groups Matrix
open scoped Matrix.Norms.Elementwise

variable {g : ℕ}

private lemma frac {τ z : Mat g} (ht : IsSiegel τ) (hz : IsSiegel z)
    [Domains] (b : GL (Idx g) ℂ) (he : conjH b (symH τ) = symH z) :
    let L := W τ * (b⁻¹).val
    IsUnit L.toCols₂ ∧ z = L.toCols₂⁻¹ * L.toCols₁ := by
  -- As frac_intertwine, allowing complex b.
  intro L
  have e := congrArg Units.val (congrFun he deligneI)
  rw [conjH, Units.val_mul, Units.val_mul, Domains.symH_I ht, Domains.symH_I hz] at e
  have hi : L * b.val = W τ := by simp [L, Matrix.mul_assoc]
  have he : L = L.toCols₂ * W z := by
    apply hz.eq_mul_W
    rw [← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [hi, ht.W_C, Matrix.smul_mul]
  rw [he, Matrix.mul_assoc] at hi
  have hu : IsUnit L.toCols₂ := IsUnit.of_mul_eq_one _ (congrArg toCols₂ hi)
  refine ⟨hu, ?_⟩
  rw [show L.toCols₁ = L.toCols₂ * z from congrArg toCols₁ he,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hu)]

private lemma vle_bot {P : Type} [Group P] {H : Subgroup P} : VLe H ⊥ ↔ Finite H := by
  rw [VLe, Subgroup.relIndex_bot_left, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff]
  exact and_iff_right ⟨1⟩

private lemma finite_stab {D : Loc g} (Γ : Level D) (h : VLe Γ (fullLevel D))
    (τ : Dom D) : Finite ↥(Γ ⊓ MulAction.stabilizer _ τ) := by
  have : VLe (Γ ⊓ MulAction.stabilizer _ τ) (fullLevel D ⊓ MulAction.stabilizer _ τ) :=
    (h.trans_le' inf_le_left).inf (VLe.of_le inf_le_right)
  refine vle_bot.mp (this.trans (vle_bot.mpr ?_))
  have hs : ∀ z ∈ ({τ.val} : Set _), IsSiegel z := by
    simpa using τ.prop.1
  have hf := ThetaSpace.finite_between isCompact_singleton hs isCompact_singleton hs
  let U := fullLevel D ⊓ MulAction.stabilizer _ τ
  choose f hf' using fun e : U => mem_fullLevel.mp e.prop.1
  have : (Set.range f).Finite := hf.subset (by
    rintro _ ⟨e, rfl⟩
    exact ⟨_, rfl, (hf' e τ).symm.trans (congrArg Subtype.val e.prop.2)⟩)
  have := this.to_subtype
  refine Finite.of_injective (Set.rangeFactorization f) ?_
  intro e d h
  have : f e = f d := congrArg Subtype.val h
  exact Subtype.ext (Equiv.ext fun z => Subtype.ext (by rw [hf', hf', this]))

namespace Adapter

variable [Domains] {n : Type} [Fintype n] [DecidableEq n]
  {G : Subgroup (GL n ℂ)} {x : HMap n} (A : Adapter G x g) {Γ : Subgroup G}

open MatrixAnalytic in
private lemma hol {e} (he : e ∈ A.level Γ) (t) : HolAt e t := by
  obtain ⟨a, -, he⟩ := he
  obtain ⟨b, hb⟩ : A.M.left.hom a ∈ A.M.right.hom.range := by
    rw [A.M.right.range.trans A.M.left.range.symm]
    exact ⟨a, rfl⟩
  have he' := fun τ => frac τ.prop.1 (e τ).prop.1 b.val
    ((Domains.ident_conj A τ _ a.prop b.prop
      (by rw [CentralProj.proj_coe, CentralProj.proj_coe, hb])).mp (he τ))
  let L := fun z => W z * (b.val⁻¹).val
  let f := fun z => (L z).toCols₂⁻¹ * (L z).toCols₁
  have h : AnalyticAt ℂ L t.val := (analyticAt_W _).matrix_mul analyticAt_const
  have hf : HolAt f t.val := holAt_of_analyticAt
    ((h.toCols₂.matrix_inv (he' t).1).matrix_mul h.toCols₁)
  have : HolAt (Subtype.val ∘ e) t := by
    rw [show Subtype.val ∘ e = f ∘ Subtype.val from funext fun τ => (he' τ).2]
    exact hf.comp regAt_subtype_val
  exact this.subtype_mk _

variable [Arith.Hermite]

private theorem good (ha : Arithmetic Γ) (hf : ActionFree G x Γ) :
    GoodLevel A.D (A.level Γ) where
  commensurable := A.level_comm ha
  hol _ := A.hol
  free := by
    rintro e ⟨a, hg, he⟩ τ ht
    refine Equiv.ext fun t => A.ident.injective (Subtype.ext ?_)
    rw [← he]
    exact hf _ hg _ (A.ident τ).prop (by rw [he, ht]) _ (A.ident t).prop
  cm := by
    rintro e ⟨a, hg, he⟩ τ ht
    rw [Domains.ident_cm A _, ← he]
    exact Domains.torus_conj (mem_subpoints.mp (ha.rational hg)) ((Domains.ident_cm _ _).mp ht)

include A

private theorem free (ha : Arithmetic Γ) (hn : Neat Γ) : ActionFree G x Γ := by
  intro a hg y hy hy' z hz
  let b := Set.BijOn.equiv _ (conjH_bijOn_self a.prop
    ((mem_subpoints.mp (ha.rational hg)).of_rat ℝ) hy (hy'.symm ▸ hy))
  let e : Equiv.Perm (Dom A.D) :=
    A.ident.toEquiv.trans (b.trans A.ident.symm.toEquiv)
  have he (t) : conjH a.val (A.ident t).val = (A.ident (e t)).val :=
    (congrArg Subtype.val (A.ident.apply_symm_apply (b (A.ident t)))).symm
  let t := A.ident.symm ⟨y, hy⟩
  have hf : e t = t := A.ident.injective (Subtype.ext (by
    rw [← he, show A.ident t = _ from A.ident.apply_symm_apply _]
    exact hy'))
  let S := A.level Γ ⊓ MulAction.stabilizer _ t
  have : Finite S := finite_stab _ (A.level_comm ha).vle t
  let m := Nat.card S
  have hm : 0 < m := Nat.card_pos
  have he' : e ^ m = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨e, ⟨a, hg, he⟩, hf⟩ : S)))
  have hepow (τ) (k : ℕ) :
      conjH (a.val ^ k) (A.ident τ).val = (A.ident ((e ^ k) τ)).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', conjH_mul, ih, he, pow_succ', Equiv.Perm.mul_apply]
  have hp := hepow (A.ident.symm ⟨z, hz⟩) m
  rw [he', Equiv.Perm.one_apply, A.ident.apply_symm_apply] at hp
  change conjH _ z = z at hp
  funext s
  rw [conjH, mul_inv_eq_iff_eq_mul, ← Subgroup.mem_centralizer_singleton_iff]
  apply (hn _ hg).mem_of_pow_mem (zClosed_centralizer _) hm
  rw [Subgroup.mem_centralizer_singleton_iff, ← mul_inv_eq_iff_eq_mul]
  exact congrFun hp s

end Adapter

public theorem assemblyStepLevelDatum [Arith.Hermite] [Domains] [Models] :
    LevelDatumTheory where
  good A _ := A.good
  neat A _ := A.free
  special A _ ha hf _ _ hm :=
    A.specialFacts _ (A.good ha hf) hm ha.rational

end OAI.NumberTheory.Transcendence.MixedTate.Jets
