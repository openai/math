module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Odd
public import OAI.NumberTheory.Transcendence.Arith.Artin.Line
public import OAI.NumberTheory.Transcendence.Arith.Artin.Blocks
public import OAI.NumberTheory.Transcendence.Arith.Relative
import Mathlib.RingTheory.Flat.Basic

/-!
# Galois induction and parity

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField

variable {K L F : IntermediateField ℚ ℂ}

abbrev inclusion_GK (h : K ≤ L) :=
  Subgroup.inclusion (GK_antitone h)

theorem injective_inclusion_GK (h : K ≤ L) : Function.Injective (inclusion_GK h) :=
  Subgroup.inclusion_injective _

theorem continuous_inclusion_GK (h : K ≤ L) : Continuous (inclusion_GK h) :=
  continuous_subtype_val.subtype_mk _

theorem range_inclusion_GK (h : K ≤ L) : (inclusion_GK h).range = GKrel K L := by
  ext g; exact ⟨fun ⟨t,e⟩ => e ▸ t.prop, fun hg => ⟨⟨g,hg⟩,rfl⟩⟩

/-- As a subgroup. -/
abbrev toGKrel (h : K ≤ L) : GK L →* GKrel K L :=
  (inclusion_GK h).codRestrict _ (fun g => g.prop)

theorem continuous_toGKrel (h : K ≤ L) : Continuous (toGKrel h) :=
  (continuous_inclusion_GK h).subtype_mk _

theorem surjective_toGKrel (h : K ≤ L) : Function.Surjective (toGKrel h) :=
  fun g => ⟨⟨g.val,g.prop⟩,rfl⟩

theorem Arith.CFT.GalChar.toArtin_baseChange (χ : CFT.GalChar K) (h : K ≤ L) :
    (χ.baseChange h).toArtin = χ.toArtin.res h := rfl

namespace Artin

variable {k : Type} [Field k]

@[simp] theorem dim_res (A : Artin k (GK K)) (h : K ≤ L) : (A.res h).dim = A.dim := rfl

@[simp] theorem res_res (A : Artin k (GK K)) (h : K ≤ L) (h' : L ≤ F) :
    (A.res h).res h' = A.res (h.trans h') := rfl

@[simp] theorem res_refl (A : Artin k (GK K)) : A.res le_rfl = A := rfl

section Ind

variable [NumberField L] (A A' : Artin k (GK L)) (B : Artin k (GK K)) (h : K ≤ L)

theorem dim_ind [NumberField K] : letI := incAlg h
    (A.ind h).dim = Module.finrank K L * A.dim := by
  let := incAlg h
  rw [ind, dim_coind _ _ _ (injective_inclusion_GK h), range_inclusion_GK, index_GKrel h]

theorem dim_overQ :
    A.overQ.dim = Module.finrank ℚ L * A.dim := by
  rw [overQ, ind, dim_coind _ _ _ (injective_inclusion_GK bot_le), range_inclusion_GK]
  congr 1
  rw [GKrel, ← Subgroup.relIndex, GK_bot, Subgroup.relIndex_top_right, index_GK]


abbrev homFromInd : (A.ind h).Hom B ≃ₗ[k] A.Hom (B.res h) :=
  A.homFromCoind B _ (isOpenMap_inclusion_GK h) (continuous_inclusion_GK h) (injective_inclusion_GK h)

abbrev homToInd : B.Hom (A.ind h) ≃ₗ[k] (B.res h).Hom A :=
  A.homToCoind B _ (isOpenMap_inclusion_GK h) (continuous_inclusion_GK h)

theorem pair_ind_left : (A.ind h).pair B = A.pair (B.res h) :=
  (A.homFromInd B h).finrank_eq

theorem pair_ind_right : B.pair (A.ind h) = (B.res h).pair A :=
  (A.homToInd B h).finrank_eq

theorem le_ker_ind (e : L ≤ F) [(GKrel K F).Normal] (hk : GKrel L F ≤ A.ρ.ker) :
    GKrel K F ≤ (A.ind h).ρ.ker :=
  le_ker_coind _ _ _ _ (fun g hg => ⟨⟨g,GK_antitone e hg⟩,hk hg,rfl⟩)

variable {B} in
theorem det_post_ind (T : B.Hom B) :
    LinearMap.det ((A.ind h).post T) =
      LinearMap.det (A.post (B.homComp B _ (continuous_inclusion_GK h) T)) :=
  det_post_coind _ _ _ _ _ (injective_inclusion_GK h)

theorem character_ind_eq :
    (A.ind h).character = induce _ (isOpenMap_inclusion_GK h) A.character :=
  character_coind_eq _ _ _ (injective_inclusion_GK h)


variable {A A'} in
theorem character_ind_congr (e : A.character = A'.character) :
    (A.ind h).character = (A'.ind h).character := by
  rw [character_ind_eq, character_ind_eq, e]

theorem character_prod_ind :
    ((A.prod A').ind h).character = (A.ind h).character + (A'.ind h).character := by
  rw [character_ind_eq, character_prod, map_add, character_ind_eq, character_ind_eq]

theorem character_ind_baseChange (k' : Type) [Field k'] [Algebra k k'] :
    ((A.ind h).baseChange k').character = ((A.baseChange k').ind h).character :=
  character_coind_baseChange _ _ _ _ (injective_inclusion_GK h)

variable [CharZero k]

theorem character_ind_trans [NumberField K] (e : F ≤ K) :
    ((A.ind h).ind e).character = (A.ind (e.trans h)).character :=
  character_coind_trans _ _ _ (continuous_inclusion_GK h) _ _ (continuous_inclusion_GK e)

theorem character_ind_overQ [NumberField K] :
    (A.ind h).overQ.character = A.overQ.character :=
  character_ind_trans _ _ _

theorem character_ind_refl : (A.ind le_rfl).character = A.character :=
  character_coind_id A

theorem character_dual_ind :
    (A.dual.ind h).character = (A.ind h).dual.character :=
  character_dual_coind _ _ _ (continuous_inclusion_GK h)

theorem character_tensor_ind :
    ((A.tensor (B.res h)).ind h).character = ((A.ind h).tensor B).character :=
  character_tensor_coind _ _ _ _ (continuous_inclusion_GK h)


theorem character_toGKrel_ind (W : Artin k (GKrel K L)) :
    ((W.comp _ (continuous_toGKrel h)).ind h).character =
      (W.fromOpen isOpen_GKrel).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_ind_right, pair_fromOpen_right]
  exact pair_comp (i.rep.restrict _) W _ (continuous_toGKrel h) (surjective_toGKrel h)

theorem character_triv_ind :
    ((triv k (GK L)).ind h).character =
      (perm k (isOpen_GKrel (K := K) (L := L))).character :=
  character_toGKrel_ind h (triv k _)

end Ind

section Odd

variable [NumberField K] [IsTotallyReal K] (A B : Artin k (GK K))

theorem isOdd_iff_acts :
    A.IsOdd ↔ ∀ g, A.Acts (archConjK K g) (-1) := by simp only [acts_neg_one, IsOdd]

@[simp] theorem isOdd_null : (null k (GK K)).IsOdd := by
  rw [isOdd_iff_acts]; simp

theorem stable_isOdd : Stable (fun A : Artin k (GK K) => A.IsOdd) :=
  ⟨isOdd_null, IsOdd.prod, IsOdd.of_injective⟩

@[simp] theorem isOdd_prod : (A.prod B).IsOdd ↔ A.IsOdd ∧ B.IsOdd :=
  stable_isOdd.prod_iff

variable {A B}

theorem IsOdd.of_mult_pos (h : A.IsOdd) {i : Irr k (GK K)}
    (hm : 0 < A.mult i) : i.rep.IsOdd :=
  stable_isOdd.of_mult_pos h hm


variable (A) in
@[simp] theorem isOdd_baseChange (k' : Type) [Field k'] [Algebra k k'] :
    (A.baseChange k').IsOdd ↔ A.IsOdd := by
  unfold IsOdd
  refine forall_congr' fun g => ?_
  change LinearMap.baseChange k' (A.ρ _) = -1 ↔ _
  rw [← LinearMap.baseChange_one, ← LinearMap.baseChange_neg]
  exact (LinearMap.baseChangeHom_injective k A.V k').eq_iff

theorem IsOdd.baseChange (h : A.IsOdd) (k' : Type) [Field k'] [Algebra k k'] :
    (A.baseChange k').IsOdd :=
  (isOdd_baseChange ..).mpr h

variable [CharZero k]

theorem isOdd_congr (h : A.character = B.character) : A.IsOdd ↔ B.IsOdd :=
  stable_isOdd.congr h

theorem IsOdd.congr (h : A.IsOdd) (e : A.character = B.character) : B.IsOdd :=
  (isOdd_congr e).mp h

variable (A)

@[simp] theorem isOdd_dual : A.dual.IsOdd ↔ A.IsOdd :=
  ⟨fun h => h.dual.congr A.character_dual_dual, fun h => h.dual⟩

@[simp] theorem Irr.isOdd_dual (i : Irr k (GK K)) : i.dual.rep.IsOdd ↔ i.rep.IsOdd :=
  (isOdd_congr (show i.dual.rep.character = i.rep.dual.character from i.dual.character_rep)).trans
    (Artin.isOdd_dual _)

@[simp] theorem Irr.isOdd_ofRep (h : A.Irred) : (ofRep A h).rep.IsOdd ↔ A.IsOdd :=
  isOdd_congr (ofRep A h).character_rep


theorem not_isOdd_triv : ¬(triv k (GK K)).IsOdd := by
  intro h
  have e := LinearMap.congr_fun (h 1) (1 : k)
  change (1:k) = -1 at e
  rw [eq_neg_iff_add_eq_zero, one_add_one_eq_two] at e
  exact two_ne_zero e

variable {A} in
theorem IsOdd.pair_triv (h : A.IsOdd) : (triv k _).pair A = 0 := by
  by_contra hp
  obtain ⟨f,hf⟩ := irred_triv.pair_pos_iff.mp (Nat.pos_of_ne_zero hp)
  exact not_isOdd_triv (h.of_injective f hf)

end Odd

/-- If a character extends the full number of ways, induction is their sum. -/
theorem character_ind_sum
    [NumberField K] [NumberField L] (h : K ≤ L)
    {ι : Type} [Fintype ι] (χ : ι → CFT.GalChar K) (θ : CFT.GalChar L)
    (hχ : ∀ i, (χ i).baseChange h = θ)
    (hi : Function.Injective χ)
    (hd : letI := incAlg h; Fintype.card ι = Module.finrank K L) :
    (θ.toArtin.ind h).character = ∑ i, (χ i : GK K → qbar) := by
  let := incAlg h
  rw [character_eq_sum_nsmul_of_le _ (fun i => (χ i).toArtin)
    (fun i => (χ i).toArtin_irred) _ (fun _ => 1)]
  · simp
  · intro i
    rw [pair_ind_right, ← CFT.GalChar.toArtin_baseChange, hχ, θ.toArtin_irred.pair_self]
  · rw [dim_ind]
    simp [hd]
  · exact fun i j he => hi ((CFT.Char.character_toArtin_inj ..).mp he)

end Artin

end OAI.NumberTheory.Transcendence
