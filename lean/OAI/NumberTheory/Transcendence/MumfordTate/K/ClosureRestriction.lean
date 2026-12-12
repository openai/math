module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.ClosureDefs

/-!
# Restricting Galois groups along a compositum square
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K.Closure

open Function Groups Groups.RSys

/-! ## Restriction on Galois groups -/

open IntermediateField in
lemma restriction_aux {R S : Type} [Field R] [Field S] [Algebra R S]
    (F L D M : IntermediateField R S) (hfl : F ≤ L) (hfd : F ≤ D)
    (hdm : D ≤ M) (hlm : L ≤ M)
    (hjoin : D ⊔ L = M) (hmeet : D ⊓ L = F) :
    letI := (inclusion hfl).toAlgebra
    letI := (inclusion hdm).toAlgebra
    FiniteDimensional F L → FiniteDimensional D M → Normal F L → IsGalois D M →
    ∃ e : Gal(M/D) ≃* Gal(L/F),
      ∀ σ x, (e σ x).val = (σ ⟨x.val, hlm x.prop⟩).val := by
  let := (inclusion hfl).toAlgebra
  let := (inclusion hdm).toAlgebra
  intro _ _ _ _
  let : Algebra F D := (inclusion hfd).toAlgebra
  let : Algebra F M := (inclusion (hfd.trans hdm)).toAlgebra
  let : Algebra L M := (inclusion hlm).toAlgebra
  have : IsScalarTower F D M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F L M := .of_algebraMap_eq fun _ => rfl

  let f := restrictRestrictAlgEquivMapHom F L D M
  have he σ x : algebraMap L M (f σ x) = σ (algebraMap L M x) :=
    (MulSemiringAction.toAlgAut Gal(M/D) F M σ).restrictNormal_commutes L x

  -- Surjective: fixed field of image is F.
  have hb : fixedField f.range = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have : algebraMap L M x ∈ (⊥ : IntermediateField D M) :=
      (IsGalois.mem_bot_iff_fixed _).mpr fun σ => by
        rw [← he, (mem_fixedField_iff _ _).mp hx (f σ) ⟨σ,rfl⟩]
    obtain ⟨d,hd⟩ := mem_bot.mp this
    have he' : d.val = x.val := congrArg Subtype.val hd
    exact mem_bot.mpr ⟨⟨x.val, hmeet ▸ (show x.val ∈ D ⊓ L from
      ⟨he' ▸ d.prop, x.prop⟩)⟩, rfl⟩
  have hs : Surjective f := MonoidHom.range_eq_top.mp <| by
    rw [← fixingSubgroup_fixedField f.range, hb, fixingSubgroup_bot]

  -- Injective: fixed field of kernel contains D and L.
  have : IsScalarTower D M S := .of_algebraMap_eq fun _ => rfl
  let i := IsScalarTower.toAlgHom D M S
  let W := ((fixedField f.ker).map i).restrictScalars R
  have hm : M ≤ W :=
    hjoin ▸ (show D ⊔ L ≤ W from sup_le
      (fun x hx => (fixedField f.ker).map i |>.algebraMap_mem ⟨x,hx⟩) (by
        intro x hx
        let x' : L := ⟨x,hx⟩
        refine (mem_map (fixedField f.ker) (f := i)).mpr ⟨algebraMap L M x', (mem_fixedField_iff _ _).mpr ?_,rfl⟩
        intro σ hσ
        rw [← he, MonoidHom.mem_ker.mp hσ]
        rfl))
  have hi : Injective f := by
    refine (injective_iff_map_eq_one f).mpr fun σ hσ => AlgEquiv.ext fun x => ?_
    obtain ⟨y,hy,e⟩ := (mem_map (fixedField f.ker) (f := i)).mp
      (show x.val ∈ (fixedField f.ker).map i from hm x.prop)
    rw [← show y = x from Subtype.ext e]
    exact (mem_fixedField_iff _ _).mp hy σ hσ

  exact ⟨MulEquiv.ofBijective f ⟨hi,hs⟩, fun σ x => congrArg Subtype.val (he σ x)⟩

open IntermediateField in
lemma ByRestriction.of_sup_inf {F L D M : IntermediateField qbar ℂ}
    (hfl : F ≤ L) (hfd : F ≤ D) (hdm : D ≤ M)
    (hjoin : D ⊔ L = M) (hmeet : D ⊓ L = F)
    [hf : FiniteDimensional F (extendScalars hfl)] [hd : FiniteDimensional D (extendScalars hdm)]
    [hn : Normal F (extendScalars hfl)] [hg : IsGalois D (extendScalars hdm)] :
    ByRestriction F L D M :=
  have hlm : L ≤ M := hjoin ▸ le_sup_right
  ⟨hfl,hdm,hlm, restriction_aux F L D M hfl hfd hdm hlm hjoin hmeet hf hd hn hg⟩

end OAI.NumberTheory.Transcendence.MumfordTate.K.Closure
