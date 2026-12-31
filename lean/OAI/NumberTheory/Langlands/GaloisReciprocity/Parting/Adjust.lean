module

public import OAI.NumberTheory.Langlands.GlobalReciprocity
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.Characters
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

/-!
Prescription on the Galois side.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

open GroupTheory.Langlands

open Set LocalReciprocity GlobalReciprocity

variable {F : Type} [Field F] [NumberField F]

private theorem descend [GlobalReciprocity] (χ : IdeleClass F →ₜ* Circle)
    {n : ℕ} (hn : 0 < n) (h : ∀ c, χ c ^ n = 1) :
    ∃ φ : TopAb (AbsGal F) →ₜ* Circle, IsLocallyConstant φ ∧
      ∀ x, φ (artGlobal F x) = χ x := by
  let R := χ.toMonoidHom.range
  have : Finite R := by
    have root (z : R) : (z.val : ℂ) ∈ Polynomial.nthRootsFinset n 1 := by
      obtain ⟨_, x, rfl⟩ := z
      exact (Polynomial.mem_nthRootsFinset hn _).mpr (congrArg Subtype.val (h x))
    let f : R → _ := fun z ↦ (⟨_, root z⟩ : Polynomial.nthRootsFinset n (1 : ℂ))
    refine Finite.of_injective f (fun _ _ e ↦ Subtype.ext <| Subtype.ext ?_)
    have := congrArg Subtype.val e
    exact this
  let f : IdeleClass F →ₜ* R :=
    ⟨χ.toMonoidHom.rangeRestrict, χ.continuous.subtype_mk _⟩
  obtain ⟨φ, e⟩ := exists_desc f
  let i : R →ₜ* Circle := ⟨R.subtype, continuous_subtype_val⟩
  refine ⟨i.comp φ, ?_, fun x ↦ congrArg Subtype.val (e x)⟩
  exact (IsLocallyConstant.of_discrete i).comp_continuous φ.continuous

private theorem bound {S : Set (FinPlace F)} [Finite S]
    (ψ : (v : S) → AbsGal v.val.Comp →* Circle) (l : ∀ v, IsLocallyConstant (ψ v)) :
    ∃ m : ℕ, 0 < m ∧ ∀ v g, ψ v g ^ m = 1 := by
  have (v : S) : Finite (ψ v).range := (l v).range_finite
  let n v := Nat.card (ψ v).range
  let := Fintype.ofFinite S
  refine ⟨∏ v, n v, Finset.prod_pos (fun _ _ ↦ Nat.card_pos), fun v g ↦ ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ v)
  have h : ψ v g ^ n v = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (ψ v).rangeRestrict g))
  rw [hk, pow_mul, h, one_pow]

public theorem adjust [LocalReciprocity] [GlobalReciprocity] (result : Characters) : Adjust := by
  intro F _ _ S hS ψ l
  have : Finite S := hS
  obtain ⟨m, hm, h⟩ := bound ψ l
  let f (v : S) := TopAb.lift ⟨ψ v, (l v).continuous⟩
  have ef (v : S) (g) : f v (TopAb.mk _ g) = ψ v g := TopAb.lift_mk ..
  have low (v : S) (a) : f v a ^ m = 1 := by
    obtain ⟨g, rfl⟩ := TopAb.surjective_mk _ a
    rw [ef, h]
  obtain ⟨χ, hb, e⟩ := result hm (fun v : S ↦ v.val.toPlace)
    (fun _ _ h ↦ Subtype.ext (Place.finite.inj h)) (fun v ↦ (f v).comp (artLocal _))
    (fun v _ ↦ low v _)
  obtain ⟨φ, lf, eφ⟩ := descend χ (by positivity) hb
  refine ⟨(φ.comp (TopAb.mk _)).toMonoidHom, lf.comp_continuous (TopAb.mk _).continuous, ?_⟩
  intro v g
  change φ (TopAb.mk _ (v.val.loc.galMap g)) = _
  rw [← TopAb.map_mk, ← ef]
  induction TopAb.mk _ g using (denseRange_artLocal v.val.Comp).induction_on with
  | hp => exact isClosed_eq (φ.continuous.comp (TopAb.map _).continuous) (f v).continuous
  | ih x =>
    rw [← artGlobal_single, eφ, e]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
