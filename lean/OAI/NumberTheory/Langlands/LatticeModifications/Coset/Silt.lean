module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw

/-! Reduction of lattices to the quotient pair. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coset

variable {n : ℕ} {E : Type} {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  (I : Ideal R)

variable (A) in
abbrev Sand : Type := A ⧸ I.comap (algebraMap A R)
variable (A) in
abbrev sand : A →+* Sand A I := Ideal.Quotient.mk _

lemma sand_eq (a : A) :
    Ideal.Quotient.mk I (algebraMap A R a) =
      algebraMap (Sand A I) (R ⧸ I) (sand A I a) := by rfl

lemma sand_inj : Function.Injective (algebraMap (Sand A I) (R ⧸ I)) := by
  rw [injective_iff_map_eq_zero]
  rintro x h
  obtain ⟨a,rfl⟩ := (Ideal.Quotient.mk_surjective (I := I.comap (algebraMap A R))) x
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  exact h

def silt : Coset n E A R → Coset n E (Sand A I) (R ⧸ I) :=
  map _ _ (sand_eq I)

lemma close_silt (h : IsLocalHom (sand A I)) (x y : Coset n E A R) :
    Close I x y ↔ (silt I x).sub = (silt I y).sub := by
  cases x with | mk g =>
  cases y with | mk f =>
  rw [(sub_injective (sand_inj I)).eq_iff,close_mk,silt,map_mk,map_mk,mk_eq_mk]
  refine Iff.trans ?_ (Step.surjective_map_gauge Ideal.Quotient.mk_surjective h).exists.symm
  refine exists_congr fun a => ?_
  rw [Gauge.Congr,map_mul]
  rfl


lemma silt_le (x : Gauge n E R) :
    (∀ e i j, ∃ a : A, (x e).val i j - algebraMap A R a ∈ I) ↔
    ∀ e, (silt I (mk A x)).sub e ≤ (silt I (mk A 1)).sub e := by
  refine forall_congr' (fun e => ?_)
  rw [silt,map_mk,map_mk, map_one,sub_mk,sub_mk,Columns.span_le_iff]
  simp only [Pi.one_apply,Units.val_one,one_mul,
    ← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero,sand_eq]
  constructor
  · intro h
    choose a ha using h
    exact ⟨Matrix.of fun i j => sand A I (a i j), Matrix.ext fun i j => (ha i j).symm⟩
  · rintro ⟨D,hD⟩ i j
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (D i j)
    refine ⟨a,?_⟩
    rw [show sand A I a = _ from ha]
    exact congrArg (fun M => M i j) hD.symm

lemma silt_close_one (h : IsLocalHom (sand A I)) (x : Gauge n E R) :
    Close I (mk A x) (mk A 1) ↔
    (∀ e i j, ∃ a : A, (x e).val i j - algebraMap A R a ∈ I) ∧
    (∀ e i j, ∃ a : A, (x⁻¹ e).val i j - algebraMap A R a ∈ I) := by
  rw [close_silt I h,silt_le,silt_le,funext_iff,← forall_and]

  refine forall_congr' fun e => ?_
  rw [le_antisymm_iff]
  apply and_congr_right'
  simp only [silt,map_mk,map_inv,map_one,sub_mk,Columns.span_le_iff,Pi.one_apply,
    Pi.inv_apply,Units.val_one,one_mul]

  refine exists_congr fun _ => ⟨fun he => ?_, fun he => by rw [he,Units.mul_inv]⟩
  rw [← mul_one (((Gauge.map (Ideal.Quotient.mk I)) x e)⁻¹.val),← he,
    ← mul_assoc,Units.inv_mul,one_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Coset
