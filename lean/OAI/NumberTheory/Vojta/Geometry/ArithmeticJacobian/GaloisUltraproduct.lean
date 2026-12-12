module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import Mathlib.FieldTheory.Normal.Closure

/-!
# Galois action on ultraproducts

For an indexed family N of bounded-degree normal number fields,
there's a finite group acting on the ultraproduct such that:

* every element acts by a sequence of conjugations;
* invariants come from the ultraproduct of ℚ;
* likewise for intermediate invariants (fixed field of those g
  acting trivially on a given ultraproduct of subfields).

Also record the bound on the degree of a normal closure
that we will use to obtain N in the first place.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Module

section Closure

open IntermediateField

variable (F : Type) [Field F] [NumberField F]

private lemma bound_closure :
    finrank ℚ (normalClosure ℚ F ℂ) ≤ finrank ℚ F ^ finrank ℚ F := by
  have hr (σ : F →ₐ[ℚ] ℂ) : finrank ℚ σ.fieldRange = finrank ℚ F :=
    (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq.symm
  have hi : normalClosure ℚ F ℂ =
      ⨆ σ ∈ Finset.univ, (σ : F →ₐ[ℚ] ℂ).fieldRange := by
    simp [normalClosure]
  rw [hi]
  simpa only [hr, Finset.prod_const, Finset.card_univ, AlgHom.card] using
    OAI.NumberTheory.Transcendence.Arith.finrank_iSup_le Finset.univ (fun σ : F →ₐ[ℚ] ℂ => σ.fieldRange)

public structure Closure where
  N : Type
  [field : Field N]
  [nf : NumberField N]
  [galois : IsGalois ℚ N]
  emb : F →+* N
  bound : finrank ℚ N ≤ finrank ℚ F ^ finrank ℚ F

attribute [instance] Closure.field Closure.nf Closure.galois

public lemma exists_closure : Nonempty (Closure F) := by
  let N := normalClosure ℚ F ℂ
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : IsNormalClosure ℚ F N :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hn : Normal ℚ N := IsNormalClosure.normal (K := F)
  have := NumberField.of_module_finite ℚ (↥N)
  exact ⟨{
    N := N
    galois := { to_normal := hn }
    emb :=
      (σ.codRestrict N.toSubalgebra (fun x => σ.fieldRange_le_normalClosure ⟨x, rfl⟩)).toRingHom
    bound := bound_closure F
  }⟩

end Closure

variable {ι : Type} (u : Ultrafilter ι) (N : ι → Type)
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]
local notation "U" => Ultrafield u N

public structure Symmetry where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  [act : MulSemiringAction G U]
  rep : G → ∀ i, N i →+* N i
  smul_mk (g : G) (x) : g • (Ultrafield.mk x : U) = Ultrafield.mk (fun i => rep g i (x i))
  inv {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)] (e : ∀ i, F i →+* N i)
    (x : U) :
    (∀ g : G, (∀ a : Ultrafield u F, g • Ultrafield.map e a = Ultrafield.map e a) → g • x = x) →
    x ∈ Set.range (Ultrafield.map e)

attribute [instance] Symmetry.group Symmetry.fin Symmetry.act

noncomputable section

private abbrev galPi := ∀ i, N i ≃ₐ[ℚ] N i
local notation "P" => galPi N

private def pointwise (f : P) : U →+* U :=
  Ultrafield.map fun i => (f i).toAlgHom.toRingHom

private def hom : P →* (U ≃+* U) :=
  letI : MulSemiringAction P U := {
    smul := fun f => pointwise u N f
    one_smul := by
      rintro x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise _ _ 1 _ = _
      rw [pointwise, Ultrafield.map_mk]
      rfl
    mul_smul := by
      intro f g x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise u N _ _ = pointwise u N f (pointwise u N g _)
      simp only [pointwise, Ultrafield.map_mk]
      rfl
    smul_zero := fun f => map_zero (pointwise u N f)
    smul_add := fun f => map_add (pointwise u N f)
    smul_one := fun f => map_one (pointwise u N f)
    smul_mul := fun f => map_mul (pointwise u N f)
  }
  MulSemiringAction.toRingAut P _

private lemma hom_apply (f : P) (x) :
    hom u N f (Ultrafield.mk x) = Ultrafield.mk (fun i => f i (x i)) :=
  Ultrafield.map_mk _ _

local notation "Raw" => MonoidHom.range (hom u N)

private lemma hom_congr {f g : P} (h : ∀ᶠ i in u, f i = g i) :
    hom u N f = hom u N g := by
  ext x
  obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
  rw [hom_apply, hom_apply]
  exact Ultrafield.mk_eq_mk.mpr (h.mono fun i hi => by rw [hi])

variable [∀ i, IsGalois ℚ (N i)]

private lemma finite_range {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) : Finite Raw := by
  by_contra! h
  let a (k : Fin (r + 1)) : Raw := Infinite.natEmbedding _ k
  choose f hf using fun k => (a k).property
  have : ∀ᶠ i in u, Function.Injective (fun k => f k i) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases he : k = l
    · exact .of_forall fun _ _ => he
    have hn : ¬ ∀ᶠ i in u, f k i = f l i := by
      intro h
      have hm := hom_congr u N h
      rw [hf, hf] at hm
      exact he (Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext hm)))
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hn
    exact hn.mono fun _ h e => False.elim (h e)
  obtain ⟨i, hi⟩ := this.exists
  have h := Nat.card_le_card_of_injective _ hi
  rw [IsGalois.card_aut_eq_finrank, Nat.card_fin] at h
  exact (Nat.not_succ_le_self _ (h.trans (hr i)))

private lemma test_fixing {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field F] [CharZero F] (e : F →+* K) (x : K) :
    ∃ σ : K ≃ₐ[ℚ] K, ∃ y, (∀ z, σ (e z) = e z) ∧ (σ x = x → e y = x) := by
  let T := e.toRatAlgHom.fieldRange
  by_cases hx : x ∈ T
  · obtain ⟨y, hy⟩ := hx
    exact ⟨1, y, fun _ => rfl, fun _ => hy⟩
  rw [← IsGalois.fixedField_fixingSubgroup T] at hx
  change ¬ ∀ σ : T.fixingSubgroup, σ.val x = x at hx
  obtain ⟨σ, hσ⟩ := not_forall.mp hx
  exact ⟨σ, 0, fun z => (T.mem_fixingSubgroup_iff _).mp σ.property _ ⟨z, rfl⟩,
    fun h => False.elim (hσ h)⟩

public lemma exists_symmetry {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) :
    Nonempty (Symmetry u N) := by
  have := finite_range u N hr
  choose f hf using fun g : Raw => g.property
  refine ⟨{
    G := Raw
    fin := Fintype.ofFinite _
    rep := fun g i => (f g i).toAlgHom.toRingHom
    smul_mk := ?_
    inv := ?_
  }⟩
  · intro g x
    change g.val _ = _
    rw [← hf, hom_apply]
    rfl
  · intro F _ _ e x h
    obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
    choose σ y hσ hy using fun i => test_fixing (e i) (x i)
    have hx : hom u N σ (Ultrafield.mk x) = Ultrafield.mk x := by
      refine h ⟨hom u N σ, σ, rfl⟩ (fun a => ?_)
      change hom u N σ _ = _
      obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective a
      simp only [Ultrafield.map_mk, hom_apply, hσ]
    rw [hom_apply, Ultrafield.mk_eq_mk] at hx
    refine ⟨Ultrafield.mk y, ?_⟩
    rw [Ultrafield.map_mk, Ultrafield.mk_eq_mk]
    exact hx.mono hy

end

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
