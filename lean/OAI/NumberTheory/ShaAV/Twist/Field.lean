module

public import OAI.NumberTheory.ShaAV.Twist.Basic

/-!
# Fields of definition

For smooth points and a number field base, there is a minimal field of definition
(over any larger field). Its fixing subgroup is the stabilizer, so relative degree
is orbit size.

Also: finite orbit implies smoothness in the presence of coordinates, and the same
holds after twisting.

Adapted from `ShaFiniteness.Twist.Field`.
-/

@[expose] public section
noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

variable {F K L : Amb} {X Y : Type*} {x y : X}

namespace Action

variable (A : Action F X)

lemma mem_orbit : y ∈ A.orbit K x ↔ ∃ g : fixer F, Fixes g.val K ∧ A.act g x = y :=
  Iff.rfl

lemma self_mem_orbit (K : Amb) (x : X) : x ∈ A.orbit K x :=
  ⟨1, Fixes.one _, act_one ..⟩

lemma act_mem_orbit (g : fixer F) (hg : Fixes g.val K) (h : y ∈ A.orbit K x) :
    A.act g y ∈ A.orbit K x := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨g*i, hg.mul hi, A.act_mul ..⟩

lemma orbit_mono (h : K ≤ L) : A.orbit L x ⊆ A.orbit K x := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, hg.mono h, rfl⟩

lemma orbit_subset_F : A.orbit K x ⊆ A.orbit F x := by
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g, g.property, rfl⟩

lemma card_orbit_pos (h : (A.orbit K x).Finite) : 0 < (A.orbit K x).ncard :=
  (Set.ncard_pos h).mpr ⟨x, A.self_mem_orbit ..⟩

variable {A}

lemma Defined.orbit_factor (hx : A.Defined L x) :
    ∃ f : (L →ₐ[ℚ] ℂ) → X, A.orbit K x ⊆ Set.range f := by
  have : Nonempty X := ⟨x⟩
  have h : Function.FactorsThrough (fun g => A.act g x) (fun g => embC L g.val) :=
    fun _ _ he => hx.act_congr (mem_fixer_iff.mp (embC_eq.mp he))
  obtain ⟨f, he⟩ := (Function.factorsThrough_iff _).mp h
  refine ⟨f, ?_⟩
  rintro _ ⟨g, _, rfl⟩
  exact ⟨_, (congrFun he g).symm⟩

lemma Smooth.finite_orbit (hx : A.Smooth x) (K : Amb) : (A.orbit K x).Finite := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨f, hf⟩ := hx.orbit_factor (K := K)
  exact (Set.finite_range f).subset hf

lemma Defined.card_orbit_le [NumberField L] (hx : A.Defined L x) (K : Amb) :
    (A.orbit K x).ncard ≤ finrank ℚ L := by
  obtain ⟨f, hf⟩ := hx.orbit_factor (K := K)
  refine (Set.ncard_le_ncard hf (Set.finite_range f)).trans ?_
  rw [← AlgHom.card ℚ L ℂ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.image_univ]
  exact Set.ncard_image_le Set.finite_univ

variable (A)

/-- Stabilizer as subgroup of all automorphisms. -/
def stabilizer (x : X) : Subgroup AutC where
  carrier := {g | ∃ h : Fixes g F, A.act ⟨g,h⟩ x = x}
  one_mem' := ⟨Fixes.one _, A.act_one _⟩
  mul_mem' := by
    rintro g i ⟨h, hg⟩ ⟨h', hi⟩
    exact ⟨h.mul h', (A.act_mul ⟨g,h⟩ ⟨i,h'⟩ x).trans (by rw [hi,hg])⟩
  inv_mem' := by
    rintro g ⟨h, hg⟩
    exact ⟨h.inv, A.act_injective ⟨g,h⟩ ((A.act_act_inv ..).trans hg.symm)⟩

lemma mem_stabilizer (g : fixer F) :
    g.val ∈ A.stabilizer x ↔ A.act g x = x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.property, h⟩⟩

lemma inv_mul_mem_stabilizer (g h : fixer F) :
    (g⁻¹ * h).val ∈ A.stabilizer x ↔ A.act g x = A.act h x := by
  rw [mem_stabilizer, act_mul, ← (A.act_injective g).eq_iff, act_act_inv, eq_comm]

lemma fixer_le_stabilizer :
    fixer K ≤ A.stabilizer x ↔ F ≤ K ∧ A.Defined K x := by
  refine ⟨fun h => ⟨fixer_le.mp (fun _ hg => ?_),
    fun g hg => (A.mem_stabilizer g).mp (h hg)⟩, ?_⟩
  · obtain ⟨h', _⟩ := h hg
    exact h'
  · rintro ⟨h, hx⟩ g hg
    exact ⟨fixer_le.mpr h hg, hx ⟨g,_⟩ hg⟩

lemma ncard_orbit (h : F ≤ K) (x : X) :
    (A.orbit K x).ncard = (A.stabilizer x).relIndex (fixer K) := by
  have : A.orbit K x = Set.range (fun g => A.act (incl h g) x) :=
    Set.ext fun _ => ⟨fun ⟨g,hg,e⟩ => ⟨⟨g.val,hg⟩,e⟩,
      fun ⟨g,e⟩ => ⟨incl h g,g.property,e⟩⟩
  rw [this, ← Nat.card_coe_set_eq]
  exact (index_range ((A.stabilizer x).subgroupOf (fixer K)) _
    (fun g i => (A.inv_mul_mem_stabilizer (incl h g) (incl h i)).symm)).symm

lemma le_field (K : Amb) (x : X) : K ≤ A.field K x :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun h => le_iInf fun _ => h

lemma base_le_field (K : Amb) (x : X) : F ≤ A.field K x :=
  le_iInf fun _ => le_iInf fun h => le_iInf fun _ => le_iInf fun _ => h

variable {A}

lemma Defined.field_le (hx : A.Defined L x) (hF : F ≤ L) (hK : K ≤ L) :
    A.field K x ≤ L :=
  iInf_le_of_le L (iInf_le_of_le hF (iInf_le_of_le hK (iInf_le _ hx)))

namespace Smooth

variable [NumberField F]

lemma numberField_field (hx : A.Smooth x) (K : Amb) [NumberField K] :
    NumberField (A.field K x) := by
  obtain ⟨L, _, hx⟩ := hx
  refine numberField_mono (L := F ⊔ K ⊔ L) ?_
  exact (hx.mono le_sup_right).field_le
    (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left)

lemma fixer_field (hx : A.Smooth x) (K : Amb) :
    fixer (A.field K x) = fixer K ⊓ A.stabilizer x := by
  obtain ⟨L, _, hx⟩ := hx
  let P := invariants (A.stabilizer x)
  have e : fixer P = A.stabilizer x :=
    fixer_invariants _ (F ⊔ L)
      (A.fixer_le_stabilizer.mpr ⟨le_sup_left, hx.mono le_sup_right⟩)
  obtain ⟨hF, hd⟩ := A.fixer_le_stabilizer.mp e.le
  suffices A.field K x = K ⊔ P by rw [this, fixer_sup, e]
  refine le_antisymm ((hd.mono le_sup_right).field_le (hF.trans le_sup_right) le_sup_left) ?_
  exact le_iInf fun _ => le_iInf fun h => le_iInf fun h' => le_iInf fun h'' =>
    sup_le h' (invariants_le (A.fixer_le_stabilizer.mpr ⟨h, h''⟩))

lemma fixes_field_iff (hx : A.Smooth x) (g : fixer F) :
    Fixes g.val (A.field K x) ↔ Fixes g.val K ∧ A.act g x = x := by
  rw [← mem_fixer, hx.fixer_field, ← A.mem_stabilizer]
  rfl

lemma defined_field (hx : A.Smooth x) (K : Amb) : A.Defined (A.field K x) x :=
  fun g hg => ((hx.fixes_field_iff g).mp hg).2

lemma field_le (hx : A.Smooth x) :
    A.field K x ≤ L ↔ F ≤ L ∧ K ≤ L ∧ A.Defined L x :=
  ⟨fun h => ⟨(A.base_le_field ..).trans h, (A.le_field ..).trans h, (hx.defined_field K).mono h⟩,
    fun h => h.2.2.field_le h.1 h.2.1⟩

lemma finrank_field [NumberField K] (hx : A.Smooth x) (h : F ≤ K) :
    finrank ℚ (A.field K x) = (A.orbit K x).ncard * finrank ℚ K := by
  have := hx.numberField_field K
  rw [A.ncard_orbit h, ← index_fixer, ← index_fixer, hx.fixer_field K,
    ← Subgroup.relIndex_mul_index (H := fixer K ⊓ _) inf_le_left,
    Subgroup.inf_relIndex_left]

end Smooth

/-- Smoothness can be detected by finiteness of orbit, even after base change
to the algebraic numbers. -/
def Modest (A : Action F X) : Prop :=
  ∀ x, (A.orbit alg x).Finite → A.Smooth x

lemma Modest.smooth (hm : A.Modest) [NumberField K] (h : (A.orbit K x).Finite) :
    A.Smooth x :=
  hm _ (h.subset (A.orbit_mono (le_alg _)))

lemma modest_of_coord [NumberField F] {ι : Type*} [Finite ι]
    (coord : X → ι → ℂ) (inj : Function.Injective coord)
    (cov : ∀ g x i, coord (A.act g x) i = g.val (coord x i)) : A.Modest := by
  intro x hx
  have h (i) : coord x i ∈ alg :=
    mem_alg_of_finite_orbit (hx.image (fun y => coord y i)) fun g hg =>
      ⟨_, ⟨⟨g,hg.mono (le_alg F)⟩, hg, rfl⟩, cov _ x i⟩
  choose K hK hmem using fun i => exists_numberField (h i)
  refine ⟨⨆ i, K i, inferInstance, fun g hg => inj (funext fun i => ?_)⟩
  rw [cov, hg _ ((le_iSup K i) (hmem i))]

lemma modest_rest_iff [NumberField K] (h : F ≤ K) :
    (A.rest h).Modest ↔ A.Modest := by
  have he (x) : (A.rest h).orbit alg x = A.orbit alg x :=
    Set.ext fun _ => ⟨fun ⟨g,hg,e⟩ => ⟨incl h g,hg,e⟩,
      fun ⟨g,hg,e⟩ => ⟨⟨_, hg.mono (le_alg K)⟩,hg,e⟩⟩
  simp only [Modest, he, smooth_rest_iff]

lemma modest_of_injective {B : Action F Y} (hm : B.Modest) (f : X → Y)
    (inj : Function.Injective f) (hf : ∀ g x, f (A.act g x) = B.act g (f x)) :
    A.Modest := by
  intro x hx
  have sub : B.orbit alg (f x) ⊆ f '' A.orbit alg x := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g,hg,rfl⟩, hf g x⟩
  obtain ⟨K, _, hd⟩ := hm _ ((hx.image f).subset sub)
  exact ⟨K, inferInstance, fun g hg => inj ((hf g x).trans (hd g hg))⟩

end Action

lemma Twist.modest [AddCommGroup X] {A : GAction F X} (T : Twist A) (hm : A.Modest) :
    T.Modest := by
  intro x hx
  apply T.smooth_iff.mpr
  apply hm x
  apply hx.subset
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g,hg,by rw [T.act_apply, show T.coc g = 0 from T.smooth_zero.alg g hg, zero_add]⟩

end SAV
