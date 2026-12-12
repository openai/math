module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Periods

/-!
# Descent along an unramified extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Matrix hiding mul_inv_rev
open Arith.Local

variable {p : ℕ} [Fact p.Prime] {B : Subalgebra ℚ_[p] (BD p)}
  {n : Type} [DecidableEq n] [Fintype n]
  {H : Subgroup (GQp p)}

local notation "gm" => GeneralLinearGroup.map
local notation "D" => BD p
local notation "incQ" => (algebraMap ℚ_[p] D)
local notation "incB" => (algebraMap (Qpbar p) D)

lemma extract_sum_mem {R k M ι : Type*} [Monoid R] [Field k] [AddCommGroup M] [Module k M]
    (χ : ι → R →* k) (inj : Function.Injective χ) (S : Submodule k M)
    (s : Finset ι) (m : ι → M) (h : ∀ a, ∑ i ∈ s, χ i a • m i ∈ S)
    (i : ι) (hi : i ∈ s) : m i ∈ S := by
  classical
  induction s using Finset.induction_on generalizing m i with
  | empty => cases hi
  | @insert j s hj ih =>
    have aux (i : ι) (hi : i ∈ s) : m i ∈ S := by
      obtain ⟨b,hb⟩ : ∃ b, χ i b ≠ χ j b := by
        by_contra! e
        exact hj ((inj (DFunLike.ext _ _ e)) ▸ hi)
      have e a := S.sub_mem (h (a*b)) (S.smul_mem (χ j b) (h a))
      have e' (a) : ∑ r ∈ s, χ r a • (χ r b - χ j b) • m r ∈ S := by
        simp only [← smul_assoc, smul_eq_mul]
        specialize e a
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at e
        simp_rw [map_mul, smul_smul, mul_comm (χ j b), ← sub_smul, ← mul_sub] at e
        simpa [Finset.sum_insert hj] using e
      exact (S.smul_mem_iff (sub_ne_zero.mpr hb)).mp (ih _ e' i hi)

    rcases Finset.mem_insert.mp hi with rfl|hi
    · have := h 1
      simp only [map_one,one_smul,Finset.sum_insert hj] at this
      exact (S.add_mem_iff_left (sum_mem aux)).mp this
    exact aux _ hi

variable {ρ : H →* GL n ℚ_[p]}

lemma twistCol_mul (g h : H) (v : n → D) :
    twistCol ρ (g*h) v = twistCol ρ g (twistCol ρ h v) := by
  have e : BD.act g.val ∘ twistCol ρ h v =
      (gm incQ (ρ h)).val *ᵥ (BD.act (g*h).val ∘ v) := by
    ext i
    unfold twistCol
    simp only [Function.comp_apply,mulVec,dotProduct,map_sum,map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg₂ (· * ·) ((BD.act _).commutes _) (BD.act_mul _ _ _).symm
  rw [twistCol,twistCol,e,mulVec_mulVec,map_mul,map_mul,Units.val_mul]

lemma twistCol_one (v : n → D) : twistCol ρ 1 v = v := by
  rw [twistCol,map_one,map_one,Units.val_one,one_mulVec]
  exact funext fun _ => BD.act_one _

lemma descend_col (act : ActStable B)
    (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F]
    (mem : ∀ x : F, incB x ∈ B)
    (v : n → D) (hv : ∀ i, v i ∈ B)
    (fix : ∀ g : H, g.val ∈ F.fixingSubgroup → twistCol ρ g v = v) :
    v ∈ Submodule.span D (fixedCols B ρ) := by
  let f (g : H) : F →ₐ[ℚ_[p]] Qpbar p := g.val.toAlgHom.comp F.val
  have equal (g h) (e : f g = f h) : twistCol ρ g v = twistCol ρ h v := by
    have m : (g⁻¹ * h).val ∈ F.fixingSubgroup := by
      refine (F.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
      change g.val.symm (h.val x) = x
      rw [← show g.val x = h.val x from DFunLike.congr_fun e ⟨x,hx⟩,
        AlgEquiv.symm_apply_apply]
    calc
      _ = twistCol ρ g (twistCol ρ (g⁻¹ * h) v) := by rw [fix _ m]
      _ = _ := by rw [← twistCol_mul,mul_inv_cancel_left]
  choose r hr using fun i : Set.range f => i.property
  let χ (i : Set.range f) := (incB).toMonoidHom.comp i.val.toRingHom.toMonoidHom
  have inj : Function.Injective χ := fun _ _ e =>
    Subtype.ext (AlgHom.ext fun x => (incB).injective (DFunLike.congr_fun e x))
  let := Fintype.ofFinite (Set.range f)
  let id₀ : Set.range f := ⟨_,1,rfl⟩
  have k (i : Set.range f) (x : F) : (r i).val (x : Qpbar p) = i.val x := DFunLike.congr_fun (hr i) x
  rw [← twistCol_one (ρ := ρ) v, ← equal (r id₀) 1 (hr _)]
  refine extract_sum_mem χ inj _ Finset.univ (fun i => twistCol ρ (r i) v)
    (fun a => Submodule.subset_span ?_) id₀ (Finset.mem_univ _)
  constructor
  · intro j
    rw [Finset.sum_apply]
    refine sum_mem fun i _ => mul_mem ?_ (twistCol_mem act _ hv j)
    change incB (i.val a) ∈ B
    rw [← k,← BD.act_alg]
    exact act _ (mem _)
  · intro g
    let t (i : Set.range f) : Set.range f := ⟨_,g * r i,rfl⟩
    have te (i : Set.range f) (x : F) : (t i).val x = g.val (i.val x) := by rw [← k i]; rfl
    rw [twistCol_sum]
    apply Fintype.sum_bijective t
    · exact Finite.injective_iff_bijective.mp fun _ _ e =>
        Subtype.ext (AlgHom.ext fun x => g.val.injective (by rw [← te,← te,e]))
    · intro i
      rw [twistCol_smul,← twistCol_mul,← equal (r (t i)) (g*r i) (hr (t i))]
      change BD.act _ (incB (i.val a)) • _ = _
      rw [BD.act_alg, ← te]
      rfl

open IntermediateField

theorem BTrivial.of_unram (reg : ConstRegular B) (act : ActStable B)
    {U : Subgroup (GQp p)} (o : IsOpen (U : Set (GQp p))) (le : U ≤ H)
    (h : H ⊓ inertia p ≤ U)
    (ht : BTrivial B (ρ ∘ Subgroup.inclusion le)) : BTrivial B ρ := by
  let T := U ⊔ inertia p
  have iU : U ≤ T := le_sup_left
  have iI : inertia p ≤ T := le_sup_right
  have op := T.isOpen_of_mem_nhds
    (Filter.mem_of_superset (o.mem_nhds U.one_mem) iU)
  have := fixedFinite op
  have mem (a : fixedField T) : incB a ∈ B :=
    reg.mem_alg _ ((mem_unram p).mpr fun g hg =>
      (mem_fixedField_iff _ _).mp a.property g (iI hg))
  refine BTrivial.of_span reg (ht.span_cols.trans ?_) o le (ht.mono (le_enlarge _))
  rw [Submodule.span_le]
  rintro v ⟨hv,fix⟩
  refine descend_col act _ mem v hv (fun g hg => fix ⟨g.val,?_⟩)
  rw [fixedEq op] at hg
  obtain ⟨x,hx,y,hy,e⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  rw [← e]
  have : y ∈ H := (H.mul_mem_cancel_left (le hx)).mp (e.symm ▸ g.property)
  exact U.mul_mem hx (h ⟨this,hy⟩)

end OAI.NumberTheory.Transcendence.Deep
