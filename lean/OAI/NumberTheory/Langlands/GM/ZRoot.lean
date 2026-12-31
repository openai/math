module

public import OAI.NumberTheory.Langlands.GM.Conductor
public import OAI.NumberTheory.Langlands.LAG.Group

/-!
# Divisibility for connected group functions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open LAG Set
variable {K X : Type} [Field K] [Coord K X] [Group X] [RegularGroup K X]


lemma zroot [Affine K X] [IsAlgClosed K] [CharZero K] (hi : ZIrred K (univ : Set X))
    {a b c : coord K X} {n : ℕ} (hn : 0 < n) (hb : b ≠ 0)
    (h : a^n = c * b^n) : b ∣ a := by
  have pr := hi.prime
  rw [vanIdeal_univ] at pr
  have : NoZeroDivisors (coord K X) := ⟨fun e => pr.mem_or_mem e⟩
  have : IsDomain (coord K X) := NoZeroDivisors.to_isDomain _
  have := finiteType_coord K X
  obtain ⟨q,qn,hq⟩ := exists_denom K (coord K X)
  let T (x : X) := (show Regular K (fun y => x*y) from regular_const.mul regular_id).pull
  have inv (x : X) (r) : T x (T x⁻¹ r) = r := by
    refine Subtype.ext (funext fun y => ?_)
    change r.val (x⁻¹ * (x*y)) = _
    rw [inv_mul_cancel_left]
  have tq (x) : b ∣ T x q * a := by
    have bn : T x⁻¹ b ≠ 0 := fun e => hb (by rw [← inv x b, e, map_zero])
    have d := hq n hn (T x⁻¹ a) _ (T x⁻¹ c) bn (by rw [← map_pow,h,map_mul,map_pow])
    simpa only [map_mul, inv] using map_dvd (T x) d
  let I : Ideal (coord K X) := {
    carrier := {r | b ∣ r*a}
    add_mem' := fun {x y} hx hy => show b ∣ _ by rw [add_mul]; exact dvd_add hx hy
    zero_mem' := show b ∣ _ by simp
    smul_mem' := fun r x hx => show b ∣ _ by rw [smul_eq_mul, mul_assoc]; exact dvd_mul_of_dvd_right hx _ }
  suffices hI : I = ⊤ by
    simpa using (show b ∣ 1 * a from show 1 ∈ I by rw [hI]; trivial)
  by_contra ne
  obtain ⟨J,hJ,le⟩ := I.exists_le_maximal ne
  obtain ⟨y,rfl⟩ := exists_point_of_isMaximal hJ
  refine qn (Subtype.ext (funext fun z => ?_))
  have e : T (z*y⁻¹) q ∈ I := tq _
  have e' : q.val (z*y⁻¹*y) = 0 := le e
  rwa [inv_mul_cancel_right] at e'

lemma zroot_group [Affine K X] [IsAlgClosed K] [CharZero K] {H : Subgroup X}
    (hc : ZClosed K (H : Set X)) (hi : ZIrred K (H : Set X)) {a b c : X → K}
    (ha : Regular K a) (hb : Regular K b) (hc' : Regular K c) {n : ℕ}
    (hn : 0 < n) (h1 : b 1 ≠ 0)
    (h : ∀ x ∈ H, a x ^ n = c x * b x ^ n) :
    ∃ d : X → K, Regular K d ∧ ∀ x ∈ H, a x = b x * d x := by
  have : Affine K H := hc.affine
  have hi' : ZIrred K (univ : Set H) := zIrred_univ_subtype_iff.mpr hi
  let r := (show Regular K (Subtype.val : H → X) from regular_subtype_val).pull
  let A := r ⟨_,ha.mem⟩
  let B := r ⟨_,hb.mem⟩
  let C := r ⟨_,hc'.mem⟩
  have ne : B ≠ 0 := fun e => h1 (congrArg (point K (1:H)) e)
  have he : A^n = C * B^n :=
    Subtype.ext (funext fun x => by simpa using! h x.val x.prop)
  obtain ⟨D,hD⟩ := zroot hi' hn ne he
  have sur : Function.Surjective r := regular_subtype_val.pull_surjective_of_induced rfl
  obtain ⟨d,rfl⟩ := sur D
  exact ⟨d.val,regular_iff_mem.mpr d.prop,
    fun x hx => congrArg (point K (⟨x,hx⟩ : H)) hD⟩
