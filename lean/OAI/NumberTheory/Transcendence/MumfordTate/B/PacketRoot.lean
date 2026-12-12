module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.TraceKit
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs

/-!
# Detecting the root action
-/

public section

namespace OAI.NumberTheory.Transcendence.MeasureET.TraceKit
open Curves Arith.Local

variable {L : Line ℚ} {a : ℚ} (K : TraceKit L a)
variable {n : ℕ} [NeZero n]

lemma hasRoot (n : ℕ) [NeZero n] : Nonempty (K.Root n) :=
  let ⟨t,h⟩ := IsAlgClosed.exists_pow_nat_eq K.base.x (NeZero.pos n)
  ⟨⟨t,h⟩⟩

lemma root_ne (ha : a ≠ 0) (u : K.Root n) : u.val ≠ 0 :=
  fun h => Rat.cast_ne_zero (α := K.base.Ω) |>.mpr ha <|
    u.prop.symm.trans (by rw [h,zero_pow (NeZero.ne n)])

lemma gal_eq_of_rootAct (ha : a ≠ 0) {s t} (h : K.rootAct n s = K.rootAct n t)
    {z : qbar} (hz : z ^ n = 1) :
    K.gal s z = K.gal t z := by
  obtain ⟨u⟩ := K.hasRoot n
  let v : K.Root n := ⟨(z : K.base.Ω) * u.val, by
    rw [mul_pow, show (z : K.base.Ω) ^ n = 1 from hz, one_mul, u.prop]⟩
  have hs := K.rootAct_mul s n z hz u v rfl
  rw [h] at hs
  exact mul_right_cancel₀ (K.root_ne ha _) (hs.symm.trans (K.rootAct_mul t n z hz u v rfl))

variable (p : ℕ) [Fact p.Prime]

lemma cyc_eq_of_rootAct (ha : a ≠ 0) {s t m j} (hm : m ≤ j)
    (h : K.rootAct (p^j) s = K.rootAct (p^j) t) :
    PadicInt.toZModPow m (cycQ p (K.gal s)).val =
    PadicInt.toZModPow m (cycQ p (K.gal t)).val := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar (p^m)
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cycQ_spec p _ hz.pow_eq_one, ← cycQ_spec p _ hz.pow_eq_one]
  apply K.gal_eq_of_rootAct ha h
  obtain ⟨k, hk⟩ := pow_dvd_pow p hm
  rw [hk, pow_mul, hz.pow_eq_one, one_pow]

lemma rootAct_ext (ha : a ≠ 0) {j} (u : K.Root (p^j)) {s t}
    (h : K.rootAct (p^j) s u = K.rootAct (p^j) t u)
    (hc : PadicInt.toZModPow j (cycQ p (K.gal s)).val =
      PadicInt.toZModPow j (cycQ p (K.gal t)).val) :
    K.rootAct (p^j) s = K.rootAct (p^j) t := by
  apply Equiv.ext
  intro v
  let z : qbar := v.val / u.val
  have hz : z ^ (p^j) = 1 := by
    change (v.val / u.val) ^ (p^j) = _
    rw [div_pow, u.prop, v.prop, div_self (show K.base.x ≠ 0 from Rat.cast_ne_zero.mpr ha)]
  have he : v.val = z * u.val := (div_mul_cancel₀ _ (K.root_ne ha u)).symm
  have hg : K.gal s z = K.gal t z := by rw [cycQ_spec p _ hz, cycQ_spec p _ hz, hc]
  apply Subtype.ext
  rw [K.rootAct_mul s _ z hz u v he, K.rootAct_mul t _ z hz u v he, h, hg]

lemma finite_root (n : ℕ) [NeZero n] :
    Finite (K.Root n) ∧ Nat.card (K.Root n) ≤ n := by
  classical
  let q := Polynomial.nthRoots n K.base.x
  let f : K.Root n → q.toFinset := fun u =>
    ⟨u.val, Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (NeZero.pos n)).mpr u.prop)⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (Subtype.val (p := (· ∈ q.toFinset))) h)
  refine ⟨Finite.of_injective _ hi, (Nat.card_le_card_of_injective _ hi).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact q.toFinset_card_le.trans (Polynomial.card_nthRoots ..)

end OAI.NumberTheory.Transcendence.MeasureET.TraceKit
