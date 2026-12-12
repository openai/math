module

public import OAI.NumberTheory.Transcendence.Modularity.Base
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The diamond group and finite group ring

Toolkit shared between modularity patching and volume growth.
For an index set `J` of diamond parameters, use
`Delta p u J` (killed by `p^u`) and its group ring `Lambda p u J O`.
Includes Fourier inversion over (or mapping to) an algebraically closed field;
locality at coefficient rings `integers K`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

variable {p : Nat.Primes} {u : ℕ} {J O : Type*}
open Arith.Local IsLocalRing

/-- Product of cyclic groups, written multiplicatively. -/
abbrev Delta (p : Nat.Primes) (u : ℕ) (J : Type*) :=
  J → Multiplicative (ZMod (p.1 ^ u))

namespace Delta

open Classical in
def gen (j : J) : Delta p u J :=
  fun k => if k = j then Multiplicative.ofAdd 1 else 1

theorem gen_apply [DecidableEq J] (j k : J) :
    gen (p := p) (u := u) j k = if k = j then Multiplicative.ofAdd 1 else 1 := by
  unfold gen; split <;> simp_all

@[simp] theorem gen_self (j : J) :
    gen (p := p) (u := u) j j = Multiplicative.ofAdd 1 := by
  classical
  rw [gen_apply, ite_eq_left rfl]

theorem gen_ne {j k : J} (h : k ≠ j) : gen (p := p) (u := u) j k = 1 := by
  classical
  rw [gen_apply, ite_eq_right h]

@[simp] theorem pow_pow_eq_one (g : Delta p u J) : g ^ (p.1 ^ u) = 1 := by
  funext j
  rw [Pi.pow_apply]
  apply Multiplicative.toAdd.injective
  change (p.1 ^ u) • (g j).toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Standard representative of a coordinate. -/
def val (g : Delta p u J) (j : J) : ℕ := (g j).toAdd.val

theorem prod_gen_pow [Fintype J] (g : Delta p u J) :
    ∏ j : J, gen j ^ g.val j = g := by
  funext j
  rw [Finset.prod_apply, Fintype.prod_eq_single j]
  · rw [Pi.pow_apply, gen_self]
    apply Multiplicative.toAdd.injective
    change g.val j • (1 : ZMod (p.1 ^ u)) = _
    rw [nsmul_eq_mul, mul_one, val, ZMod.natCast_zmod_val]
  · intro k hk
    rw [Pi.pow_apply, gen_ne (Ne.symm hk), one_pow]

theorem val_mul (g h : Delta p u J) (j : J) :
    (g * h).val j = (g.val j + h.val j) % p.1 ^ u :=
  ZMod.val_add ..

@[simp] theorem val_one (j : J) : (1 : Delta p u J).val j = 0 :=
  ZMod.val_zero

variable [Fintype J] {A : Type*} [CommMonoid A]

/-- A character specified by its values at the generators. -/
def lift (x : J → A) (h : ∀ j, x j ^ (p.1 ^ u) = 1) : Delta p u J →* A where
  toFun g := ∏ j, x j ^ g.val j
  map_one' := by simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [val_mul, ← pow_eq_pow_mod _ (h j), pow_add]

@[simp] theorem lift_gen (x : J → A) (h : ∀ j, x j ^ (p.1 ^ u) = 1) (j : J) :
    lift x h (gen j) = x j := by
  change ∏ k, x k ^ (gen (p := p) (u := u) j).val k = x j
  rw [Fintype.prod_eq_single j]
  · rw [val, gen_self]
    change x j ^ (1 : ZMod (p.1 ^ u)).val = x j
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (h j), pow_one]
  · intro k hk
    rw [val, gen_ne hk]
    change x k ^ (0 : ZMod (p.1 ^ u)).val = 1
    rw [ZMod.val_zero, pow_zero]

end Delta

/-- Group ring for the diamonds. -/
abbrev Lambda (p : Nat.Primes) (u : ℕ) (J O : Type*) [CommRing O] :=
  MonoidAlgebra O (Delta p u J)

namespace Lambda

variable [CommRing O]

variable (O) in
def diamond : Delta p u J →* Lambda p u J O :=
  MonoidAlgebra.of ..

section Eval
variable {A : Type*} [CommRing A] [Algebra O A]

def eval (χ : Delta p u J →* A) : Lambda p u J O →ₐ[O] A :=
  MonoidAlgebra.lift O A _ χ

@[simp] theorem eval_diamond (χ : Delta p u J →* A) (g : Delta p u J) :
    eval χ (diamond O g) = χ g :=
  MonoidAlgebra.lift_of ..

end Eval

@[elab_as_elim]
theorem induction_on {P : Lambda p u J O → Prop} (a : Lambda p u J O)
    (diamond : ∀ g, P (diamond O g))
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : O) a, P a → P (c • a)) : P a :=
  MonoidAlgebra.induction_on a diamond add smul

/-- Augmentation homomorphism. -/
def aug : Lambda p u J O →ₐ[O] O := eval 1

@[simp] theorem aug_diamond (g : Delta p u J) : aug (diamond O g) = 1 :=
  eval_diamond (1 : Delta p u J →* O) _

/-- Augmentation ideal plus p^b, used to formulate nilpotence estimates. -/
def ideal (b : ℕ) : Ideal (Lambda p u J O) :=
  Ideal.span {(p.1 : Lambda p u J O) ^ b} ⊔ RingHom.ker aug

theorem mem_ideal {b : ℕ} {a : Lambda p u J O} :
    a ∈ ideal b ↔ (p.1 : O)^b ∣ aug a := by
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_add, RingHom.mem_ker.mp hy, add_zero, map_mul, map_pow, map_natCast]
    exact dvd_mul_right ..
  · rintro ⟨z, hz⟩
    let x := (p.1 : Lambda p u J O)^b * algebraMap O _ z
    refine Submodule.mem_sup.mpr ⟨x, Ideal.mem_span_singleton.mpr (dvd_mul_right ..),
      a - x, RingHom.mem_ker.mpr ?_, add_sub_cancel ..⟩
    rw [map_sub, hz]
    dsimp only [x]
    rw [map_mul, map_pow, map_natCast, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]

section Local
variable [IsLocalRing O] [Finite J]

theorem aug_local (hp : (p.1 : O) ∈ maximalIdeal O) :
    IsLocalHom (aug (p := p) (u := u) (J := J) (O := O)) := by
  let R := Lambda p u J O
  constructor
  intro a ha
  by_contra hn
  obtain ⟨m, hm, hma⟩ := Ideal.exists_le_maximal (Ideal.span {a})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let f := Ideal.Quotient.mkₐ O m
  have hm' : m.comap (algebraMap O R) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := O) m)
  have : CharP (R ⧸ m) p.1 := by
    rw [CharP.charP_iff_prime_eq_zero p.2, ← map_natCast (Ideal.Quotient.mk m),
      Ideal.Quotient.eq_zero_iff_mem, ← map_natCast (algebraMap O R)]
    rw [← Ideal.mem_comap, hm']
    exact hp
  have aux (b : R) : f b = algebraMap O _ (aug b) := by
    induction b using Lambda.induction_on with
    | diamond g =>
      rw [aug_diamond, map_one, ← sub_eq_zero]
      apply eq_zero_of_pow_eq_zero (n := p.1 ^ u)
      rw [sub_pow_char_pow, ← map_pow, ← map_pow, Delta.pow_pow_eq_one, map_one,
        map_one, one_pow, sub_self]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul c x hx =>
      rw [Algebra.smul_def, map_mul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
        hx, Algebra.algebraMap_self_apply]
  exact (ha.map (algebraMap O (R ⧸ m))).ne_zero
    ((aux a).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hma (Ideal.subset_span (Set.mem_singleton a)))))

theorem localRing (hp : (p.1 : O) ∈ maximalIdeal O) :
    IsLocalRing (Lambda p u J O) := by
  have : IsLocalHom (aug (p := p) (u := u) (J := J) (O := O)).toRingHom := ⟨(aug_local hp).1⟩
  exact RingHom.domain_isLocalRing aug.toRingHom

end Local

section LocalField

variable [Finite J] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

private theorem p_mem :
    (p.1 : integers K) ∈ maximalIdeal (integers K) := by
  rw [mem_maximalIdeal_iff_norm]
  change ‖((p.1 : integers K) : K)‖ < 1
  simpa using norm_p_lt_one p K

instance instLocalAug : IsLocalHom
    (aug (p := p) (u := u) (J := J) (O := (integers K))) :=
  aug_local p_mem

instance instLocal : IsLocalRing (Lambda p u J (integers K)) :=
  localRing p_mem

end LocalField

section Fourier

variable (F : Type*) [Field F] [CharZero F] [IsAlgClosed F]

theorem finite_character (G : Type*) [CommGroup G] [Finite G] : Finite (G →* F) := by
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G F
  exact Finite.of_equiv G (MonoidHom.toHomUnitsMulEquiv.trans e).toEquiv.symm

theorem sum_character {G : Type*} [CommGroup G] [Finite G]
    [Fintype (G →* F)] (g : G) (hg : g ≠ 1) :
    ∑ χ : G →* F, χ g = 0 := by
  obtain ⟨χ, hχ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G F hg
  let ψ : G →* F := (Units.coeHom _).comp χ
  have ne : ψ g ≠ 1 := fun h => hχ (Units.ext h)
  by_contra hn
  apply ne
  apply mul_right_cancel₀ hn
  rw [one_mul, Finset.mul_sum]
  refine Fintype.sum_bijective (ψ * ·) (Finite.injective_iff_bijective.mp ?_) _ _ (fun _ => rfl)
  intro x y h
  ext a
  exact mul_left_cancel₀ (χ a).ne_zero (DFunLike.congr_fun h a)

variable [Finite J] [Algebra O F]

/-- Fourier inversion. -/
theorem sum_character_eval [Fintype (Delta p u J →* F)] (a : Lambda p u J O)
    (g : Delta p u J) :
    ∑ χ : Delta p u J →* F, χ (g⁻¹) * eval χ a
      = Fintype.card (Delta p u J →* F) * algebraMap O F (a.coeff g) := by
  classical
  induction a using Lambda.induction_on with
  | diamond x =>
    simp only [eval_diamond, ← map_mul]
    change _ = _ * algebraMap O F ((MonoidAlgebra.single x 1).coeff g)
    rcases eq_or_ne g x with rfl | h
    · simp
    · rw [sum_character F _ (mt inv_mul_eq_one.mp h)]
      simp [h]
  | add a b ha hb =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, ha, hb]
    simp [mul_add]
  | smul c a ha =>
    simp only [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      mul_smul_comm, ← Finset.smul_sum, ha]
    rw [smul_eq_mul, map_mul, mul_left_comm, Algebra.smul_def]

theorem sum_eval [Fintype (Delta p u J →* F)] (a : Lambda p u J O) :
    ∑ χ : Delta p u J →* F, eval χ a
      = Fintype.card (Delta p u J →* F) * algebraMap O F (a.coeff 1) := by
  simpa only [inv_one, map_one, one_mul] using sum_character_eval F a 1

theorem ext_of_eval (hi : Function.Injective (algebraMap O F))
    {a b : Lambda p u J O}
    (h : ∀ χ : Delta p u J →* F, eval χ a = eval χ b) : a = b := by
  have := finite_character F (Delta p u J)
  let := Fintype.ofFinite (Delta p u J →* F)
  ext g
  apply hi
  have ne : (Fintype.card (Delta p u J →* F) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ ne
  rw [← sum_character_eval, ← sum_character_eval]
  simp_rw [h]

end Fourier

end Lambda
end OAI.NumberTheory.Transcendence.Modularity
