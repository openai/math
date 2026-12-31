module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Ball
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Remainders, shifts, integral bases, CRT
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField ArithmeticIntersections

variable {K : GField} {p : Nat.Primes} {n m i : ℕ}

lemma word_card (K p n) : Nat.card (Word K p n) = ((p : ℕ)^n)^K.d :=
  OKMod.card ..

lemma red_surj (K p n) : Function.Surjective (red K p n) :=
  OKMod.surjective_mk _ _

lemma red_rep (x : Word K p n) : red K p n x.rep = x := OKMod.mk_rep x

lemma red_eq_zero {x : 𝓞 K} :
    red K p n x = 0 ↔ (p : 𝓞 K)^n ∣ x := by
  rw [OKMod.mk_eq_zero, ← Nat.cast_pow]; rfl

lemma red_eq {x y : 𝓞 K} :
    red K p n x = red K p n y ↔ (p : 𝓞 K)^n ∣ x - y := by
  rw [← red_eq_zero, map_sub, sub_eq_zero]

lemma word_pow_zero (K) (p : Nat.Primes) {i : ℕ} (le : n ≤ i) :
    (p : Word K p n)^i = 0 := by
  rw [← map_natCast (red K p n), ← map_pow, red_eq_zero]
  exact pow_dvd_pow _ le

lemma shorten_surj (h : m ≤ n) :
    Function.Surjective (shorten (K := K) (p := p) h) := by
  intro x
  obtain ⟨x,rfl⟩ := red_surj _ _ _ x
  exact ⟨_, shorten_red ..⟩

lemma red_shift_eq {x y : 𝓞 K} (eq : i + n = m) :
    red K p m ((p : 𝓞 K)^i * x) = red K p m ((p : 𝓞 K)^i * y) ↔
      red K p n x = red K p n y := by
  have hp : (p : 𝓞 K)^i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  rw [red_eq, red_eq, ← eq, ← mul_sub, pow_add, mul_dvd_mul_iff_left hp]

lemma shorten_shift_eq {x y : Word K p m} (eq : i + n = m) :
    (p : Word K p m)^i * x = (p : Word K p m)^i * y ↔
      shorten (by omega : n ≤ m) x = shorten (by omega : n ≤ m) y := by
  obtain ⟨x,rfl⟩ := red_surj _ _ _ x
  obtain ⟨y,rfl⟩ := red_surj _ _ _ y
  rw [shorten_red, shorten_red, ← red_shift_eq eq]
  rw [map_mul, map_mul, map_pow, map_natCast]

def insertWord (K : GField) (p : Nat.Primes) (i m : ℕ) (x : Word K p n) : Word K p m :=
  red K p m ((p : 𝓞 K)^i * x.rep)

lemma insertWord_inj (eq : i + n = m) :
    Function.Injective (insertWord K p i m (n := n)) := by
  intro x y
  rw [insertWord, insertWord, red_shift_eq eq, red_rep, red_rep]; exact id

lemma shorten_insertWord {x : Word K p n} (le : i ≤ m) :
    shorten le (insertWord K p i m x) = 0 := by
  rw [insertWord, shorten_red, map_mul, map_pow, map_natCast,
    word_pow_zero _ _ le_rfl, zero_mul]

def concatWord (m : ℕ) (x : Word K p i) (y : Word K p n) : Word K p m :=
  red K p m x.rep + insertWord K p i m y

lemma shorten_concatWord (le : i ≤ m) (x : Word K p i) (y : Word K p n) :
    shorten le (concatWord m x y) = x := by
  rw [concatWord, map_add, shorten_red, red_rep, shorten_insertWord, add_zero]

lemma concatWord_bij (eq : i + n = m) :
    Function.Bijective (Function.uncurry
      (concatWord m (K := K) (p := p) (i := i) (n := n))) := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Nat.card_prod, word_card, word_card, word_card,
    ← eq, pow_add, mul_pow]⟩
  rintro ⟨x,y⟩ ⟨x',y'⟩ (h : concatWord m x y = concatWord m x' y')
  have hx := congrArg (shorten (by omega : i ≤ m)) h
  rw [shorten_concatWord, shorten_concatWord] at hx
  subst x'
  rw [concatWord, concatWord, add_right_inj] at h
  rw [insertWord_inj eq h]

lemma subsingleton_word_zero (K p) : Subsingleton (Word K p 0) :=
  Finite.card_le_one_iff_subsingleton.mp (by rw [word_card, pow_zero, one_pow])

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

/-!
# Basis pullbacks

No uniformity needed in the basis loss. Uniformity in the pulse
induction is obtained by using small representatives, not a small
basis. Only the final concatenation step uses an integral basis.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField ArithmeticIntersections Real

/-- The rational case. -/
abbrev Q : GField := ⊥

def zed : 𝓞 Q ≃+* ℤ :=
  (RingOfIntegers.mapRingEquiv LField.botEquiv).trans Rat.ringOfIntegersEquiv

lemma cast_zed (x : 𝓞 Q) : (zed x : 𝓞 Q) = x := by
  apply zed.injective
  simp

lemma smallAt_Q (x : 𝓞 Q) (r : ℝ) :
    SmallAt x r ↔ |(zed x : ℝ)| ≤ r := by
  conv_lhs => rw [← cast_zed x]
  simp [SmallAt]

lemma d_Q : Q.d = 1 := by
  let e : Q ≃ₐ[ℚ] ℚ :=
    AlgEquiv.ofRingEquiv (f := LField.botEquiv)
      (LField.botEquiv.toRingHom.toRatAlgHom.commutes)
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

lemma subsingleton_Q_G : Subsingleton Q.G :=
  Finite.card_le_one_iff_subsingleton.mp ((GField.card_G Q).trans d_Q).le

variable {K : GField}

def up (K : GField) : 𝓞 Q →+* 𝓞 K :=
  RingOfIntegers.mapRingHom (GField.incl bot_le)

lemma up_eq (x : 𝓞 Q) : up K x = (zed x : 𝓞 K) := by
  conv_lhs => rw [← cast_zed x, map_intCast]

def combo (K : GField) (x : OKMod.Index K → 𝓞 Q) : 𝓞 K :=
  (OKMod.coord K).symm (fun i => zed (x i))

lemma combo_eq (x : OKMod.Index K → 𝓞 Q) :
    combo K x = ∑ i, RingOfIntegers.basis K i * up K (x i) := by
  rw [combo, OKMod.coord, Module.Basis.equivFun_symm_apply]
  simp_rw [zsmul_eq_mul, mul_comm ((_:ℤ) : 𝓞 K), up_eq]

lemma Q_mod_eq {n : ℕ+} {x y : 𝓞 Q} :
    OKMod.mk Q n x = OKMod.mk Q n y ↔ (zed x : ZMod n) = (zed y : ZMod n) := by
  rw [OKMod.mk_eq_mk, ← sub_eq_zero, ← Int.cast_sub, ← map_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    simpa only [map_natCast] using map_dvd zed h
  · intro h
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using map_dvd zed.symm h

lemma red_combo_eq {p : Nat.Primes} {n : ℕ} {x y : OKMod.Index K → 𝓞 Q} :
    red K p n (combo K x) = red K p n (combo K y) ↔
      ∀ i, red Q p n (x i) = red Q p n (y i) := by
  simp only [red, Q_mod_eq]
  rw [OKMod.mk_eq_iff, combo, combo, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private lemma small_combo {x : OKMod.Index K → 𝓞 Q} {r : ℝ} (hx : ∀ i, SmallAt (x i) r) :
    SmallAt (combo K x) ((∑ i, house (RingOfIntegers.basis K i : K)) * r) := by
  rw [combo_eq, Finset.sum_mul]
  apply SmallAt.sum
  intro i _
  apply SmallAt.mul (fun σ => norm_embedding_le_house _ σ)
  rw [up_eq]
  exact (SmallAt.intCast _).mono ((smallAt_Q _ _).mp (hx i))

lemma basis_loss (K : GField) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : ℝ, ∀ x : OKMod.Index K → 𝓞 Q, (∀ i, SmallAt (x i) (exp w)) →
        SmallAt (combo K x) (exp (w+C)) := by
  let C := ∑ i, house (RingOfIntegers.basis K i : K)
  refine ⟨C, Finset.sum_nonneg (fun _ _ => house_nonneg _), fun w x hx => ?_⟩
  rw [exp_add, mul_comm]
  have hC : C ≤ exp C := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  exact (small_combo hx).mono (mul_le_mul_of_nonneg_right hC (exp_pos w).le)

/-- Nonuniform loss for the particular representatives used in certification. -/
lemma literal_loss (K : GField) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : Nat.Primes) (n : ℕ),
        Fits (fun x : Word K p n => x.rep) (n * log (p : ℕ) + C) := by
  obtain ⟨C,hC,hw⟩ := basis_loss K
  refine ⟨C,hC,fun p n x => ?_⟩
  let y := OKMod.coord K x.rep
  dsimp only
  rw [show x.rep = combo K (fun i => zed.symm (y i)) by simp [combo,y]]
  apply hw
  intro i
  rw [smallAt_Q, RingEquiv.apply_symm_apply, exp_nat_mul, exp_log (Nat.cast_pos.mpr p.prop.pos),
    ← Nat.cast_pow]
  have hi := x.rep_bound i
  change y i * 2 ∈ Set.Ioc (-(((p:ℕ)^n:ℕ) : ℤ)) (((p:ℕ)^n:ℕ) : ℤ) at hi
  rw [Set.mem_Ioc] at hi
  exact_mod_cast (show |y i| ≤ (((p:ℕ)^n:ℕ) : ℤ) from by rw [abs_le]; omega)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

/-!
# Field-layer alphabet
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField ArithmeticIntersections

/-- CRT decomposition of one word-letter. -/
structure CRT (K : GField) (p : Nat.Primes) where
  I : Type
  [fin : Finite I]
  F : I → Type
  [fields : ∀ i, Field (F i)]
  [chars : ∀ i, CharP (F i) p.val]
  [finite : ∀ i, Finite (F i)]
  equiv : Word K p 1 ≃+* (∀ i, F i)

attribute [instance] CRT.fin CRT.fields CRT.chars CRT.finite

variable {K : GField} {p : Nat.Primes} {L : Type} [Field L] [CharP L p.val]

private lemma card_cost {R : Type} [CommRing R] [Finite R] [CharP R p.val]
    (f : K.G → R →+* L) (hinj : Function.Injective f) :
    Nat.card (Word K p 1) ≤ Nat.card R := by
  let : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
  let : Algebra (ZMod p) R := (ZMod.castHom dvd_rfl R).toAlgebra
  let : Algebra (ZMod p) L := (ZMod.castHom dvd_rfl L).toAlgebra
  let g : K.G → R →ₐ[ZMod p] L := fun i => ⟨f i, fun r => by
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective r
    change (f i) _ = _
    simp only [map_intCast]⟩
  have h : Nat.card K.G ≤ Module.finrank (ZMod p) R :=
    (Nat.card_le_card_of_injective g (fun _ _ e => hinj (congrArg AlgHom.toRingHom e))).trans
      (card_algHom_le_finrank ..)
  rw [K.card_G] at h
  calc
    _ ≤ (p : ℕ)^Module.finrank (ZMod p) R := by
      rw [word_card, pow_one]
      exact Nat.pow_le_pow_right p.prop.pos h
    _ = _ := by rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := R),Nat.card_zmod]

private lemma of_reduced [IsReduced (Word K p 1)] : Nonempty (CRT K p) := by
  refine ⟨{
    I := MaximalSpectrum (Word K p 1)
    F := fun i => Word K p 1 ⧸ i.asIdeal
    fields := fun i => Ideal.Quotient.field i.asIdeal
    finite := fun _ => Finite.of_surjective _ Ideal.Quotient.mk_surjective
    chars := ?_
    equiv := (IsArtinianRing.equivPi _).toRingEquiv
  }⟩
  intro i
  rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (Ideal.Quotient.mk i.asIdeal)]
  rw [show (p : Word K p 1) = 0 by simpa using word_pow_zero K p (le_refl 1), map_zero]

lemma CRT.exists (f : K.G → 𝓞 K →+* L) (hinj : Function.Injective f) :
    Nonempty (CRT K p) := by
  let F : Word K p 1 →+* (K.G → L) := OKMod.lift _ _ (RingHom.pi f) <| by
    funext i
    rw [Pi.natCast_apply, Pi.zero_apply]
    change (((p : ℕ)^1:ℕ):L) = _
    rw [pow_one]
    exact CharP.cast_eq_zero _ _
  let := Finite.of_surjective _ F.rangeRestrict_surjective
  let g (i : K.G) : F.range →+* L := (Pi.evalRingHom _ i).comp F.range.subtype
  have hg : Function.Injective g := by
    intro i j hij
    apply hinj
    ext x
    exact DFunLike.congr_fun hij (F.rangeRestrict (red K p 1 x))
  let : CharP F.range p := by
    rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast F.rangeRestrict]
    rw [show (p : Word K p 1) = 0 by simpa using word_pow_zero K p (le_refl 1), map_zero]
  have hlo := card_cost (p := p) g hg
  have hhi := Nat.card_le_card_of_surjective _ F.rangeRestrict_surjective
  have hF : Function.Injective F.rangeRestrict :=
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨F.rangeRestrict_surjective,
      le_antisymm hlo hhi⟩).injective
  have : IsReduced (Word K p 1) := ⟨fun x hx => hF (by
    rw [map_zero]
    apply Subtype.ext; funext i
    exact ((hx.map F.rangeRestrict.toMonoidWithZeroHom).map (g i).toMonoidWithZeroHom).eq_zero)⟩
  exact of_reduced

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
