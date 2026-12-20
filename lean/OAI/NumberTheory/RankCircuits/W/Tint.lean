module

public import OAI.NumberTheory.RankCircuits.W.Quiet
public import OAI.NumberTheory.RankCircuits.Over.Embeddings
public import OAI.NumberTheory.RankCircuits.Place.Uniformizer
import OAI.LinearAlgebra.TensorProduct.Induction

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tint

open W NumberField

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

def noise : Ideal (W p A) := ⨅ k, hush k

@[no_expose] def Q (p : Nat.Primes) (A : Type*) [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A] :=
  W p A ⧸ noise

@[no_expose] instance : CommRing (Q p A) := inferInstanceAs (CommRing (W p A ⧸ noise))

@[no_expose] def reduce : W p A →+* Q p A := Ideal.Quotient.mk _

lemma reduce_surj : Function.Surjective (reduce (A:=A) (p:=p)) := Ideal.Quotient.mk_surjective

lemma reduce_zero (x : W p A) : reduce x = 0 ↔ ∀ k, x ∈ hush k :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_iInf


lemma regular_p : IsRegular (p.val : Q p A) := by
  rw [Commute.isRegular_iff (Commute.all _), isLeftRegular_iff_right_eq_zero_of_mul]
  intro x
  obtain ⟨y,rfl⟩ := reduce_surj x
  change _ * reduce y = 0 → reduce y = 0
  rw [← map_natCast reduce, ← map_mul,reduce_zero, reduce_zero]
  intro h k
  obtain ⟨g,hg,e⟩ := mem_hush.mp (h (k+1))
  exact mem_hush.mpr ⟨g,hg,deep_p_mul.mp e⟩

lemma reduce_dvd (k) (x : W p A) :
    (p.val : Q p A)^k ∣ reduce x ↔ x ∈ hush k := by
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨y,rfl⟩ := reduce_surj b
    have h : reduce (x - (p.val:W p A)^k*y) = 0 := by
      rw [map_sub,e,map_mul,map_pow,map_natCast]; exact sub_self _
    rw [← sub_add_cancel x ((p.val:W p A)^k*y)]
    exact add_mem ((reduce_zero _).mp h k)
      (mem_hush.mpr ⟨1,one_pos,deep_of_p_pow_dvd (dvd_mul_right ..)⟩)
  · intro hx
    obtain ⟨g,hg,h⟩ := mem_hush.mp hx
    obtain ⟨c,hc,hcg,t,ht,he⟩ := exists_teich_between p le_rfl hg
    have hz : reduce (scalar A t) = 0 :=
      (reduce_zero _).mpr (fun k => mem_hush.mpr ⟨c,hc,deep_teich ht he⟩)
    obtain ⟨y,z,rfl⟩ := deep_factor ht he (h.mono hcg.le)
    simp [hz]


@[no_expose] def shift (i : ℤ) : Q p A →+* Q p A :=
  Ideal.Quotient.lift noise (reduce.comp (phi i).toRingHom) (by
    intro x hx
    apply (reduce_zero _).mpr
    intro k
    obtain ⟨g,hg,h⟩ := mem_hush.mp (Ideal.mem_iInf.mp hx k)
    exact mem_hush.mpr ⟨_,mul_pos (qpow_pos _ _) hg,(deep_phi i).mpr h⟩)

lemma shift_reduce (i) (x : W p A) : shift i (reduce x) = reduce (phi i x) := by rfl

lemma shift_neg_shift (i) (x : Q p A) : shift (-i) (shift i x) = x := by
  obtain ⟨y,rfl⟩ := reduce_surj x
  rw [shift_reduce,shift_reduce,phi_phi,neg_add_cancel,phi_zero]

lemma shift_residue (n : ℕ) (x : Q p A) :
    (p.val : Q p A) ∣ x ^ p.val ^ n - shift n x := by
  obtain ⟨y,rfl⟩ := reduce_surj x
  rw [shift_reduce]


  rw [← map_pow,← map_sub,← map_natCast reduce]
  apply map_dvd reduce
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul,
      ← sub_add_sub_cancel _ (phi n y ^ p.val)]
    apply dvd_add (ih.trans (sub_dvd_pow_sub_pow ..))
    apply dvd_sub_comm.mpr
    have e := D_spec (phi (n+1) y)
    rw [phi_phi,show (-1:ℤ)+(n+1)=n by ring] at e
    rw [Nat.cast_succ,← e]
    exact dvd_mul_right ..

local notation "T" => Over K (Q p A)
local notation "I" => (Over.ofR (Q p A) (K:=K))

omit [IsGalois ℚ K] in
lemma regular_p_over : IsRegular (p.val : T) := by
  rw [← map_natCast (Over.ofL K)]
  exact Over.regular_ofL K regular_p

omit [IsGalois ℚ K] in
lemma dvd_over (a b : 𝓞 K) (ha : (a:K) ≠ 0)
    (h : ∀ v : FinEmb K p, ‖v b‖ ≤ ‖v a‖) :
    I a ∣ I b := by
  obtain ⟨z,hz,hx⟩ := clear_p ((b:K)/a) (p:=p) (by
    intro v; rw [map_div₀,norm_div,div_le_one (norm_pos_iff.mpr ((map_ne_zero v).mpr ha))]
    exact h v)
  have hu : IsUnit (z : T) := by
    rw [← map_intCast (Over.ofL K (R:=Q p A)),← map_intCast reduce,← map_intCast (scalar A)]
    exact ((((unit_ghost _ 0).mpr (by rwa [map_intCast])).map _).map _).map _


  apply hu.dvd_mul_left.mp
  rw [← map_intCast I,← map_mul]
  apply map_dvd
  exact ⟨⟨_,hx⟩,by
    apply Subtype.ext
    change (z : K) * (b : K) = (a : K) * ((z : K) * ((b : K) / (a : K)))
    field_simp [ha]⟩


omit [IsGalois ℚ K] in
lemma regular_nat_over (n : ℕ) (hn : 0 < n) : IsRegular (n : T) := by
  have h0 : 0 < ‖(n : Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast hn.ne')
  obtain ⟨k,hk⟩ := ((W.inv_pow_tendsto p).eventually (gt_mem_nhds h0)).exists
  have h : I n ∣ I ((p.val:𝓞 K)^k) := dvd_over _ _ (by simpa using hn.ne') (by
    intro v; simpa [cp_norm_p] using (show (p.val:ℝ)⁻¹ ^ k < _ from hk).le)
  rw [map_natCast,map_pow,map_natCast] at h
  obtain ⟨z,e⟩ := h
  exact ((e ▸ regular_p_over.pow k) : IsRegular ((n:T)*z)).of_mul_left

def Uniform (p : Nat.Primes) (ϖ : 𝓞 K) : Prop :=
  ∀ v : FinEmb K p, ‖v ϖ‖ = padRadius K p

namespace Uniform

variable {ϖ : 𝓞 K} (h : Uniform p ϖ)
include h

omit [IsGalois ℚ K] in
lemma ne : (ϖ : K) ≠ 0 := by
  intro e
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
  exact padRadius_pos.ne (by rw [← h v,e,map_zero,norm_zero])

lemma pow_dvd_p : I ϖ ^ padE K p ∣ (p.val:T) := by
  rw [← map_pow,← map_natCast I]
  exact dvd_over _ _ (by simp [h.ne]) (by intro v; simp [h v,padRadius_pow])


lemma p_dvd_pow : (p.val:T) ∣ I ϖ ^ padE K p := by
  rw [← map_pow,← map_natCast I]
  exact dvd_over _ _ (by simp [p.prop.ne_zero]) (by intro v; simp [h v,padRadius_pow])

lemma dvd_p : I ϖ ∣ (p.val:T) :=
  (dvd_pow_self _ padE_pos.ne').trans h.pow_dvd_p

lemma regular : IsRegular (I ϖ) := by
  obtain ⟨z,e⟩ := h.dvd_p (A:=A)
  exact ((e ▸ regular_p_over) : IsRegular (I ϖ*z)).of_mul_left

lemma dvd_residue (b : 𝓞 K) : I ϖ ∣ I (b ^ p.val ^ padF K p - b) := by
  apply dvd_over _ _ h.ne
  intro v
  rw [h v]
  apply le_padRadius_int
  let k := 𝓞 K ⧸ padCenter v
  let : Field k := Ideal.Quotient.field _
  let : Fintype k := Fintype.ofFinite _
  rw [← Ideal.Quotient.eq,map_pow,← padCenter_card v,Nat.card_eq_fintype_card]
  exact FiniteField.pow_card (K := k) _

lemma dvd_shift (x : T) :
    I ϖ ∣ x ^ p.val ^ padF K p - Over.map (Tint.shift (padF K p)) x := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp [p.prop.ne_zero]
  | add x y hx hy =>
    obtain ⟨z,e⟩ := exists_add_pow_prime_pow_eq p.prop x y (padF K p)
    rw [e,map_add,add_sub_right_comm,add_sub_add_comm]
    exact dvd_add (dvd_add hx hy) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h.dvd_p _) _) _)
  | tmul a b =>
    rw [← Over.ofL_mul_ofR,map_mul,Over.map_ofL,Over.map_ofR,mul_pow]


    rw [← sub_add_sub_cancel _ (Over.ofL K a ^ p.val ^ padF K p * I b),
      ← mul_sub, ← sub_mul, ← map_pow, ← map_pow, ← map_sub, ← map_sub]
    exact dvd_add (dvd_mul_of_dvd_right (h.dvd_residue b) _)
      (dvd_mul_of_dvd_left (h.dvd_p.trans (by
        simpa using map_dvd (Over.ofL K) (shift_residue (padF K p) a))) _)

lemma dvd_of_sq (x : T) (hx : I ϖ ∣ x^2) : I ϖ ∣ x := by
  have h1 := hx.trans (pow_dvd_pow x (one_lt_pow₀ p.prop.one_lt
    (padF_pos (K:=K) (p:=p)).ne'))
  have h2 := dvd_sub h1 (h.dvd_shift x)
  rw [sub_sub_cancel] at h2
  have h3 := map_dvd (Over.map (Tint.shift (-(padF K p:ℤ)))) h2
  have e : (Tint.shift (-(padF K p:ℤ))).comp (Tint.shift (padF K p)) =
      RingHom.id (Q p A) := by ext; exact shift_neg_shift ..
  rwa [Over.map_ofR,Over.map_map,e,Over.map_id] at h3

lemma cancel (n : ℕ) (x y : T) :
    I ϖ ^ n * x ∣ I ϖ ^ n * y ↔ x ∣ y := by
  simp only [dvd_def,mul_assoc,(h.regular.pow n).left.eq_iff]


lemma step (n : ℕ) (x : T) : I ϖ ^ (n+1) ∣ I ϖ * x ↔ I ϖ ^ n ∣ x := by
  rw [pow_succ']
  simpa using h.cancel 1 (I ϖ ^ n) x

lemma strict (n : ℕ) (x : T) (hx : I ϖ ^ n ∣ x)
    (hxx : I ϖ ^ (2*n+1) ∣ x^2) : I ϖ ^ (n+1) ∣ x := by
  obtain ⟨y,rfl⟩ := hx
  rw [mul_comm 2 n, pow_succ,mul_pow, ← pow_mul, h.cancel] at hxx
  rw [pow_succ,h.cancel]
  exact h.dvd_of_sq _ hxx

end Uniform

end OAI.NumberTheory.RankCircuits.Tint
