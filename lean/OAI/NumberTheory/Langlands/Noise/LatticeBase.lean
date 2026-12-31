module

public import OAI.NumberTheory.Langlands.Noise.Setup
public import OAI.ArithmeticGeometry.Langlands.Packing

/-!
# The arithmetic lattice of the noise construction

We use an active complex coordinate and a seminorm monitoring all inactive
coordinates. Noise at each level lives in a fractional lattice; reduction
in a small box is injective by the product formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open ArithmeticGeometry.Langlands

open NumberField Module

variable {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace Setup

variable (S : Setup E K)

/-- The ring of field elements integral at the word place. -/
def ring : Subring E := (integers K).toSubring.comap S.τ

theorem mem_ring {x : E} : x ∈ S.ring ↔ ‖S.τ x‖ ≤ 1 := Iff.rfl

def red (k) : S.ring →+* Word K k :=
  (Word.mk k).comp ((S.τ.comp S.ring.subtype).codRestrict (integers K) fun x ↦ x.2)

lemma red_eq (k : ℕ) (x : S.ring) : S.red k x = Word.red k (S.τ x) :=
  (Word.red_val ⟨_, x.2⟩).symm

def act : S.ring →+* ℂ := S.σ.comp S.ring.subtype

/-- Lattice at a denominator. -/
def lat (d : ℕ) : AddSubgroup S.ring where
  carrier := {x | IsIntegral ℤ ((d : E) * (x : E))}
  zero_mem' := by simp [isIntegral_zero]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Subring.coe_add, mul_add] at *
    exact hx.add hy
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Subring.coe_neg, mul_neg] at *
    exact hx.neg

lemma mem_lat {d : ℕ} {x : S.ring} :
    x ∈ S.lat d ↔ IsIntegral ℤ ((d : E) * (x : E)) := Iff.rfl

lemma lat_mono {d e : ℕ} (h : d ∣ e) : S.lat d ≤ S.lat e := by
  obtain ⟨c, rfl⟩ := h
  intro x hx
  rw [mem_lat, Nat.cast_mul, mul_comm (d : E), mul_assoc]
  exact (isIntegral_natCast ..).mul hx

lemma lat_mul {x y : S.ring} {d e : ℕ} (hx : x ∈ S.lat d) (hy : y ∈ S.lat e) :
    x * y ∈ S.lat (d * e) := by
  rw [mem_lat, Subring.coe_mul, Nat.cast_mul, mul_mul_mul_comm]
  exact ((S.mem_lat).mp hx).mul hy

lemma lat_cancel {x : S.ring} {a d : ℕ} (hx : x ∈ S.lat (a * d)) :
    (a : S.ring) * x ∈ S.lat d := by
  rw [mem_lat, Subring.coe_mul, Subring.coe_natCast, ← mul_assoc, mul_comm (d : E),
    ← Nat.cast_mul]
  exact hx

open ComplexEmbedding

def others : Set (E →+* ℂ) := {η | η ≠ S.σ ∧ η ≠ conjugate S.σ}

instance : Fintype S.others := Fintype.ofFinite _

/-- The inactive coordinates (we keep conjugates too). -/
def off : S.ring →+* (S.others → ℂ) :=
  RingHom.pi fun η => η.1.comp S.ring.subtype

lemma off_le {x : S.ring} {R : ℝ} (hR : 0 ≤ R) :
    ‖S.off x‖ ≤ R ↔ ∀ η ∈ S.others, ‖η (x : E)‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  exact Subtype.forall

lemma off_bound {x : S.ring} (η : E →+* ℂ) (hη : η ∈ S.others) :
    ‖η (x : E)‖ ≤ ‖S.off x‖ :=
  norm_le_pi_norm (S.off x) ⟨η, hη⟩

lemma house_le {x : S.ring} {R : ℝ} (ha : ‖S.act x‖ ≤ R) (ho : ‖S.off x‖ ≤ R) :
    house (x : E) ≤ R := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ha)).mpr fun η ↦ ?_
  change ‖η (x : E)‖ ≤ R
  by_cases h : η = S.σ
  · rw [h]; exact ha
  by_cases h' : η = conjugate S.σ
  · rw [h']
    simpa [conjugate, act] using ha
  exact (S.off_bound _ ⟨h, h'⟩).trans ho

def Cell (d : ℕ) (R : ℝ) : Set S.ring := {x | x ∈ S.lat d ∧ house (x : E) ≤ R}

open scoped nonZeroDivisors

lemma packing {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    (S.Cell d R).Finite ∧
    ((S.Cell d R).ncard : ℝ) ≤ (2 * d * R + 1) ^ finrank ℚ E := by
  let f (x : S.ring) := (d : E) * (x : E)
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (mul_left_cancel₀
    (by exact_mod_cast hd.ne') h)
  have r : House.radius (1 : FractionalIdeal (𝓞 E)⁰ E) = 1 := by simp [House.radius]

  rw [← Set.ncard_image_of_injective _ hf, ← Set.finite_image_iff hf.injOn]
  apply House.packing (by positivity) (I := (1 : FractionalIdeal (𝓞 E)⁰ E)) one_ne_zero
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩
  change _ ∧ house ((d : E) * ↑x - d * ↑y) ≤ _
  constructor
  · exact (FractionalIdeal.mem_one_iff _).mpr
      ⟨⟨_, ((S.mem_lat).mp hx).sub hy⟩, rfl⟩
  · rw [r, mul_one, ← mul_sub]
    refine (house_mul_le ..).trans ?_
    have h : house (d : E) = d := by
      simpa using House.house_ratCast (K := E) d
    rw [h, show 2 * d * R = (d : ℝ) * (R + R) by ring]
    exact mul_le_mul_of_nonneg_left ((House.house_sub_le ..).trans (add_le_add hx' hy'))
      (by positivity)

lemma arch_prod {R U : ℝ} (hR : 1 ≤ R) (hU : 1 ≤ U)
    {x : S.ring} (ha : ‖S.act x‖ ≤ R) (ho : ‖S.off x‖ ≤ U) :
    |(Algebra.norm ℚ (x : E) : ℝ)| ≤ R ^ 2 * U ^ finrank ℚ E := by
  classical
  let a := S.σ.toRatAlgHom
  let b := (conjugate S.σ).toRatAlgHom
  have : |(Algebra.norm ℚ (x : E) : ℝ)| = ∏ η : E →ₐ[ℚ] ℂ, ‖η x‖ := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast]
  rw [this]
  calc
    _ ≤ ∏ η : E →ₐ[ℚ] ℂ,
        (if a = η then R else 1) * (if b = η then R else 1) * U := by
      apply Finset.prod_le_prod₀ (by intros; positivity)
      intro η _
      split
      · rename_i he
        subst η
        refine ha.trans <| (le_mul_of_one_le_right (by linarith) ?_).trans
          (le_mul_of_one_le_right ?_ hU) <;> split <;> nlinarith
      rw [one_mul]
      split
      · rename_i he
        subst η
        change ‖(starRingEnd ℂ) (S.act x)‖ ≤ _
        rw [Complex.norm_conj]
        exact ha.trans (le_mul_of_one_le_right (by linarith) hU)
      rw [one_mul]
      rename_i h₁ h₂
      exact (S.off_bound η.toRingHom
        ⟨fun h ↦ h₁ (congrArg RingHom.toRatAlgHom h.symm),
         fun h ↦ h₂ (congrArg RingHom.toRatAlgHom h.symm)⟩).trans ho
    _ = _ := by simp only [Finset.prod_mul_distrib]; simp [sq]

open FractionalIdeal in
lemma separation {k d : ℕ} (hd : 0 < d) {R U : ℝ} (hR : 1 ≤ R) (hU : 1 ≤ U)
    (h : (d : ℝ) ^ finrank ℚ E * (R ^ 2 * U ^ finrank ℚ E) < Nat.card (Word K k))
    {x : S.ring} (hx : x ∈ S.lat d) (ha : ‖S.act x‖ ≤ R) (ho : ‖S.off x‖ ≤ U)
    (he : S.red k x = 0) :
    x = 0 := by
  by_contra hne
  let f := (Word.mk k).comp (Codec.intHom S.τ)
  have hm : ((d : E) * x) ∈
      (RingHom.ker f : FractionalIdeal (𝓞 E)⁰ E) := by
    refine (mem_coeIdeal _).mpr ⟨⟨_, hx⟩, ?_, rfl⟩
    apply RingHom.mem_ker.mpr
    have h' : S.red k ((d : S.ring) * x) = 0 := by rw [map_mul, he, mul_zero]
    convert h' using 1
    apply congrArg (Word.mk k)
    apply Subtype.ext
    change S.τ (d * ↑x) = S.τ _
    simp
  have hx' : (d : E) * x ≠ 0 := mul_ne_zero (by exact_mod_cast hd.ne')
    (fun h ↦ hne (Subtype.ext h))
  have hn := House.absNorm_anti (spanSingleton_le_iff_mem.mpr hm)
    (mt spanSingleton_eq_zero_iff.mp hx')
  rw [absNorm_span_singleton, coeIdeal_absNorm,
    House.ker_absNorm f (Codec.surjective_of_dense _ S.dense k)] at hn

  have hn' : (Nat.card (Word K k) : ℝ) ≤
      |(Algebra.norm ℚ ((d : E) * x) : ℝ)| := by exact_mod_cast hn
  rw [map_mul, Algebra.norm_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, abs_mul,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg d) _)] at hn'
  exact h.not_ge (hn'.trans (mul_le_mul_of_nonneg_left (S.arch_prod hR hU ha ho)
    (by positivity)))

end Setup

namespace Setup

open Classical in
/-- Localize integral coefficients; junk otherwise. -/
def lift (S : Setup E K) (c : E) : S.ring :=
  if h : c ∈ S.ring then ⟨c, h⟩ else 0

end Setup

namespace Coeff

variable {S : Setup E K} {k d : ℕ} {c : E} (hc : Coeff S k d c)
include hc

lemma coe_lift : (S.lift c : E) = c := by
  rw [Setup.lift, dite_eq_left (S.mem_ring.mpr hc.local_int)]

lemma act_lift : S.act (S.lift c) = S.σ c := congrArg S.σ hc.coe_lift

lemma red_lift : S.red k (S.lift c) = Word.red k (S.τ c) := by rw [S.red_eq, hc.coe_lift]

lemma off_lift : ‖S.off (S.lift c)‖ ≤ bound k := by
  rw [S.off_le (bound_pos k).le, hc.coe_lift]
  exact fun η _ ↦ hc.arch η

lemma lat : S.lift c ∈ S.lat d := by rw [S.mem_lat, hc.coe_lift]; exact hc.integral

end Coeff
end OAI.NumberTheory.Langlands.Noise
