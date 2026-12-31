module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.PaintLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Probe

/-!
# Scalar controlling a solved exchange

Over the `α`-residue ring, two scalar transition minors
`D` and `F` have product `γ`. In particular, each divides `[t]`.
The probe formulas identify the center as `(t, D₀)`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open AG
open _root_.WittVector (constantCoeff teichmuller)
open Gauge (matrix)
open Step

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
variable {n : ℕ} {E : Type} {x y : Step n E} {T : Tile p R} {d : Square n E (WittVector p R)}

local notation "W" => WittVector p R
local notation "c₀" => constantCoeff
local notation "τ" => teichmuller p

omit [ZeroCast R p] [PerfectRing R p] in
lemma c_teich (a : R) : c₀ (τ a) = a :=
  WittVector.teichmuller_coeff_zero p a

lemma expand (w : W) : ∃ v, w = τ (c₀ w) + p * v := by
  obtain ⟨v, hv⟩ := p_dvd_of_zero (w - τ (c₀ w)) (by rw [map_sub, c_teich, sub_self])
  exact ⟨v, sub_eq_iff_eq_add'.mp hv⟩

omit [ZeroCast R p] [PerfectRing R p] in
lemma Tile.rinse_p :
    T.rinse p = T.stain T.t * T.rinse T.ea := by
  have h := T.rinse_α
  change T.rinse (p - τ T.t * T.ea) = _ at h
  rw [map_sub, map_mul, sub_eq_zero] at h
  exact h

omit [PerfectRing R p] in
lemma Tile.residual {z w} (e : T.rinse z = T.rinse w) : T.t ∣ c₀ z - c₀ w := by
  obtain ⟨a, ha⟩ := T.rinse_eq.mp e
  rw [← map_sub, ha, map_mul, Tile.α, map_sub, map_mul, map_natCast, ZeroCast.eq_zero,
    zero_sub, c_teich]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_right ..)) _

lemma Tile.lift_dvd {z w : W} (hz : T.rinse z ∣ T.stain T.t)
    (h : c₀ w ∈ Ideal.span {T.t, c₀ z}) : T.rinse z ∣ T.rinse w := by
  obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp h
  obtain ⟨v, hv⟩ := p_dvd_of_zero (w - (τ T.t * τ a + z * τ b)) (by
    rw [map_sub, map_add, map_mul, map_mul, c_teich, c_teich, c_teich]
    rw [← e]; ring)
  rw [sub_eq_iff_eq_add.mp hv, map_add, map_add, map_mul, T.rinse_p, map_mul, map_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz _) _)
    (dvd_add (dvd_mul_of_dvd_left hz _) (dvd_mul_right ..))

omit [PerfectRing R p] in
lemma wet_center {D : W} {g a : Gauge n E W}
    (h : Seen x y (T.rinse T.γ) (Gauge.map T.rinse g) (Gauge.map T.rinse a) (T.rinse D)) :
    center x y T.t (Gauge.map c₀ g) = Ideal.span {T.t, c₀ D} := by
  let I := center x y T.t (Gauge.map c₀ g)
  let J : Ideal R := Ideal.span {T.t, c₀ D}
  have it : T.t ∈ I := Ideal.subset_span (Set.mem_insert ..)
  have jt : T.t ∈ J := Ideal.subset_span (Set.mem_insert ..)
  have jd : c₀ D ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have residual (i) : T.t ∣ probe y (Gauge.map c₀ g) i * c₀ (drip x y T.γ i) -
      c₀ D * probe y (Gauge.map c₀ a) i := by
    rw [probe_map, probe_map, ← map_mul, ← map_mul]
    apply T.residual
    rw [map_mul, map_mul, ← probe_map, ← probe_map, ← drip_map]
    exact h i

  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact jt
    change x.blockPred _ _ _ at hi
    have r := residual i
    rw [drip, ite_eq_left hi, map_one, mul_one] at r
    have z := J.add_mem (J.mem_of_dvd r jt) (J.mul_mem_right (probe y (Gauge.map c₀ a) i) jd)
    rw [sub_add_cancel] at z
    exact z
  · rintro _ (rfl | d)
    · exact it
    rw [Set.mem_singleton_iff] at d
    subst d
    change c₀ D ∈ I
    have one := probe_dot y (Gauge.map c₀ a) y.zeroIdx
    rw [ite_eq_left rfl] at one
    rw [← mul_one (c₀ D), ← one, Finset.mul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [← mul_assoc]
    apply I.mul_mem_right
    have hz : probe y (Gauge.map c₀ g) i * c₀ (drip x y T.γ i) ∈ I := by
      rw [drip]
      split
      · apply I.mul_mem_right
        exact Ideal.subset_span (Or.inr ⟨i, ‹_›, rfl⟩)
      · apply I.mul_mem_left
        rw [Tile.γ, map_sub, map_mul, map_natCast, ZeroCast.eq_zero, zero_sub, c_teich]
        exact I.neg_mem (I.mul_mem_right _ it)
    simpa only [sub_sub_cancel] using I.sub_mem hz (I.mem_of_dvd (residual i) it)

section

variable {A B : Type} [CommRing A] [CommRing B]
variable (g a : Gauge n E A) (γ : A)

lemma drop_map (f : A →+* B) :
    drop x y (f γ) (Gauge.map f g) (Gauge.map f a) = f (drop x y γ g a) := by
  rw [drop, drop, look_eq, look_eq]
  simp only [← map_inv, Gauge.matrix_map, ← Step.map_shrink, ← map_mul]
  split <;> rfl

lemma active_block (hy : y.rank = 1) :
    (y.block y.factor y.down (matrix a⁻¹ * x.shrink γ * matrix g)).det =
      if y.down then drop x.rev y γ a g else drop x y γ g a := by
  rw [Step.det_block_one hy]
  split
  · rw [drop, look_eq, ite_eq_left ‹_›, Step.rev_rev]
  · rw [drop, look_eq, ite_eq_right ‹_›]; rfl

end

lemma watermark (hy : y.rank = 1) (good : T.Good) (hd : d.Valid x y T.γ T.α) :
    ∃ D F : W,
      T.rinse D * T.rinse F = T.rinse T.γ ∧
      center x y T.t (Gauge.map c₀ d.g) = Ideal.span {T.t, c₀ D} ∧
      (y.block y.factor y.down (d.K x T.γ)).det = if y.down then F else D := by
  have half : Half x y T.γ T.α d.g d.a := by
    constructor
    · intro e i j; exact (hd.across good.reg_α).dvd_src e
    · intro e i j; exact (hd.across' good.reg_γ good.reg_α).dvd_src e
  have wet := ((half_iff hy T.rinse T.rinse_zero good.pairReg.quot_regular).mp half).seen
  refine ⟨_, _, ?_, ?_, active_block _ _ _ hy⟩
  · rw [← drop_map, ← drop_map]
    exact wet.mul
  · apply wet_center (a := d.a)
    rwa [← drop_map]

lemma wet_expand (D : W) : ∃ a : W,
    T.rinse D = T.stain (c₀ D) + T.stain T.t * T.rinse a := by
  obtain ⟨w, hw⟩ := expand D
  refine ⟨T.ea * w, ?_⟩
  rw [map_mul, ← mul_assoc, ← T.rinse_p, T.stain_def, ← map_mul, ← map_add]
  exact congrArg T.rinse hw

lemma neighbors [IsLocalRing R] (good : T.Good) (ht : ¬ IsUnit T.t) {D F}
    (h : T.rinse D * T.rinse F = T.rinse T.γ) :
    c₀ D ∣ T.t ∨ T.t ∣ c₀ D := by
  rw [T.rinse_γ] at h
  have hdvd := T.residual (z := D * F) (w := τ T.t * (T.ea - T.eg))
    (by rw [map_mul, map_mul]; exact h)
  rw [map_mul, map_mul, c_teich] at hdvd
  obtain ⟨k, hk⟩ : T.t ∣ c₀ D * c₀ F := (dvd_sub_left (dvd_mul_right ..)).mp hdvd
  by_cases hd : IsUnit (c₀ D)
  · exact Or.inl hd.dvd
  by_cases hf : IsUnit (c₀ F)
  · exact Or.inr (hf.dvd_mul_right.mp ⟨_, hk⟩)
  suffices hu : IsUnit k from Or.inl (hu.dvd_mul_right.mp ⟨_, hk.symm⟩)

  obtain ⟨a, ha⟩ := wet_expand (T := T) D
  obtain ⟨b, hb⟩ := wet_expand (T := T) F
  have e : T.rinse (T.ea - T.eg) =
      T.rinse (τ k + τ (c₀ D) * b + a * F) := by
    apply good.stain_t.left
    beta_reduce
    rw [← h, map_add, map_add, map_mul, map_mul, ← T.stain_def, ← T.stain_def,
      mul_add, mul_add, ← map_mul T.stain, ← hk, map_mul, ha, hb]
    ring
  have res := T.residual e
  rw [map_add, map_add, map_mul, map_mul, c_teich, c_teich] at res
  let I := IsLocalRing.maximalIdeal R
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hk
  apply IsLocalRing.notMem_maximalIdeal.mpr (good.unit.map c₀)
  have hz := I.mem_of_dvd res (show T.t ∈ I from ht)
  have hz' : k + c₀ D * c₀ b + c₀ a * c₀ F ∈ I :=
    I.add_mem (I.add_mem hk (I.mul_mem_right _ hd)) (I.mul_mem_left _ hf)
  simpa only [sub_add_cancel] using I.add_mem hz hz'

theorem universal : Universal := by
  intro p n E R _ _ _ _ _ x y hy T good ht d hd
  obtain ⟨D, F, h, c, -⟩ := watermark hy good hd
  rcases neighbors good ht h with h | h
  · obtain ⟨v, hv⟩ := h
    exact ⟨_, v, hv, c.trans (Ideal.span_pair_eq_span_right_iff_dvd.mpr ⟨_, hv⟩)⟩
  · exact ⟨T.t, 1, (mul_one _).symm, c.trans (Ideal.span_pair_eq_span_left_iff_dvd.mpr h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
