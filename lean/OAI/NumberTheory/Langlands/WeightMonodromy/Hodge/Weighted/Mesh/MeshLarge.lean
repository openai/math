module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Mesh
import OAI.ArithmeticGeometry.Langlands.Packing
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Large meshes over number fields
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.NumberField

namespace Mesh

open ArithmeticGeometry.Langlands

variable {E : Type} [Field E] [NumberField E]
    {S : AddSubgroup (𝓞 E)} {d k : ℕ} {B : ℝ}

private theorem residue (n : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (f : 𝓞 E →+* F),
      Function.Surjective f ∧ (d : F) ≠ 0 ∧ (k : F) ≠ 0 ∧ n < Fintype.card F := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (n+d+k+1)
  obtain ⟨v, hv⟩ := FinPlace.p_surjective (K := E) ⟨p,hp'⟩
  have hpv : v.p.val = p := congrArg Subtype.val hv
  let F := 𝓞 E ⧸ v.asIdeal
  let : Fintype F := Fintype.ofFinite _
  have ne {t : ℕ} (ht : 0 < t) (hlt : t < p) : (t : F) ≠ 0 := by
    rw [Ne, ringChar.spec]
    exact fun h => (not_le_of_gt (show t < v.p.val by omega)) (Nat.le_of_dvd ht h)
  refine ⟨F, Ideal.Quotient.field _, inferInstance,
    Ideal.Quotient.mk v.asIdeal, Ideal.Quotient.mk_surjective, ne hd (by omega), ne hk (by omega), ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact lt_of_lt_of_le (show n < v.p.val by omega) v.p_le_q

/-- Arbitrarily large meshes adapted to S, if S contains all multiples
of some positive integer. -/
theorem exists_large (hd : 0 < d) (hk : 0 < k)
    (hS : ∀ x : 𝓞 E, ↑k * x ∈ S)
    (B : ℝ) : ∃ m : Mesh S d, B ≤ m.R := by
  obtain ⟨A, hA, b⟩ := House.exists_smallSpan E
  let C := 3 * k * (Module.finrank ℚ E * A)^2
  obtain ⟨F, _, _, f, hf, hd', hk', big⟩ :=
    residue (E := E) (boxes E (2 * max B 1)^2 + 2 * boxes E C ^2) hd hk
  let R := (Nat.card F : ℝ) ^ (Module.finrank ℚ E : ℝ)⁻¹
  have hq : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos
  have hR : 0 < R := by unfold R; positivity
  have h : (Nat.card F : ℝ) = R ^ Module.finrank ℚ E :=
    (Real.rpow_inv_natCast_pow hq.le Module.finrank_pos.ne').symm
  have inj : Set.InjOn f {x | house (x : E) ≤ R/3} := by
    intro x hx y hy e
    by_contra ne
    exact (show R/3 + R/3 < R by linarith).not_ge
      ((House.spacing_ker f hf hR.le h (x := x-y) (by rw [map_sub,e,sub_self]) (sub_ne_zero.mpr ne))
        |>.trans ((house_sub ..).trans (add_le_add hx hy)))
  have rep (z : F) : ∃ x ∈ S, f x = z ∧ house (x : E) ≤ R/3 * C := by
    obtain ⟨x,hx,hx',-⟩ := b.onto f hf hR.le h (z/k)
    refine ⟨_, hS x, by rw [map_mul,map_natCast,hx,mul_div_cancel₀ _ hk'], ?_⟩
    change house ((k:E) * x) ≤ _
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg _)).trans_eq (by unfold C; ring)
  obtain ⟨m,hm⟩ := large f (B := max B 1) (by positivity) (by positivity) hd' inj rep big
  exact ⟨m,(le_max_left _ _).trans hm⟩

end Mesh
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
