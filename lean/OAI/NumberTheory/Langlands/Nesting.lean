module

public import OAI.NumberTheory.Langlands.Ripcord
public import OAI.NumberTheory.Langlands.SparseDefs
import Mathlib.Combinatorics.Hall.Finite

/-!
# Nesting equally likely readings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section
open Function

variable {Ω A B : Type} [Finite Ω] [Nonempty Ω]

namespace Equip
variable {f : Ω → A} {g : Ω → B}

/-- If `Ω ≃ A × R ≃ B × R`, match A to B through Ω. -/
private lemma marriage {R : Type} (e : Ω ≃ A × R) (u : Ω ≃ B × R) :
    ∃ h : A ≃ B, ∀ a, ∃ ω : Ω, (e ω).1 = a ∧ (u ω).1 = h a := by
  classical
  have : Finite A := Finite.of_surjective _ (prod_fst.comp (equiv e)).surjective
  have : Finite B := Finite.of_surjective _ (prod_fst.comp (equiv u)).surjective
  have : Finite R := Finite.of_surjective _ (prod_snd.comp (equiv e)).surjective
  have : Nonempty R := ⟨(e Classical.ofNonempty).2⟩
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite R
  let g := e.symm.trans u
  let t (a : A) := Finset.univ.image (fun r ↦ (g (a, r)).1)
  have hall (s : Finset A) : s.card ≤ (s.biUnion t).card := by
    -- Flow on each edge: count the samples realizing that pair
    let i : s × R → (s.biUnion t) × R := fun x ↦
      (⟨(g (x.1, x.2)).1, Finset.mem_biUnion.mpr ⟨x.1, x.1.2,
        Finset.mem_image.mpr ⟨x.2, Finset.mem_univ _, rfl⟩⟩⟩, (g (x.1, x.2)).2)
    have hi : Injective i := fun x y h ↦ by
      have eq : (x.1.val, x.2) = (y.1.val, y.2) :=
        g.injective (congrArg (fun p ↦ (p.1.val, p.2)) h)
      exact Prod.ext (Subtype.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
    refine Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := R))
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective i hi
  obtain ⟨h, ih, mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp hall
  have bij : Bijective h := (Fintype.bijective_iff_injective_and_card _).mpr ⟨ih,
    Nat.mul_right_cancel (Fintype.card_pos (α := R))
      (by simpa only [Fintype.card_prod] using Fintype.card_congr g)⟩
  refine ⟨.ofBijective h bij, fun a ↦ ?_⟩
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (mem a)
  exact ⟨e.symm (a, r), by rw [e.apply_symm_apply], hr⟩

/-- Simultaneously "snap" one reading to a function of another, along occupied edges.
Each value `a` gets assigned a *single* value `k a` that jointly occurs, and the new
reading retains uniform distribution. -/
theorem exists_snap (hf : Equip f) (hg : Equip g) (h : Nat.card B ∣ Nat.card A) :
    ∃ k : A → B, Equip k ∧ ∀ a, ∃ ω : Ω, f ω = a ∧ g ω = k a := by
  have : Nonempty B := ⟨g Classical.ofNonempty⟩
  have : Finite B := Finite.of_surjective _ hg.surjective
  obtain ⟨n, hn⟩ := h
  obtain ⟨R, e, he⟩ := hf
  obtain ⟨S, u, hu⟩ := hg
  have : Finite R := Finite.of_surjective _ (prod_snd.comp (equiv e)).surjective
  have : Finite S := Finite.of_surjective _ (prod_snd.comp (equiv u)).surjective
  have card : Nat.card S = Nat.card (Fin n × R) := by
    refine Nat.mul_left_cancel (Nat.card_pos (α := B)) ?_
    rw [Nat.card_prod, Nat.card_fin, ← mul_assoc, ← hn, ← Nat.card_prod, ← Nat.card_prod,
      ← Nat.card_congr e, ← Nat.card_congr u]
  obtain ⟨c⟩ := Finite.card_eq.mp card
  let v := u.trans (((Equiv.refl B).prodCongr c).trans (Equiv.prodAssoc ..).symm)
  obtain ⟨i, hi⟩ := marriage e v
  refine ⟨Prod.fst ∘ i, prod_fst.comp (equiv i), fun a ↦ ?_⟩
  obtain ⟨ω, h₁, h₂⟩ := hi a
  exact ⟨ω, (he ω).trans h₁, (hu ω).trans (congrArg Prod.fst h₂)⟩

end Equip
namespace Book
variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] {K : Book Ω X}

/-- Correlation of a negative with an almost nested positive reading.
Importantly there is no loss from the norm of the positive reading. -/
lemma Sparse.abs_pairing_of_nearly_le (h : K.Sparse)
    (r s : Reading Ω) {c : ℝ}
    (near : ∃ t : Reading Ω, t ≤ r ∧ s.toll t ≤ c) :
    |pairing (K r.negPoint) (K s.point)| ≤
      dist (K r.negPoint) 0 * √(200 * K.rate * (1 + c)) := by
  obtain ⟨t, ht, cost⟩ := near
  have d : dist (K s.point) (K t.point) ≤ √(200 * K.rate * (1 + c)) :=
    Real.le_sqrt_of_sq_le <| (h _ _).trans (mul_le_mul_of_nonneg_left
      (by gcongr) (mul_nonneg (by norm_num) K.rate_nonneg))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d dist_nonneg)
  have q := abs_pairing_sub_le (K s.point) (K t.point) (K r.negPoint)
  rw [pairing_comm, pairing_comm (K t.point), K.pairing_neg_pos_of_le ht, sub_zero, mul_comm] at q
  exact q

end Book
