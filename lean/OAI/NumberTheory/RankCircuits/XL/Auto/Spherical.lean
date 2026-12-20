module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Fricke
public import OAI.NumberTheory.RankCircuits.XL.Auto.Neighbors

/-!
# First spherical calculations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

lemma hereK_injective (q : Primes) : Function.Injective (hereK q) := by
  intro x y h
  apply kin_injective
  simpa using congrArg (evG q) h

namespace Hecke

variable (q : Primes)

lemma neighbor_mul_w (i : Fin q.val) :
    kin q (neighbor q (some i)) * w q 1 = alpha q i := by
  simp [neighbor, w, alpha, mul_assoc]

lemma w_eq_beta :
    w q 1 = beta q * kin q GL2.turn⁻¹ := by
  ext <;> simp [beta, GL2.turn_inv]

end Hecke

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]
  {q : Primes} {x : X}

lemma Reps.stable {U V : Subgroup (Kq q)} {ι : Type*} [Fintype ι] {f : ι → Kq q}
    (r : Reps U V f) (h : Stable q V x) :
    Stable q U (∑ i, hereK q (f i) • x) := by
  intro k hk
  apply (r.map _ (hereK_injective q)).fixed_trace ?_ ⟨_,hk,rfl⟩
  rintro _ ⟨_,v,rfl⟩
  exact h _ v

lemma Stable.sph_lower_one (h : Stable q (flag q 1) x) :
    Sph q (Lower q 1 x) := by
  rw [Lower_one]
  exact (Hecke.neighbor_reps q).stable h


lemma Sph.lower_one (h : Sph q x) : Lower q 1 x = (q.val + 1 : ℕ) • x := by
  rw [Lower_one]
  simp [h.eq]

lemma Lower_one_W (q : Primes) (x : X) :
    Lower q 1 (Wq q 1 • x) = Up q x + Wq q 1 • x := by
  rw [Lower_one, Fintype.sum_option, add_comm, Wq, Up_eq]
  simp_rw [← hereG_kin, ← mul_smul, ← map_mul, Hecke.neighbor_mul_w]
  simp [Hecke.neighbor]

lemma Sph.W_one (h : Sph q x) :
    Wq q 1 • x = hereG q (Hecke.beta q) • x := by
  rw [Wq, Hecke.w_eq_beta, map_mul, mul_smul, hereG_kin, h.eq]

lemma Sph.lower_one_W (h : Sph q x) :
    Lower q 1 (Wq q 1 • x) = Hec q x := by
  rw [Lower_one_W, h.W_one, Hec_eq]

lemma Sph.hec (h : Sph q x) : Sph q (Hec q x) := by
  rw [← h.lower_one_W]
  exact (h.stable _).W.sph_lower_one

lemma New.up_one (h : New q 1 x) : Up q x = -(Wq q 1 • x) := by
  rw [eq_neg_iff_add_eq_zero, ← Lower_one_W, h.right]

lemma Fixed.hec {L : Level} (h : Fixed L x) (s : Sph q x) :
    Fixed L (Hec q x) := by
  intro p
  rcases eq_or_ne p q with rfl|ne
  · exact s.hec.stable _
  exact (h p).Hec_away ne

lemma Sph.shift_eq (h : Sph q x) (g : GA)
    (hg : evG q g ∈ integral q) :
    g • x = GA.keep {q}ᶜ g • x := by
  obtain ⟨k,hk⟩ := hg
  have e : GA.keep {q}ᶜ g * hereK q k = g := by
    apply GA.ext
    intro l
    rcases eq_or_ne l q with rfl|ne
    · simp [hk]
    · simp [ne]
  rw [← h.eq k]
  rw [← mul_smul, ← mul_smul, e]
  rw [mul_smul, h.eq]

lemma Sph.shift (h : Sph q x) (g : GA) (hg : evG q g ∈ integral q) :
    Sph q (g • x) := by
  rw [h.shift_eq g hg]
  exact h.shift_of_one (by simp)

lemma Sph.shift_hec (h : Sph q x) (g : GA) (hg : evG q g ∈ integral q) :
    g • Hec q x = Hec q (g • x) := by
  rw [h.hec.shift_eq g hg, h.shift_eq g hg, Hec_shift _ (by simp)]

end OAI.NumberTheory.RankCircuits.XL.Auto
