module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ring
public import OAI.NumberTheory.Langlands.Witt.Peel.PeelIdeal
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil

/-! # Peeled digit in a finite Witt vector -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.JetRing

open Witt.Peel AG

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [PerfectRing R p] [ZeroCast R p]
variable {l : ℕ∞} (t : R) (k : ℕ)

/-- The leading digit after peeling. Depends only on the first `p^k + 1` digits. -/
def nib (x : JetRing p l R) : R := lead t (p^k) x.out

lemma map_nib {S : Type} [CommRing S] [PerfectRing S p] [ZeroCast S p] (f : R →+* S)
    (x : JetRing p l R) :
    f (nib t k x) = nib (f t) k (map f x) := by rw [nib,nib,map_lead,out_map]

lemma nib_zero (x : JetRing p l R) (h : 0 < l) :
    nib 0 k x = residue h x := by
  rw [nib,lead_zero,WittVector.constantCoeff_apply,← residue_of h,of_out]

variable {k}

lemma nib_of (h : ((p^k + 1 : ℕ) : ℕ∞) ≤ l) (x : WittVector p R) :
    nib t k (of (l := l) x) = lead t (p^k) x := by
  rw [nib]
  apply lead_congr
  rw [← of_eq_zero_iff_dvd, ← lower_of h, map_sub of, of_out, sub_self, map_zero]

lemma nib_lower {m : ℕ∞} (h : ((p^k + 1 : ℕ) : ℕ∞) ≤ l) (g : l ≤ m) (x : JetRing p m R) :
    nib t k (lower g x) = nib t k x := by
  obtain ⟨x,rfl⟩ := of_surjective x
  rw [lower_of,nib_of t h,nib_of t (h.trans g)]

variable {t} {d : R}
variable (hd : d ∣ t^(p^k)) (pos : 0 < l) (sz : ((p^k + 1 : ℕ) : ℕ∞) ≤ l)
open _root_.WittVector (teichmuller)

include hd pos

lemma nib_chop {x : JetRing p l R} (hx : d ∣ nib t k x) :
    ∃ q w, x = of (gap t p) * q + of (teichmuller p d) * w ∧
      nib t k x = d * residue pos w := by
  obtain ⟨q,w,he,h⟩ := split_of_dvd hd hx
  refine ⟨of q, of w,?_, by rw [residue_of]; exact h⟩
  rw [← map_mul, ← map_mul, ← map_add]
  exact (of_out x).symm.trans (congrArg of he)

include sz

lemma nib_stitch {x q w : JetRing p l R}
    (he : x = of (gap t p) * q + of (teichmuller p d) * w) :
    ∃ r, nib t k x = d * (residue pos w + t*r) := by
  obtain ⟨q,rfl⟩ := of_surjective q
  obtain ⟨w,rfl⟩ := of_surjective w
  rw [he,← map_mul, ← map_mul, ← map_add, nib_of t sz, residue_of]
  exact lead_of_split hd rfl


lemma nib_comb {ι : Type} [Fintype ι] {y a : JetRing p l R} {x m : ι → JetRing p l R}
    (he : y = of (gap t p) * a + ∑ i, m i * x i)
    (hx : ∀ i, d ∣ nib t k (x i)) :
    t*d ∣ nib t k y - ∑ i, residue pos (m i) * nib t k (x i) := by
  choose q w eq hw using fun i => nib_chop hd pos (hx i)
  have e : y = of (gap t p) * (a + ∑ i, m i * q i) +
      of (teichmuller p d) * (∑ i, m i * w i) := by
    rw [he, mul_add, add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [eq i,mul_add,mul_left_comm (m i),mul_left_comm (m i)]
  obtain ⟨r,hr⟩ := nib_stitch hd pos sz e
  refine ⟨r,?_⟩
  rw [hr,map_sum,mul_add,Finset.mul_sum,← mul_assoc,mul_comm d t]
  convert (add_sub_cancel_left _ _) using 2
  apply Finset.sum_congr rfl
  intro i _
  rw [hw i,mul_left_comm _ d,map_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.JetRing
