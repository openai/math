module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Sonar
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Runoff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

open Fiber

variable {p q l : Primes}

lemma transfer_det (i) : (Hecke.transfer l i).det = uniformizer l := by
  cases i <;> simp [Hecke.transfer, Hecke.alpha, Hecke.beta]

namespace Bay
variable (b : Bay p)

lemma in_alt (ne : q ≠ l) {x : b.H} (hx : Inert q x) :
    Hec l (Hec l x) - (l.val + 1) • (l.val + 1) • x ∈ Alt q b.H := by
  have cnt (y : b.H) : (l.val+1) • y = ∑ _ : Option (Fin l.val), y := by simp
  rw [Hec_formula, Hec_formula, cnt x, cnt, ← Finset.sum_sub_distrib]
  refine (Alt q b.H).sum_mem fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (Alt q b.H).sum_mem fun j _ => ?_
  let z := (GL2.scalar (uniformizer l))⁻¹
  have zfix : hereG l z • x = x := by
    rw [map_inv, inv_smul_eq_iff]
    exact (x.centered _ (Zq_mem_center l)).symm
  have d := Alt.diff (g := hereG l (Hecke.transfer l i * Hecke.transfer l j * z))
    (evG_hereG_ne ne _) ?_ hx
  · rwa [map_mul, map_mul, mul_smul, zfix, mul_smul] at d
  intro r
  by_cases h : r = l
  · subst r
    simp [transfer_det, z, sq]
  · simp [h]

variable [Sea] [Chebot] [Width] [Cofree]

lemma unroll (lp : l ≠ p) (a : ℤ_[p]) (ha : IsUnit (b.seed.trFr l - a))
    {x : b.H} (hx : Inert q x) (sx : Sph l x) :
    ∃ y, Inert q y ∧ Sph l y ∧ Hec l y - a • y = x := by
  have u : IsUnit (a - b.seed.tr (Fr l)) := by simpa using! ha.neg
  have m := b.mist (Fr l)
  obtain ⟨y,e⟩ := m.surjective u x
  change b.tr _ y - a • y = x at e
  have sy : Sph l y := by
    intro k _
    apply m.injective u
    change b.tr _ _ - a • hereK l k • y = b.tr _ _ - a • y
    rw [tr_ga, ← smul_comm (hereK l k) a y, ← smul_sub, e, sx.eq]
  refine ⟨y, fun t h => ?_, sy, (b.es lp sy) ▸ e⟩
  apply m.injective u
  change b.tr _ _ - a • loc q t • y = b.tr _ _ - a • y
  have he : b.tr (Fr l) (loc q t • y) = loc q t • b.tr (Fr l) y :=
    b.ringing.move _ _ _
  rw [he, smul_comm a, ← smul_sub, e, hx t h]

lemma alt {x : b.H} (hx : Inert q x) : x ∈ Alt q b.H := by
  obtain ⟨l, ⟨hp,hm⟩, lp, lq, sx⟩ := ((b.skews knows).and_eventually
    ((eventually_cofinite_ne p).and ((eventually_cofinite_ne q).and (eventually_sph x)))).exists
  obtain ⟨_,hy,sy,rfl⟩ := b.unroll lp _ hp hx sx
  obtain ⟨z,hz,-,rfl⟩ := b.unroll lp _ hm hy sy
  rw [neg_smul, sub_neg_eq_add, Hec_add, Hec_smul, smul_add,
    ← sub_sub, add_sub_cancel_right, ← Nat.cast_succ,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact b.in_alt lq.symm hz
