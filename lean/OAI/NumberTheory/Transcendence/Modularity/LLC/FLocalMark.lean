module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FMarkings
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CBasicLinks

/-! # Local components of markings

At `p ≠ q`, extract compatible isomorphisms between the groups
of standard column vectors mod p^r and the groups of p^r-torsion
points of the elliptic curve. In the supersingular case these detect
all markings together. We also relate them under a link.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

namespace Markings
open Function Matrix

variable {q p : Nat.Primes} {d : ℕ} {k : Type} [Field k] {m n : DLvl q d}

lemma level_pow (d : ℕ) (h : p ≠ q) (r : ℕ) :
    ∃ m : DLvl q d, p.val ^ r ∣ m.lvl := by
  let a := Lvl.twenty.mul (p.val ^ r) (pow_pos p.prop.pos _)
  have ha : Safe q a := (Lvl.safe_twenty _).mono (Lvl.le_mul ..)
  refine ⟨ha.dlvl d,?_⟩
  change _ ∣ (ha.setDepth d : ℕ)
  rw [← Lvl.le_depth_iff, Lvl.Safe.depth_setDepth, ite_eq_right h, Lvl.le_depth_iff]
  exact dvd_mul_left ..

variable (A : Markings q d k)

def markP (h : p ≠ q) (r : ℕ) : Vec (p.val ^ r) →+ A.E.Pt :=
  (A.mark (level_pow d h r).choose).comp (Vec.inc (level_pow d h r).choose_spec)

private lemma restrict_eq {s : ℕ} (hm : s ∣ m.lvl) (hn : s ∣ n.lvl) (v : Vec s) :
    A.mark m (Vec.inc hm v) = A.mark n (Vec.inc hn v) := by
  rw [← A.compat (show m ≤ m ⊔ n from le_sup_left), Vec.inc_inc,
      ← A.compat (show n ≤ m ⊔ n from le_sup_right), Vec.inc_inc]

lemma markP_eq (h : p ≠ q) (r : ℕ) (hm : p.val ^ r ∣ m.lvl) (v) :
    A.markP h r v = A.mark m (Vec.inc hm v) :=
  A.restrict_eq _ _ _

lemma markP_killed (h : p ≠ q) (r : ℕ) (v) :
    p.val ^ r • A.markP h r v = 0 := by rw [← map_nsmul, Vec.order,map_zero]


section
variable [CharP k q.val]

private lemma markP_iff (h : p ≠ q) (r : ℕ) :
    Injective (A.markP h r) ∧
    ∀ P : A.E.Pt, p.val ^ r • P = 0 → ∃ v, A.markP h r v = P := by
  obtain ⟨m,hm⟩ := level_pow d h r
  have hq : ¬ IsUnit (q.val : k) := by simp
  let l := m.safe.away
  have hl : p.val ^ r ∣ l := by
    rw [← Lvl.le_depth_iff, Lvl.Safe.depth_away, ite_eq_right h, Lvl.le_depth_iff]
    exact hm
  obtain ⟨_, hα⟩ := A.modeled m
  have hβ := hα.restrict m.safe.away_le (Lvl.good_of_unit (m.safe.away_unit hq))
  let f : Vec l →+ A.E.Pt := ((A.atLevel m).restrict m.safe.away_le).mark
  have inj : Injective f := (hβ.full (m.safe.away_unit hq)).injective
  have eq (v) : A.markP h r v = f (Vec.inc hl v) := by
    change _ = A.mark m (Vec.inc m.safe.away_le (Vec.inc hl v))
    rw [Vec.inc_inc]
    exact A.markP_eq ..
  refine ⟨?_, fun P hP => ?_⟩
  · intro x y e; rw [eq,eq] at e; exact Vec.inc_injective hl (inj e)
  obtain ⟨v,hv⟩ : ∃ v, f v = P := hβ.onto P
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_of_nsmul_eq_zero hP).trans hl))
  obtain ⟨w,rfl⟩ := (Vec.mem_range_inc hl v).mpr (inj (by rw [map_nsmul,hv,hP,map_zero]))
  exact ⟨w,(eq w).trans hv⟩

lemma markP_injective (h : p ≠ q) (r : ℕ) :
    Injective (A.markP h r) := (A.markP_iff h r).1

lemma markP_onto (h : p ≠ q) (r : ℕ) (P) (hP : p.val ^ r • P = 0) :
    ∃ v, A.markP h r v = P := (A.markP_iff h r).2 P hP

end

lemma markP_inc (h : p ≠ q) {r s : ℕ} (hrs : p.val ^ r ∣ p.val ^ s) (v) :
    A.markP h s (Vec.inc hrs v) = A.markP h r v := by
  obtain ⟨_,hm⟩ := level_pow d h s
  rw [A.markP_eq h s hm, Vec.inc_inc, A.markP_eq h r (hrs.trans hm)]

lemma markP_step (h : p ≠ q) (r : ℕ) (v) :
    p.val • A.markP h (r+1) v = A.markP h r (Vec.reduce (pow_dvd_pow _ (Nat.le_succ r)) v) := by
  rw [← A.markP_inc h (pow_dvd_pow _ (Nat.le_succ r)), Vec.inc_reduce,
    show p.val^(r+1) / p.val^r = p.val by
      rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos p.prop.pos _)],
    map_nsmul]

variable {A} {B : Markings q d k} {φ : A.E.Hom B.E}

private lemma noPow {G : Type*} [AddCommGroup G]
    (H : ∀ x : G, q.val • x = 0 → x = 0) {n : ℕ} {x : G}
    (h : q.val ^ n • x = 0) : x = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ',mul_smul] at h; exact ih (H _ h)

/-- Local components detect all markings together in the supersingular case. -/
lemma map_mark (ss : ∀ P : B.E.Pt, q.val • P = 0 → P = 0)
    (hp : ∀ (p : Nat.Primes) (h : p ≠ q) r v,
      φ.pt (A.markP h r v) = B.markP h r v) (m : DLvl q d) (v) :
    φ.pt (A.mark m v) = B.mark m v := by
  let δ := φ.pt.comp (A.mark m) - B.mark m
  apply sub_eq_zero.mp
  change δ v = 0
  suffices h : addOrderOf (δ v) = 1 by
    simpa [h] using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl (addOrderOf (δ v)))
  by_contra h
  obtain ⟨p,hp0,hpd⟩ := Nat.exists_prime_and_dvd h

  let ℓ : Nat.Primes := ⟨p,hp0⟩
  have hm : ℓ.val ^ (m.lvl.depth ℓ) ∣ m.lvl := Lvl.le_depth_iff.mp le_rfl
  apply Nat.not_dvd_ordCompl hp0 m.lvl.ne
  apply hpd.trans
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [← map_nsmul]
  change δ ((m.lvl.val / ℓ.val ^ (m.lvl.depth ℓ)) • v) = 0
  rw [← Vec.inc_reduce hm]
  generalize Vec.reduce hm v = w
  rcases eq_or_ne ℓ q with h|h
  · apply noPow ss (n := m.lvl.depth ℓ)
    rw [show q.val = ℓ.val from congrArg (·.val) h.symm, ← map_nsmul, ← map_nsmul, Vec.order, map_zero,map_zero]
  · apply sub_eq_zero.mpr
    rw [AddMonoidHom.comp_apply, ← A.markP_eq h _ hm, ← B.markP_eq h _ hm, hp]

lemma col_compat (A : Markings q d k) (h : m ≤ n) (x) :
    (A.atLevel n).col ((n.lvl.val / m.lvl.val) • x) = (A.atLevel m).col x := by
  rw [← Mark.restrict_col]
  exact A.compat h _

lemma col_markP (A : Markings q d k) (h : p ≠ q) (r) (hm : p.val ^ r ∣ m.lvl)
    (x) :
    (A.atLevel m).col ((m.lvl.val / p.val ^ r) • x) =
      A.markP h r (Col.mod _ x) := by
  rw [← Mark.restrict_col _ hm]
  exact (A.markP_eq h r hm _).symm


lemma col_link {g : GLAd} (hs : Scaled m n g)
    (hl : ColLink (A.atLevel n) (B.atLevel m) hs φ) (x) :
    φ.pt ((A.atLevel m).col x) = (B.atLevel m).col (hs.right *ᵥ x) := by
  rw [← A.col_compat (show m ≤ n from hs.le)]
  exact hl.right x

lemma markP_link {g : GLAd} (hs : Scaled m n g)
    (hl : ColLink (A.atLevel n) (B.atLevel m) hs φ)
    (h : p ≠ q) (r) (hm : p.val ^ r ∣ m.lvl) (x) :
    φ.pt (A.markP h r (Col.mod _ x)) =
      B.markP h r (Col.mod _ (hs.right *ᵥ x)) := by
  rw [← A.col_markP h r hm, ← B.col_markP h r hm, col_link hs hl, mulVec_smul]

end Markings

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
