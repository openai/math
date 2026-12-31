module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Tally
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Integral masses on a centered grid

Translate the discrete equilibrium matrix to tests on multisets (e.g.,
lists of Hodge numbers). Crucially an equilibrium urn can be made to contain
any given finite amount of padding on the grid; we can then make *exact*
profiles/test sums, and use strict negative type to detect deviations.
Also includes the integral sign-signature padding test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid

variable (h : ℕ)

/-- Membership in the centered grid of width 2h. -/
def Has (a : ℤ) : Prop := -(h : ℤ) ≤ a ∧ a ≤ h

def Fits (m : Multiset ℤ) : Prop := ∀ a ∈ m, Has h a

def point (i : Fin (2*h+1)) : ℤ := i.val - (h : ℤ)

lemma injective_point : Function.Injective (point h) := by
  intro i j hij
  unfold point at hij
  omega

lemma point_rev (i : Fin (2*h+1)) : point h i.rev = -(point h i) := by
  have := add_rev i
  unfold point
  omega

lemma has_point (i : Fin (2*h+1)) : Has h (point h i) := by
  unfold Has point
  omega

lemma has_zero : Has h 0 := by unfold Has; omega

lemma fits_zero : Fits h 0 := by simp [Fits]

variable {h} {a : ℤ} {m n : Multiset ℤ}

lemma has_neg : Has h (-a) ↔ Has h a := by unfold Has; omega

lemma Has.mem_range (ha : Has h a) : a ∈ Set.range (point h) := by
  unfold Has at ha
  let i : Fin (2*h+1) := ⟨(a+h).toNat, by omega⟩
  exact ⟨i, by change ((a+h).toNat : ℤ) - _ = _; omega⟩

lemma fits_add : Fits h (m+n) ↔ Fits h m ∧ Fits h n := by
  simp only [Fits, Multiset.mem_add, or_imp, forall_and]

lemma fits_singleton : Fits h {a} ↔ Has h a := by simp [Fits]

lemma Fits.add (hm : Fits h m) (hn : Fits h n) : Fits h (m+n) := fits_add.mpr ⟨hm,hn⟩

lemma Fits.mono (hn : Fits h n) (hle : m ≤ n) : Fits h m :=
  fun a ha => hn a (Multiset.mem_of_le hle ha)

lemma Fits.nsmul (hm : Fits h m) (r : ℕ) : Fits h (r • m) :=
  fun a ha => hm a (Multiset.mem_of_mem_nsmul ha)

lemma exists_fits (m : Multiset ℤ) : ∃ h, Fits h m := by
  let h := m.toFinset.sup Int.natAbs
  exact ⟨h, fun a ha => by
    have : a.natAbs ≤ h := Finset.le_sup (Multiset.mem_toFinset.mpr ha)
    unfold Has; omega⟩

def mirror (m : Multiset ℤ) : Multiset ℤ := m.map (-·)

lemma fits_mirror : Fits h (mirror m) ↔ Fits h m := by
  simp [Fits, mirror, has_neg]

lemma mirror_add (m n : Multiset ℤ) : mirror (m+n) = mirror m + mirror n :=
  Multiset.map_add ..

lemma mirror_nsmul (r : ℕ) (m : Multiset ℤ) : mirror (r • m) = r • mirror m :=
  Multiset.map_nsmul ..

/-! ## Equilibrium urn -/

variable (h)

/-- Base equilibrium multiset on the centered grid. We also use any
positive number of copies. -/
def urn : Multiset ℤ :=
  ∑ i : Fin (2*h+1), Multiset.replicate (mass i) (point h i)

lemma mem_urn : a ∈ urn h ↔ Has h a := by
  simp only [urn, Multiset.mem_sum, Multiset.mem_replicate]
  constructor
  · rintro ⟨i,-,-,rfl⟩; exact has_point ..
  · intro ha
    obtain ⟨i,rfl⟩ := ha.mem_range
    exact ⟨i, Finset.mem_univ _, (mass_pos _).ne', rfl⟩

lemma fits_urn : Fits h (urn h) := fun _ => (mem_urn h).mp

lemma urn_card : (urn h).card = 4^(2*h) := by
  simp [urn, Multiset.card_sum, sum_mass]

lemma mirror_urn : mirror (urn h) = urn h := by
  let e := Multiset.mapAddMonoidHom (fun x : ℤ => -x)
  change e (urn h) = urn h
  rw [urn, map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm _)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change Multiset.map (-·) (Multiset.replicate (mass i) (point h i)) =
    Multiset.replicate (mass i.rev) (point h i.rev)
  rw [Multiset.map_replicate, mass_rev, point_rev]

variable {h}

lemma Fits.pad (hm : Fits h m) :
    ∃ (r : ℕ) (p : Multiset ℤ), 0 < r ∧ m + p = r • urn h ∧ Fits h p := by
  let r := m.card+1
  have le : m ≤ r • urn h := by
    refine Multiset.le_iff_count.mpr (fun a => ?_)
    rcases Nat.eq_zero_or_pos (m.count a) with h0|ha
    · rw [h0]; exact Nat.zero_le _
    have : 0 < (urn h).count a := by
      rw [Multiset.count_pos, mem_urn]
      exact hm a (Multiset.count_pos.mp ha)
    rw [Multiset.count_nsmul]
    exact (Multiset.count_le_card ..).trans
      ((Nat.le_succ m.card).trans (Nat.le_mul_of_pos_right _ this))
  obtain ⟨p,hp⟩ := exists_add_of_le le
  refine ⟨r,p,Nat.succ_pos _,hp.symm,?_⟩
  have hfit := (fits_urn h).nsmul r
  rw [hp, fits_add] at hfit
  exact hfit.2

lemma Has.tally_urn (ha : Has h a) :
    tally (urn h) (fun b => entry (a-b)) =
      (urn h).card * rate (2*h) true := by
  rw [urn_card, Nat.cast_pow, Nat.cast_ofNat]
  have h' := ha
  unfold Has at h'
  rw [urn, tally_sum_left,
    ← equilibrium (2*h) (d := a+h) (by omega) (by omega), potential]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tally_replicate, nsmul_eq_mul, entry_comm, point,
    show (i.val : ℤ) - h - a = i.val - (a+h) by omega]

/-- Total interaction. -/
def interaction (m n : Multiset ℤ) : ℝ :=
  tally m (fun a => tally n (fun b => entry (a-b)))

lemma Fits.interaction_urn (hm : Fits h m) (r : ℕ) :
    interaction m (r • urn h) = m.card * ((r • urn h).card : ℝ) * rate (2*h) true := by
  rw [mul_assoc, ← nsmul_eq_mul, ← tally_const m]
  refine tally_congr (fun a ha => ?_)
  rw [tally_nsmul, (hm a ha).tally_urn, nsmul_eq_mul, Multiset.card_nsmul, Nat.cast_mul, mul_assoc]

lemma interaction_comm (m n : Multiset ℤ) : interaction m n = interaction n m :=
  (tally_comm m n (fun a b => entry (a-b))).trans
    (tally_congr fun _ _ => tally_congr fun _ _ => entry_comm ..)

lemma interaction_add (m n p : Multiset ℤ) :
    interaction (m+n) p = interaction m p + interaction n p :=
  tally_add_left ..

lemma interaction_add_right (m n p : Multiset ℤ) :
    interaction m (n+p) = interaction m n + interaction m p := by
  rw [interaction_comm, interaction_add, interaction_comm n, interaction_comm p]

private lemma coeffs (hm : Fits h m) (f : ℤ → ℝ) :
    tally m f = ∑ i : Fin (2*h+1), (m.count (point h i) : ℝ) * f (point h i) := by
  simpa only [nsmul_eq_mul] using tally_eq_sum m f (injective_point h)
    (fun a ha => (hm a ha).mem_range)

private lemma coeffs_total (hm : Fits h m) :
    ∑ i : Fin (2*h+1), (m.count (point h i) : ℝ) = m.card := by
  simpa [nsmul_eq_mul] using (coeffs hm (fun _ => 1)).symm

private lemma interaction_eq (hm : Fits h m) (hn : Fits h n) :
    interaction m n =
      ∑ i, (m.count (point h i) : ℝ) *
        ∑ j, (n.count (point h j) : ℝ) * entry ((i.val : ℤ)-j.val) := by
  simp only [interaction, coeffs hm, coeffs hn, point]
  simp only [sub_sub_sub_cancel_right]

lemma interaction_rigid (hm : Fits h m) (hn : Fits h n) (hc : m.card = n.card)
    (hineq : interaction m n + interaction n m ≤ interaction m m + interaction n n) :
    m = n := by
  let x (i : Fin (2*h+1)) : ℝ := (m.count (point h i) : ℝ) - n.count (point h i)
  have hx : ∑ i, x i = 0 := by
    simp only [x, Finset.sum_sub_distrib, coeffs_total hm, coeffs_total hn, hc, sub_self]
  have he : ∀ i, x i = 0 := by
    apply rigid x hx
    rw [interaction_eq hm hn, interaction_eq hn hm, interaction_eq hm hm,
      interaction_eq hn hn] at hineq
    simp only [x, sub_mul, Finset.sum_sub_distrib, mul_sub]
    linear_combination hineq
  refine Multiset.ext.mpr (fun a => ?_)
  by_cases ha : Has h a
  · obtain ⟨i,rfl⟩ := ha.mem_range
    exact_mod_cast sub_eq_zero.mp (he i)
  rw [Multiset.count_eq_zero.mpr (fun h => ha (hm a h)),
      Multiset.count_eq_zero.mpr (fun h => ha (hn a h))]

/-- If two equal-size lists are jointly at equilibrium, their average cross
cost exceeds the equilibrium value unless equal. -/
lemma pair_rigid (hc : m.card = n.card) {r : ℕ} (he : m+n = r • urn h)
    (hineq : interaction m n ≤ m.card * (n.card : ℝ) * rate (2*h) true) :
    m = n := by
  have hf : Fits h (m+n) := he.symm ▸ (fits_urn h).nsmul r
  obtain ⟨hm,hn⟩ := fits_add.mp hf
  apply interaction_rigid hm hn hc
  have eq := hf.interaction_urn r
  rw [← he, interaction_add, interaction_add_right m,
    interaction_add_right n, Multiset.card_add, Nat.cast_add, hc] at eq
  rw [hc] at hineq
  linear_combination 4 * hineq - eq + 2 * interaction_comm n m

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid

/-!
## Detect signs by integral equilibrium padding

Abstract form of the sign-detection argument over ℚ in P8
`thm:infinity-signs`. We directly test the discrepancy and double to
clear parity; no small-parameter variation needed (and as in the rest
of this approach we will be using a comparison at a *single* coefficient
identification, so no weak approximation).
-/


namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid

/-- `Sat G s t` indicates an attainable profile with common labels G
(after angles have already been proved), geometric signature s and
automorphic signature t. -/
structure SignTests (Sat : Multiset ℤ → ℤ → ℤ → Prop) : Prop where
  zero : Sat 0 0 0
  add {m n s t u v} : Sat m s t → Sat n u v → Sat (m+n) (s+u) (t+v)
  pair a : Sat ({a}+{-a}) 0 0
  plus : Sat {0} 1 1
  minus : Sat {0} (-1) (-1)
  /-- At equilibrium, comparison reduces to nonnegative parity product. -/
  compare {h r : ℕ} {s t v} : 0 < r →
    Sat (r • urn h) s t → Sat (r • urn h) s v → 0 ≤ t * v

namespace SignTests

variable {Sat : Multiset ℤ → ℤ → ℤ → Prop}
variable (T : SignTests Sat)
include T

lemma symm (m : Multiset ℤ) : Sat (m + mirror m) 0 0 := by
  induction m using Multiset.induction with
  | empty => simpa [mirror] using T.zero
  | @cons a m ih =>
    rw [← Multiset.singleton_add, mirror_add, add_add_add_comm]
    have hp : Sat ({a} + mirror {a}) 0 0 := by
      simpa [mirror] using T.pair a
    simpa only [add_zero] using T.add hp ih

/-- We can realize any even signature on some symmetric reserve. -/
lemma reserve (s : ℤ) : ∃ m, Sat (m + mirror m) (2*s) (2*s) := by
  have step (m : Multiset ℤ) (u v : ℤ) (hv : Sat {0} v v)
      (hm : Sat (m + mirror m) (2*u) (2*u)) :
      Sat ((m + {0}) + mirror (m + {0})) (2*(u+v)) (2*(u+v)) := by
    rw [mirror_add, add_add_add_comm, show mirror {0} = {0} by simp [mirror],
      mul_add, two_mul v]
    exact T.add hm (T.add hv hv)
  induction s using Int.induction_on with
  | zero => exact ⟨0, by simpa using T.symm 0⟩
  | succ s ih => obtain ⟨m,hm⟩ := ih; exact ⟨_, step m _ 1 T.plus hm⟩
  | pred s ih => obtain ⟨m,hm⟩ := ih; exact ⟨_, step m _ (-1) T.minus hm⟩

private lemma add_symm {m n : Multiset ℤ} {s t u v}
    (hm : Sat (m + mirror m) s t) (hn : Sat (n + mirror n) u v) :
    Sat ((m+n) + mirror (m+n)) (s+u) (t+v) := by
  rw [mirror_add, add_add_add_comm]
  exact T.add hm hn

lemma compare_symm {m n : Multiset ℤ} {s t v}
    (hm : Sat (m + mirror m) s t) (hn : Sat (n + mirror n) s v) :
    0 ≤ t * v := by
  obtain ⟨h,hfit⟩ := exists_fits (m+n)
  obtain ⟨r,p,hr,e,-⟩ := hfit.pad
  have hm' := T.add_symm (T.add_symm hm (T.symm n)) (T.symm p)
  have hn' := T.add_symm (T.add_symm (T.symm m) hn) (T.symm p)
  rw [e, mirror_nsmul, mirror_urn, ← add_nsmul] at hm' hn'
  simp only [add_zero, zero_add] at hm' hn'
  exact T.compare (Nat.add_pos_left hr _) hm' hn'

/-- A profile and its mirror (which can simply be itself if symmetric)
must have signatures matched.

Doubled test: the actual side has nominal signatures (4s,4t), then we
add references giving −2(s+t) to both; for the other side take references
giving 2(s−t). Geometric signatures now agree, automorphic ones are
opposite. Thus they vanish.
-/
lemma rigid {m : Multiset ℤ} {s t} (hm : Sat m s t) (hr : Sat (mirror m) s t) :
    s = t := by
  obtain ⟨p,hp⟩ := T.reserve (-(s+t))
  obtain ⟨q,hq⟩ := T.reserve (s-t)
  have h := T.add hm hr
  have hx := T.add_symm (T.add_symm h h) hp
  rw [show s+s+(s+s) + 2*(-(s+t)) = 2*(s-t) by ring,
    show t+t+(t+t) + 2*(-(s+t)) = -(2*(s-t)) by ring] at hx
  have hn := T.compare_symm hx hq
  rw [neg_mul, neg_nonneg, ← sq] at hn
  have hz := sq_eq_zero_iff.mp (hn.antisymm (sq_nonneg _))
  omega

end SignTests
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid
