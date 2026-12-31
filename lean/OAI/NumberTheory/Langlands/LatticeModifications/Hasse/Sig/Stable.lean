module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin

/-! # The stable permutation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig

variable {b n : ℕ} (s : Sig b n)

/-- Properties of realized signatures. Mass is conservation of changes
in rank (take the difference of the two formulas). Block is order in
the helper index, even varying states. -/
structure Stable : Prop where
  block (i k : s.State) {j l} : j < l → s.go i j ≤ s.go k l
  mass (i : s.State) : ∑ j, s.rank (s.go i j) =
    s.rank i + ∑ j, s.rank (s.go ⊥ j)

/-- A jump, specified by upper endpoint. -/
def Jump := {i : s.State // ⊥ < i}

instance : Fintype s.Jump := by unfold Jump; infer_instance

variable {s}

namespace Jump

def hi (a : s.Jump) : s.State := a.1

@[ext] lemma ext {a a' : s.Jump} (he : a.hi = a'.hi) : a = a' := Subtype.ext he

def lo (a : s.Jump) : s.State :=
  (Finset.univ.filter (· < a.hi)).max'
    ⟨⊥,Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩

lemma lt (a : s.Jump) : a.lo < a.hi := by
  have m : a.lo ∈ Finset.univ.filter (· < a.hi) := Finset.max'_mem _ _
  exact (Finset.mem_filter.mp m).2

lemma le_lo {a : s.Jump} {i} (h : i < a.hi) : i ≤ a.lo :=
  Finset.le_max' (Finset.univ.filter (· < a.hi)) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

def width (a : s.Jump) : ℕ := s.rank a.hi - s.rank a.lo

lemma width_pos (a : s.Jump) : 0 < a.width := Nat.sub_pos_of_lt a.lt

end Jump

namespace Stable

/-- Incidence from an old jump through a helper to a new jump. -/
def Carries (a : s.Jump) (j : Fin (2*b)) (c : s.Jump) : Prop :=
  s.go a.lo j < c.hi ∧ c.hi ≤ s.go a.hi j

variable (h : s.Stable)
include h

lemma carries_exists (a : s.Jump) : ∃ j c, Carries a j c := by
  by_contra hn
  have he (j) : s.go a.lo j = s.go a.hi j := by
    refine (s.go_mono a.lt.le _).eq_of_not_lt (fun hl => ?_)
    exact hn ⟨j,⟨_,bot_le.trans_lt hl⟩,hl,le_rfl⟩
  have e := h.mass a.lo
  simp only [he] at e
  rw [h.mass] at e
  exact a.lt.ne' (s.rank_injective (Nat.add_right_cancel e))

lemma carries_inj {a a' c : s.Jump} {j l : Fin (2*b)}
    (ha : Carries a j c) (ha' : Carries a' l c) :
    j = l ∧ a = a' := by
  have e : j = l :=
    le_antisymm
      (not_lt.mp fun lt => ha.1.not_ge (ha'.2.trans (h.block _ _ lt)))
      (not_lt.mp fun lt => ha'.1.not_ge (ha.2.trans (h.block _ _ lt)))
  subst l
  refine ⟨rfl, Jump.ext (le_antisymm (not_lt.mp fun lt => ?_) (not_lt.mp fun lt => ?_))⟩
  · exact ha.1.not_ge (ha'.2.trans (s.go_mono (Jump.le_lo lt) j))
  · exact ha'.1.not_ge (ha.2.trans (s.go_mono (Jump.le_lo lt) j))

def helper (a : s.Jump) := (h.carries_exists a).choose
def target (a : s.Jump) := (h.carries_exists a).choose_spec.choose

lemma target_spec (a : s.Jump) : Carries a (h.helper a) (h.target a) :=
  (h.carries_exists a).choose_spec.choose_spec

def perm : Equiv.Perm s.Jump :=
  Equiv.ofBijective h.target (by
    have hi : Function.Injective h.target := fun a a' e =>
      (h.carries_inj (e ▸ h.target_spec a) (h.target_spec a')).2
    exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩)

lemma carries_perm (a : s.Jump) : Carries a (h.helper a) (h.perm a) :=
  h.target_spec a

lemma carries_unique {a c : s.Jump} {j} (ha : Carries a j c) :
    j = h.helper a ∧ c = h.perm a := by
  obtain ⟨a',rfl⟩ := h.perm.surjective c
  obtain ⟨rfl,rfl⟩ := h.carries_inj ha (h.carries_perm a')
  exact ⟨rfl,rfl⟩

lemma go_eq (a : s.Jump) {j} (hj : j ≠ h.helper a) :
    s.go a.lo j = s.go a.hi j := by
  refine (s.go_mono a.lt.le _).eq_of_not_lt fun lt => ?_
  exact hj (h.carries_unique (show Carries a j ⟨_,bot_le.trans_lt lt⟩ from
    ⟨lt,le_rfl⟩)).1

lemma go_hi (a : s.Jump) : s.go a.hi (h.helper a) = (h.perm a).hi := by
  obtain ⟨l,r⟩ := h.carries_perm a
  exact congrArg Jump.hi (h.carries_unique
    (show Carries a _ ⟨_,bot_le.trans_lt (l.trans_le r)⟩ from ⟨l.trans_le r,le_rfl⟩)).2

lemma go_lo (a : s.Jump) : s.go a.lo (h.helper a) = (h.perm a).lo := by
  obtain ⟨l,r⟩ := h.carries_perm a
  refine (Jump.le_lo l).eq_of_not_lt fun lt => (h.perm a).lt.ne ?_
  exact congrArg Jump.hi (h.carries_unique
    (show Carries a _ ⟨_,bot_le.trans_lt lt⟩ from ⟨lt,(h.perm a).lt.le.trans r⟩)).2

lemma width_perm (a : s.Jump) : (h.perm a).width = a.width := by
  have e := h.mass a.lo
  have f := h.mass a.hi
  let rest := Finset.univ.erase (h.helper a)
  have he : (∑ j ∈ rest, s.rank (s.go a.lo j)) = ∑ j ∈ rest, s.rank (s.go a.hi j) :=
    Finset.sum_congr rfl fun j hj => congrArg s.rank (h.go_eq a (Finset.mem_erase.mp hj).1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (h.helper a)),h.go_lo,he] at e
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (h.helper a)),h.go_hi] at f
  unfold Jump.width
  dsimp only [rest] at e
  omega

end Stable
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig
