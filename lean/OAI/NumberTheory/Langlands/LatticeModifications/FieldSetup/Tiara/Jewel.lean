module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Air

/-!
# The paired socket

Pricing identity and feasibility lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara

open Pie Marks

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ι : Type} (T : Tiara a ι) (p : Nat.Primes)

lemma spent_free (g) (k) (h : ∀ b lane, T.socket b lane ≠ k) :
    T.spent g k = 0 := by
  classical
  simp [spent, Finset.sum_apply, point_eq, (h _ _).symm]

lemma spent_socket (g b lane) : T.spent g (T.socket b lane) = T.pair g b := by
  classical
  have eq c l : T.socket b lane = T.socket c l ↔ c = b ∧ l = lane :=
    ⟨fun h => T.socket_inj h.symm, by rintro ⟨rfl,rfl⟩; rfl⟩
  simp only [spent, Finset.sum_apply, Pi.smul_apply, point_eq, Pi.single_apply, eq,
    smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · simp

/-- Paired socket mark for cut cookie `j`. -/
abbrev stamp (b : a.Buckle) (lane : Bool) :
    Triptych.Ix (a.Horizon false b.1) → T.marks.Stamp b.1 :=
  (T.split b).lift (fun w => .inl ⟨first a,w⟩) (away b lane).2

abbrev atom (b : a.Buckle) (lane : Bool) (j : Triptych.Ix (a.Horizon false b.1)) : T.marks.Atom :=
  ⟨b.1, T.stamp b lane j⟩

abbrev slab (b : a.Buckle) : Triptych.Ix (a.Horizon false b.1) → Slab :=
  (T.split b).split (a.slab p _ T.hub)

def drift (k : T.Socket) : T.marks.Atom → ℝ :=
  ∑ w, (T.base.slab p k w).mass • point (embed a (T.base.atom k w))

def spurt (b : a.Buckle) (lane : Bool) : T.marks.Atom → ℝ :=
  ∑ j, (T.slab p b j).mass • point (T.atom b lane j)

namespace Good

variable {T p} (h : T.Good p)
include h

lemma basic : S.clock.Basic T.hub := (h.ordered (T.dock false)).1.basic

lemma hub_slab (b : a.Buckle) (lane) :
    a.slab p false T.hub (b := b.1) = T.base.slab p (T.socket b lane) :=
  Eq.symm <| congrArg (fun t => a.slab p false t (b := b.1)) (h.same lane)

lemma cover (b) : Slab.Cover p (T.slab p b) := by
  refine (a.good_bandSplit p _ _ _ h.basic).cover ?_
  rw [h.hub_slab b false]
  exact h.toGood.cover _

lemma band_pos (b) : 0 < (T.split b).band.length :=
  sub_pos.mpr (ClockData.extraTime_chain (a.lo_pos _ _ h.basic b.2)).2.1

lemma mass_pos (b) : 0 < T.mass b :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (sub_pos.mp (h.band_pos b)))

lemma pair_mass (g b) : T.pair g b * T.mass b = g b :=
  div_mul_cancel₀ _ (h.mass_pos b).ne'

lemma pair_pos {y g} (e : T.Possible y g) (b) : 0 < T.pair g b :=
  div_pos (e.g_pos _) (h.mass_pos _)


lemma plain_pos {y g} (e : T.Possible y g) (k) : 0 < T.plain y g k := by
  apply sub_pos.mpr
  by_cases free : ∀ b lane, T.socket b lane ≠ k
  · rw [T.spent_free g k free]; exact e.wage_pos k
  push Not at free
  obtain ⟨b,l,rfl⟩ := free
  rw [spent_socket]
  exact (div_lt_iff₀ (h.mass_pos b)).mpr (e.room b l)

lemma spurt_eq (b lane) : T.spurt p b lane = T.drift p (T.socket b lane) +
    T.mass b • (point (away b lane) - point (home b)) := by
  let f (w) := point (T.marks.usual (first a) b.1 w)
  let z := point (away b lane)
  have e j : point (T.atom b lane j) = (T.split b).lift f z j := by
    rcases j with _|(_|_) <;> rfl
  unfold spurt
  simp_rw [e]
  unfold slab
  rw [Triptych.sum_mass, h.hub_slab b lane]
  rfl

variable [Fintype ι]

set_option backward.isDefEq.respectTransparency.types false in
lemma hope_eq (y g) :
    T.hope p y g =
      (∑ k, T.plain y g k • T.drift p k) + ∑ b, T.pair g b • ∑ lane, T.spurt p b lane := by
  let x (b : a.Buckle) := ∑ l, (point (away b l) - point (home b))
  let A := tally (T.drift p)
  have e : T.hope p y g = A y + ∑ b, g b • x b := by
    rw [hope, transfer, Garland.tally_hope]
    rfl
  have sp b : T.pair g b • (∑ lane, T.spurt p b lane) =
      T.pair g b • (∑ lane, T.drift p (T.socket b lane)) + g b • x b := by
    simp_rw [h.spurt_eq]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul, h.pair_mass]
  simp_rw [sp]
  rw [e, Finset.sum_add_distrib, ← add_assoc]
  change _ = (A (y - T.spent g) + _) + _
  rw [map_sub, spent]
  simp only [A, map_sum, map_smul, tally_point, sub_add_cancel]

omit h [Fintype ι] in
private lemma pnn (x y : T.marks.Atom) : 0 ≤ point x y := by
  classical
  by_cases e : y = x <;> simp [point_eq, e]

lemma hope_pos {y g} (e : T.Possible y g) (x) : 0 < T.hope p y g x := by
  classical
  rw [h.hope_eq, Pi.add_apply]
  simp only [drift, spurt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have dw k w : 0 ≤ (T.base.slab p k w).mass * point (embed a (T.base.atom k w)) x :=
    mul_nonneg (h.toGood.mass_pos k w).le (pnn (T := T) ..)
  have sw b lane j : 0 ≤ (T.slab p b j).mass * point (T.atom b lane j) x :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (sub_nonneg.mp ((h.cover b).nonneg j)))) (pnn (T := T) ..)
  have d k := mul_nonneg (h.plain_pos e k).le
    (Finset.sum_nonneg (s := Finset.univ) (fun w _ => dw k w))
  have sl b l := Finset.sum_nonneg (s := Finset.univ) (fun j _ => sw b l j)
  have s b := mul_nonneg (h.pair_pos e b).le
    (Finset.sum_nonneg (s := Finset.univ) (fun l _ => sl b l))
  have surj : (∃ k w, embed a (T.base.atom k w) = x) ∨ ∃ b l, away b l = x := by
    refine T.marks.casesAtom x ?_ ?_
    · intro i k w
      obtain ⟨v, u, ve⟩ := h.toGood.atom_onto ((left a).usual i k w)
      exact Or.inl ⟨v,u,congrArg (embed a) ve⟩
    · exact fun _ k i l => Or.inr ⟨⟨k,i⟩,l,rfl⟩

  have diagonal : point x x = 1 := by simp [point_eq]
  rcases surj with ⟨k,w,we⟩ | ⟨b,l,be⟩
  · refine add_pos_of_pos_of_nonneg
      (Finset.sum_pos' (fun _ _ => d _) ⟨k, Finset.mem_univ _, mul_pos (h.plain_pos e k)
        (Finset.sum_pos' (fun _ _ => dw ..) ⟨w, Finset.mem_univ _, ?_⟩)⟩)
      (Finset.sum_nonneg fun _ _ => s _)
    rw [we, diagonal, mul_one]
    exact h.toGood.mass_pos ..
  · refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => d _)
      (Finset.sum_pos' (fun _ _ => s _) ⟨b, Finset.mem_univ _, mul_pos (h.pair_pos e b)
        (Finset.sum_pos' (fun _ _ => sl ..) ⟨l, Finset.mem_univ _,
          Finset.sum_pos' (fun _ _ => sw ..) ⟨.inr true, Finset.mem_univ _, ?_⟩⟩)⟩)
    change 0 < T.mass b * point (away b l) x
    rw [be, diagonal, mul_one]
    exact h.mass_pos _

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara
