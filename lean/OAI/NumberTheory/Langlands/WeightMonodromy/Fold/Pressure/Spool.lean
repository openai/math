module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom
public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.Ticket
import OAI.NumberTheory.Langlands.EN.RefSpec
import OAI.NumberTheory.Langlands.RootDiscrMono

/-!
# Spool of zoom tickets

A ticket criterion for pumping pressure at the chosen anchor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open EN Thick Arrows

variable {K : GField} {p : Nat.Primes} {V : Type} {n : V → ℝ}

abbrev targets (v : Bool → V) (c : ℝ) : RefSpec V where
  ι := Bool
  site i := .loc (v i)
  w _ := c / 2

/-- The thick transfer. -/
def pullback (L : Loom n) (a : V) {G' : Geo kit} (r : Solar (L.world.loc a) G')
    (v : Bool → V) (c : ℝ) {A} (y : L.world.Refs (targets v c) A) : State G' A :=
  r (L.world.sun a (dilate c⁻¹ (L.world.minimizer (targets v c) y)))

section
variable [EmAtlasTheorem] [AtlasTheorem]

/-- Reference ramps earning all prefix tickets at a single query. -/
def Thread (L : Loom n) (Cs : (u : V) → Canvas L.desk K p u) (a : V) (C : ℝ)
    (q : Query K) (v : Bool → V) (c : ℝ)
    (y : (i : Bool) → Em (L.world.loc (v i)) (tile K p q.D).label) : Prop :=
    let X := tile K p q.D
    let H := q.T / c
    let m := q.x.mass
    ∃ (G' : Geo kit) (r : Solar (L.world.loc a) G'),
      (∀ i, 0 ≤ y i ∧ y i ≤ .c _ _ H ∧
        y i ≤ L.read (v i) X.row 0 H (q.rect Cs v i 0 H) ∧
        ∀ t, 0 ≤ t → t ≤ H → rk (y i ⊓ .c _ _ t) = area m H t) ∧
      Control G' ∧ Split G' ∧ r.Frost ∧
      let x := pullback L a r v c (A := X.label.lab) (fun i => (y i).state)
      Ticket _ (prefixRead K p q.D q.D).toMap x m H (q.full C / c) ∧
      ∀ W, q.Margin C (Cs a).phase.L W →
        Ticket _ (prefixRead K p q.D W).toMap x m H (q.fine / c)

/-- Supply these references along a geometric progression,
on rays in the local geometries. -/
def Spool (L : Loom n) (Cs : (u : V) → Canvas L.desk K p u) (a : V) (C B : ℝ) : Prop :=
  ∀ (q : Query K) (v : Bool → V), v false = a → ∀ X : ℕ → ℝ,
    (∀ j, (q.tune (X j)).Ready Cs v B) →
    (∀ j, (q.tune (X (j+1))).T = 512 * (q.tune (X j)).T) →
    ∀ {c : ℝ}, 0 < c → (targets v c).Valid n →
    ∃ y : ℕ → (i : Bool) → Em (L.world.loc (v i)) (tile K p q.D).label,
      (∀ j, Thread L Cs a C (q.tune (X j)) v c (y j)) ∧
      ∀ j i, interp 0 (y (j+1) i).state (1/512) = (y j i).state
end

/-- A spool with the desk law gives the pressure hypothesis. -/
class SpoolAPI : Prop where
  pumps [EmAtlasTheorem] [AtlasTheorem]
    {K : GField} {p : Nat.Primes} {V : Type} {n : V → ℝ} {L : Loom n}
    {Cs : (u : V) → Canvas L.desk K p u} {a : V} {C B : ℝ} :
    0 ≤ C → L.desk.Law → Spool L Cs a C B → Pumps Cs a C B


lemma valid_small (hn : ∀ a, 0 < n a) (v : Bool → V) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ ε ∧ (targets v c).Valid n := by
  let c := min ε (min (n (v false)) (n (v true)))
  have hc : 0 < c := lt_min hε (lt_min (hn _) (hn _))
  have hc' : 0 ≤ c / 2 := by positivity
  refine ⟨c, hc, min_le_left .., fun _ => hc', fun a => ?_⟩
  by_cases hb : ((targets v c).fiber (.loc a)).Nonempty
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => hc')).trans ?_
    change (∑ _ : Bool, c / 2) ≤ _
    rw [Fintype.sum_bool, add_halves]
    obtain ⟨i, hi⟩ := hb
    rw [← RefSite.loc.inj (RefSpec.mem_fiber.mp hi)]
    refine (min_le_right ε _).trans ?_
    cases i
    · exact min_le_left ..
    · exact min_le_right ..
  rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.sum_empty]
  exact (hn _).le

namespace Query.Ready

variable {R : AR n} {d : Desk R} {Cs : (u : V) → Canvas d K p u} {q : Query K}
  {v : Bool → V} {B : ℝ} (h : q.Ready Cs v B)
include h

lemma one_le_X : 1 ≤ q.X := (by norm_num : (1:ℝ) ≤ 2).trans h.large

lemma X_pos : 0 < q.X := lt_of_lt_of_le zero_lt_one h.one_le_X

lemma T_pos : 0 < q.T := mul_pos (mul_pos h.X_pos h.pos) (Real.exp_pos _)


lemma v_nonneg : 0 ≤ q.v :=
  add_nonneg (add_nonneg (Real.log_nonneg h.one_le_X)
    (Real.log_nonneg (one_le_rootDiscr K))) (Real.log_nonneg h.count)

lemma lt_of_margin {C L W} (hc : 0 ≤ C) (hm : q.Margin C L W) : W < q.D :=
  lt_of_le_of_lt
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc h.pos.le) h.v_nonneg)) hm.space

end Query.Ready
end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
