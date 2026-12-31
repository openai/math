module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cell
public import OAI.NumberTheory.Langlands.AR.TraceRow
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Limits along traced arithmetic ladders

Uneven witnesses (needed as parameters can vary under a limit):
packaged over an unspecified large set. Construction of ultralimits
of sample transfers through a TraceLadder.

For descent of the operations we need no uniform continuity checks:
using monotonicity and lifts of equal classes through their meet, it
suffices to compute ranks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Filter hiding map_top map_bot
open scoped Ac

/-- A partial family, defined on some large set. -/
structure Uneven {J : Type} (U : UFrame J) (A : J → Type*) where
  ok : J → Prop
  often : ∀ᶠ i in U.f, ok i
  val (i) : ok i → A i

namespace Uneven

variable {J : Type} {U : UFrame J} {A : J → Type*}

def all (x : ∀ i, A i) (U : UFrame J) : Uneven U A :=
  ⟨fun _ => True, .of_forall fun _ => trivial, fun i _ => x i⟩

open Classical in
def act (x : Uneven U A) (i : J) {B : Type*} [Bot B] (f : A i → B) : B :=
  if h : x.ok i then f (x.val i h) else ⊥

theorem act_eq (x : Uneven U A) {i : J} {B : Type*} [Bot B] (h : x.ok i) (f : A i → B) :
    x.act i f = f (x.val i h) :=
  dite_eq_left h

end Uneven

namespace Voyage

open ArithmeticGeometry.Langlands

theorem descend {L M N : Type*}
    [SemilatticeInf L] [SemilatticeInf M] [Lattice N] [Ranked N]
    (lim : L → M) (surj : Function.Surjective lim)
    (meet : ∀ x y, lim (x ⊓ y) = lim x ⊓ lim y)
    (G : L → N) (mono : Monotone G)
    (r : M → ℝ) (h : ∀ x, rk (G x) = r (lim x)) :
    ∃ F : M → N, Monotone F ∧ (∀ y, rk (F y) = r y) ∧ ∀ x, F (lim x) = G x := by
  have hm {x x'} (he : lim x ≤ lim x') : G x ≤ G x' := by
    have : G (x ⊓ x') = G x := by
      refine eq_of_le_of_rk_ge (mono inf_le_left) ?_
      rw [h, h, meet, inf_eq_left.mpr he]
    exact this.ge.trans (mono inf_le_right)
  choose t ht using surj
  exact ⟨fun y => G (t y), fun _ _ he => hm (by rwa [ht, ht]), fun y => by rw [h, ht],
    fun x => le_antisymm (hm (ht _).le) (hm (ht _).ge)⟩

variable {I J Ω Ξ : Type} {n : I → ℝ} {U : UFrame J} {k : J → ℝ}
  {Z : J → AR.Ladder n (Ω × Ξ)}
  {x : ∀ i, ((Z i).R 0).C}
  {W : AR.Ladder n (Ω × Ξ)} {y : (W.R 0).C}
  (t : AR.TraceLadder U k Z x W y)

abbrev left (W : AR.Ladder n (Ω × Ξ)) (v : I) (y : (W.R 0).C) := (W.R 0).win v y

abbrev xp (W : AR.Ladder n (Ω × Ξ)) (v : I) (y : (W.R 0).C) := XP (W.step 0) v y

abbrev dial (W : AR.Ladder n (Ω × Ξ)) (v : I) (y : (W.R 0).C) :=
  (W.clock 1).clock v ((W.step 0).row y)

abbrev plank (v : I) (w : PosReal) :
    RankLimit U (fun i => Win.Raw (xp (Z i) v (x i)) w) k (Win.Raw (xp W v y) w) :=
  t.pass.win v 0 w

variable (v : I)

theorem plank_left {w : PosReal} (u : ∀ i, Win.Raw (left (Z i) v (x i)) w) :
    plank t v w (fun i => leftRaw ((Z i).step 0) v (x i) (u i)) =
      leftRaw (W.step 0) v y (t.base.win v 0 w u) :=
  t.winSub ..

theorem plank_edge {w : PosReal} {a : ℝ} (ha : a ≤ w) :
    plank t v w (fun i => Win.edge (xp (Z i) v (x i)) w a) = Win.edge (xp W v y) w a := by
  simpa only [map_top] using! t.pass.win_push v (a := 0) le_rfl ha ⊤

variable {v} {w h : PosReal} {B : Shares}
  (G : Uneven U (fun i => Win.RawFlow (xp (Z i) v (x i)) w h B))

/-- Limit law on flow. -/
def Joins (F : Win.RawFlow (xp W v y) w h B) : Prop :=
  ∀ (u : ∀ i, B → Win.Raw (xp (Z i) v (x i)) w) z, (∀ᶠ i in U.f, ∀ hi, (G.val i hi).map (u i) = z i) →
    F.map (fun b => plank t v w (fun i => u i b)) = plank t v h z

private abbrev inputs (Z : J → AR.Ladder n (Ω × Ξ)) (v : I)
    (x : ∀ i, ((Z i).R 0).C) (B : Shares) (w : PosReal) :=
  ∀ i, B → Win.Raw (xp (Z i) v (x i)) w

private def outputs (u : inputs Z v x B w) (i : J) :
    Win.Raw (xp (Z i) v (x i)) h :=
  G.act i (fun g => g.map (u i))

private theorem rank_outputs (u : inputs Z v x B w) :
    rk (plank t v h (outputs G u)) =
      h.val / w.val * B.avg (fun b => rk (plank t v w (fun i => u i b))) := by
  have hl (b : B) := ((plank t v w).tendsto_rk (fun i => u i b)).const_mul (B.wt b).val
  refine tendsto_nhds_unique ((plank t v h).tendsto_rk _) ?_
  refine ((tendsto_finsetSum Finset.univ (fun b _ => hl b)).const_mul (h.val / w.val)).congr' ?_
  filter_upwards [G.often] with i hi
  rw [outputs, G.act_eq hi, Win.RawFlow.length, mul_left_comm (k i), Shares.avg, Finset.mul_sum (a := k i)]
  simp only [mul_left_comm (k i)]

theorem join : ∃ F, Joins t G F := by
  let p (u : inputs Z v x B w) b := plank t v w (fun i => u i b)
  have surj : Function.Surjective p := by
    intro y'
    choose u hu using fun b => t.pass.surj_win v 0 w (y' b)
    exact ⟨fun i b => u b i, funext hu⟩
  have pm u u' : p (u ⊓ u') = p u ⊓ p u' :=
    funext fun b => map_inf (plank t v w) (fun i => u i b) (fun i => u' i b)
  have gm : Monotone (fun u => plank t v h (outputs G u)) := by
    intro u u' hu
    refine (plank t v h).mono ?_
    filter_upwards [G.often] with i hi
    rw [outputs, outputs, G.act_eq hi, G.act_eq hi]
    exact (G.val i hi).mono (hu i)
  obtain ⟨f, hmono, hrank, hf⟩ := descend p surj pm _ gm
    (fun z => h.val / w.val * B.avg (fun b => rk (z b))) (rank_outputs t G)
  obtain ⟨i₀, hi₀⟩ := G.often.exists
  have hle := (G.val i₀ hi₀).le
  refine ⟨⟨f, hmono, hrank, (G.val i₀ hi₀).total, hle, ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨u, rfl⟩ := t.pass.surj_win v 0 w z
    rw [← t.pass.win_pull v le_rfl hle u]
    refine (hf (fun i _ => u i)).trans_le ((plank t v h).mono ?_)
    filter_upwards [G.often] with i hi
    rw [outputs, G.act_eq hi]
    exact (G.val i hi).const_le _
  · intro a ha ha'
    rw [← plank_edge t v (mul_le_of_le_one_right w.property.le ha'),
      ← plank_edge t v (mul_le_of_le_one_right h.property.le ha')]
    refine (hf (fun _ _ => Win.edge _ _ _)).trans ((plank t v h).congr ?_)
    filter_upwards [G.often] with i hi
    rw [outputs, G.act_eq hi, (G.val i hi).map_edge ha ha']
  · intro u z hz
    refine (hf u).trans ((plank t v h).congr ?_)
    filter_upwards [hz, G.often] with i hi ho
    rw [outputs, G.act_eq ho, hi ho]

variable {t G} {F : Win.RawFlow (xp W v y) w h B}

abbrev deck (t : AR.TraceLadder U k Z x W y) (v : I) (w : PosReal) :=
  t.base.win v 0 w

theorem packDeck (t : AR.TraceLadder U k Z x W y) (v : I)
    (u : ∀ i, Win.Raw (left (Z i) v (x i)) w) :
    leftRaw (W.step 0) v y (deck t v w u) = plank t v w (fun i => leftRaw ((Z i).step 0) v (x i) (u i)) :=
  (plank_left t v u).symm

theorem Joins.deckMove (hf : Joins t G F)
    (u : ∀ i, B → Win.Raw (left (Z i) v (x i)) w) :
    ∃ z, (∀ i hi, (G.val i hi).map (fun b => leftRaw ((Z i).step 0) v (x i) (u i b)) = z i) ∧
      F.map (fun b => leftRaw (W.step 0) v y (deck t v w (fun i => u i b))) = plank t v h z := by
  let u' i b := leftRaw ((Z i).step 0) v (x i) (u i b)
  have hz i hi : (G.val i hi).map (u' i) = outputs G u' i := by
    rw [outputs, G.act_eq hi]
  refine ⟨_, hz, ?_⟩
  simp only [packDeck]
  exact hf u' _ (.of_forall hz)

/-- Vanishing rescaled gap, source-to-target direction. -/
theorem Joins.le_deck (hf : Joins t G F)
    (u : ∀ i, B → Win.Raw (left (Z i) v (x i)) w)
    (z : ∀ i, Win.Raw (left (Z i) v (x i)) h)
    {ε : J → ℝ} (he : Tendsto ε U.f (nhds 0))
    (hle : ∀ᶠ i in U.f, ∀ hi, k i *
      gap ((G.val i hi).map (fun b => leftRaw ((Z i).step 0) v (x i) (u i b)))
        (leftRaw ((Z i).step 0) v (x i) (z i)) ≤ ε i) :
    F.map (fun b => leftRaw (W.step 0) v y (deck t v w (fun i => u i b))) ≤
      leftRaw (W.step 0) v y (deck t v h z) := by
  obtain ⟨z', hz', hm⟩ := hf.deckMove u
  rw [hm, packDeck]
  apply gap_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto ((plank t v h).tendsto_gap ..) he ?_)
    (gap_nonneg ..)
  filter_upwards [hle, G.often] with i hi ho
  rw [← hz' i ho]
  exact hi ho

theorem Joins.toll_le
    {p : ℕ} [Fact p.Prime] {D : Type} {Key : Adic.Drift p → Type*}
    {r : Slate D Key} {s : Shot r.q}
    {G : Uneven U (fun i => CellFlow ((Z i).step 0) v (x i) r s)}
    {F : CellFlow (W.step 0) v y r s} (hf : Joins t G F)
    (u : ∀ i, s.B → Win.Raw (left (Z i) v (x i)) r.w)
    (z : ∀ i, Win.Raw (left (Z i) v (x i)) r.v)
    {c : ℝ} (hc : ∀ᶠ i in U.f, ∀ hi, k i * toll (G.val i hi) (u i) (z i) ≤ c) :
    toll F (fun b => deck t v r.w (fun i => u i b)) (deck t v r.v z) ≤ c := by
  obtain ⟨z', hz', hm⟩ := hf.deckMove u
  rw [toll, hm, packDeck]
  apply le_of_tendsto ((plank t v r.v).tendsto_gap ..)
  filter_upwards [hc, G.often] with i hi ho
  rw [← hz' i ho]
  exact hi ho

end Voyage
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
