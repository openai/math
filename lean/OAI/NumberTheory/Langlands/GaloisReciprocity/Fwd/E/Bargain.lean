module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.PriceAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.GasJoin
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Ask
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.AdjoinPair
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

/-!
# Bargains

A low price is the pair-price of a hot pivot and a cold tag. Even if we embed
into bigger auxiliary registers and change their law, the cost of the cold
tag is independent of the stage. Thus plateau for the pair-price also controls
differences of prices of hot directions alone.

Estimate stack prices under passive splitting; for use on weather requests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

namespace Bargain

variable {S : Static} {κ : Type} [Fintype κ] {A B D : Alphabet}
variable (W : Type) {C : Climate S} (h : C.Valid)
variable (T : Stage S κ A) (s : T.Sound)
include h s

lemma lift_cost {p : Port B D} {x : EN.State C.G B} {z : EN.State C.G D}
    (g : SplitOff p x z) (F : κ → S.Flag (A.prod B)) :
    T.cost (gas W C z) (fun i => S.run (plug A p) (F i)) = T.cost (gas W C x) F := by
  rw [Stage.cost, ← s.route_draw, s.route_const, Stage.base, h.pair_adjoin_gas_split W _ _ g]
  rfl

lemma cold_cost (p : Port B D) (t : ℝ) (Z : S.Flag D) :
    T.cost Z (fun _ => C.tag (p.trans (.right A D)) t) =
      -(T.rank * Z.pair (C.tag p t)) := by
  rw [Climate.tag_trans, Stage.cost, s.draw_const, Stage.base,
    Screen.play_run, ← Screen.zero_adjoin, Screen.pair_adjoin, h.mean_tag]
  simp

lemma plain_cost (x : EN.State C.G B) :
    T.cost (gas W C x) (fun _ => C.tag (.right A B) (-temp W)) =
      T.rank * plain W C .low x := by
  have e := cold_cost h T s (.refl B) (-temp W) (gas W C x)
  rw [Climate.tag_refl, ← Score2.pairing_eq, h.pairing_gas_thermal] at e
  apply e.trans
  rw [h.plain_eq, pole]
  ring

variable {W} [Finite W] [CommRing W] {υ ι : Type} [Fintype υ] [Fintype ι]
variable (p : Port (GroupLab W υ) A)

lemma pivot_cost (x : EN.State C.G (WordLab W)) (r) :
    T.cost (gas W C x) (fun i => pivot C p .low (r i)) +
    T.cost (gas W C x) (fun _ => C.tag (.right A _) (-temp W)) =
      ask C p .low T x r := by
  rw [plain_cost _ h T s]
  rfl

lemma stack_cost {q : Port (GroupLab W ι) D} {x : EN.State C.G (GroupLab W ι)}
    {z : EN.State C.G D} (g : SplitOff q x z) (r : κ → ι → υ → W) :
    T.cost (gas W C z) (fun i => S.run (plug A q) (stack C p .low (r i))) +
    T.cost (gas W C z) (fun _ => S.run (plug A q) (C.tag (.right A _) (-temp W))) =
      stackAsk C p .low T x r := by
  rw [lift_cost W h T s g, lift_cost W h T s g, plain_cost W h T s]
  rfl

lemma stack_le [PriceAPI] [Nontrivial W]
    {x : EN.State C.G (GroupLab W ι)} {z : ι → EN.State C.G (WordLab W)}
    (g : ∀ i, SplitOff (wireCoord W i) (z i) x) (r : κ → ι → υ → W) :
    stackAsk C p .low T x r ≤ ∑ i, ask C p .low T (z i) (fun j => r j i) := by
  simp only [stackAsk_eq _ _ _ T s, ask_eq _ _ _ T s]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((PriceAPI.get h p _).stack_le _ g _) (s.nonneg j)

omit h in
lemma continuity (Z Z' : S.Flag D) {F : κ → S.Flag (A.prod D)} {c : ℝ} (hc : 0 ≤ c)
    (g : ∀ i, dist (F i) 0 ≤ c) :
    T.cost Z' F ≤ T.cost Z F + dist Z' Z * c := by
  have l : dist (T.draw F) 0 ≤ c := by
    rw [← s.draw_zero]
    exact s.dist_draw_le _ _ hc (fun i _ => g i)
  rw [← sub_le_iff_le_add', Stage.cost, Stage.cost, neg_sub_neg,
    ← Score2.pairing_eq, ← Score2.pairing_eq]
  refine (le_abs_self _).trans ((abs_pairing_sub_le ..).trans ?_)
  rw [Stage.base, Stage.base, Screen.dist_adjoin_right, dist_comm Z]
  exact mul_le_mul (mul_le_of_le_one_left dist_nonneg T.rank_le_one)
    l dist_nonneg dist_nonneg

end Bargain

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
