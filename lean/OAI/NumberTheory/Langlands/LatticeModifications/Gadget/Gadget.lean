module

public import OAI.CategoryTheory.Langlands.ProfileTensor.ProfileTensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet

import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# The algebraic gadget for integral-section tests

Paper 4 §44. One raw window, before asymptotic comparisons. All arrows passive;
batteries (= spectators) explicit.

* `Gadget N C`: evaluate wires of `N` in a window category `C`.
* `Ready`: hypotheses for producing winning multipliers.
* `Star F S v`: multiplier `v` swims through parameter cut `S` (after
  exposing a factor `F` in its output battery), with the Hall witness
  and dominance properties. These are properties in a *single*
  evaluation; in use we may have to arrange them simultaneously.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac
open Depths

structure Gadget (N C : Ac) [Tensor N] [Abel C] [Measured C]
    [TauDepth C] [SemTensor C] [ProfileTensor C] where
  rank : N → ℝ
  isRank : Spigot.IsRank rank
  unit_rank : rank (tUnit N) = 1
  W : ℝ
  pos : 0 < W
  ev : STFun N C
  killed (X : N) : Killed W (ev X)
  h (X : N) (t : ℝ) : (len C).h (ev X) t = max (min t W) 0 * rank X

namespace Gadget

variable {N : Ac} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)


theorem flat (X : N) : (len C).Flat G.W (G.ev X) :=
  ⟨G.killed X, _, G.h X⟩

theorem len_ev (X : N) : len C (G.ev X) = G.W * G.rank X := by
  rw [← (len C).h_killed (G.killed X), G.h, min_self, max_eq_left G.pos.le]

theorem killed_tensor (X : C) (E : N) : Killed G.W (X ⊗ₒ G.ev E) := by
  rw [killed_iff_tau, ProfileTensor.tau_tensor, killed_iff_tau.mp (G.killed E)]
  exact (tLeft X).map_zero ..

theorem len_tensor {X : C} (h : Killed G.W X) (E : N) :
    len C (X ⊗ₒ G.ev E) = len C X * G.rank E := by
  have p (t : ℝ) : (len C).profile (X ⊗ₒ G.ev E) t = (len C).profile X t * G.rank E := by
    rw [ProfileTensor.profile_tensor, (len C).profile_of_linear (G.h E)]
    split
    · rfl
    · rename_i ht
      have le : G.W ≤ t := le_of_not_gt (fun ht' => ht (max_lt ht' G.pos))
      rw [(len C).profile_killed (h.mono le), zero_mul, zero_mul]
  rw [← (len C).integral_profile_total (G.killed_tensor X E),
    ← (len C).integral_profile_total h, show (len C).profile (X ⊗ₒ G.ev E) =
      _ from funext p, MeasureTheory.integral_mul_const]

/-- Whisker an exact sequence within the width. -/
theorem whisker_short {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g)
    (hy : Killed G.W Y) (E : N) :
    ShortExactA (f ▷ₐ G.ev E) (g ▷ₐ G.ev E) := by
  obtain ⟨hex, he⟩ := tRight_rightExact (G.ev E) h.exact h.epic
  refine ⟨(len_faithful C).monic_of_rk ?_, hex, he⟩
  change ExactA (f ▷ₐ G.ev E) (g ▷ₐ G.ev E) at hex
  change (g ▷ₐ G.ev E).Epic at he
  apply add_right_cancel (b := (len C).rk (g ▷ₐ G.ev E))
  rw [(len C).rk_add hex, (len C).rk_epic he, G.len_tensor hy, G.len_tensor (hy.monic h.monic),
    G.len_tensor (hy.epic h.epic), ← add_mul]
  rw [(len C).add h]

section

def rectangle (A : Sb (G.ev X)) (B : Sb (G.ev Y)) : Sb (G.ev (X ⊗ₒ Y)) :=
  (G.ev.mul X Y).hom.push (A.tensor B)

variable (A : Sb (G.ev X)) (B : Sb (G.ev Y))

theorem map_rectangle {X' Y' : N} (f : Mor X X') (g : Mor Y Y') :
    (G.ev.map (f ⊗ₐ g)).push (G.rectangle A B) =
      G.rectangle ((G.ev.map f).push A) ((G.ev.map g).push B) := by
  unfold rectangle
  rw [← Mor.seq_push, ← G.ev.mul_nat, Mor.seq_push, Sb.push_tensor]

theorem assoc_rectangle (D : Sb (G.ev Z)) :
    (G.ev.map (tAssoc X Y Z).hom).push (G.rectangle (G.rectangle A B) D) =
      G.rectangle A (G.rectangle B D) := by
  have ne {X Y Z : C} (f : Mor X Y) (A : Sb X) (D : Sb Z) :
      (f.push A).tensor D = (f ▷ₐ Z).push (A.tensor D) := by rw [Sb.push_tensor, Mor.aid_push]
  unfold rectangle
  rw [ne, ← Mor.seq_push, ← Mor.seq_push, G.ev.assoc]
  simp only [Mor.seq_push, Sb.assoc_push_tensor, Sb.push_tensor, Mor.aid_push]

theorem rectangle_top_top : G.rectangle (⊤ : Sb (G.ev X)) (⊤ : Sb (G.ev Y)) = ⊤ := by
  rw [rectangle, Sb.top_tensor_top, Mor.push_top, (G.ev.mul ..).hom_epic.range]

end

/-- Battery calculus by flatness. -/
abbrev c : Palet N C where
  rank := G.rank
  isRank := G.isRank
  unit_rank := G.unit_rank
  W := G.W
  pos := G.pos
  ev := G.ev.toAF
  len_ev := G.len_ev
  wr A _ := G.rectangle A ⊤
  sz {X} A E := by
    rw [rectangle, (len C).sb_push_monic (G.ev.mul ..).hom_monic, Sb.tensor_top]
    change (len C).rk (A.incl ▷ₐ G.ev E) = _
    rw [(len C).rk_monic (G.whisker_short A.short (G.killed X) E).monic]
    exact G.len_tensor ((G.killed X).sub A) E
  sup _ _ _ := by simp only [rectangle, Sb.sup_tensor, Mor.push_sup]
  push _ _ _ := by rw [map_rectangle, G.ev.map_aid, Mor.aid_push]
  post _ _ := by
    rw [map_rectangle, G.ev.map_aid, Mor.aid_push]
    exact Mor.push_mono _ (Sb.tensor_mono le_rfl le_top)
  assoc _ _ _ := by rw [assoc_rectangle, rectangle_top_top]

open Palet

def rect (A : G.c.Cut X) (B : G.c.Cut Y) : G.c.Cut (X ⊗ₒ Y) :=
  G.rectangle A B

theorem wr_eq (A : G.c.Cut X) (Y : N) : G.c.wr A Y = G.rect A ⊤ := rfl

/-- Availability hypotheses. -/
structure Ready : Prop where
  ranks (r : ℝ) (hr : 0 < r) : ∃ X, G.c.rank X = r
  rotors : Spigot.Supply G.c.rank
  covers {X : N} (A : G.c.Cut X) : ∃ F P, G.c.Floats F ∧
    ∃ p : Mor P (X ⊗ₒ F), G.c.map p ⊤ = G.c.wr A F

/-- Winning multiplier through the cut. -/
structure Star (F : N) (S : G.c.Cut (Y ⊗ₒ F)) (x : Spigot Y) : Prop
    extends G.c.Dives F S x where
  floats : G.c.Floats F
  beats (x' : Spigot Y) (hx' : G.c.Dives F S x') : G.c.Beats x x'
  hall {X Z : N} (A : G.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : N) (U : G.c.Cut (X ⊗ₒ E)) (V : G.c.Cut (Z ⊗ₒ (E ⊗ₒ F))),
      G.c.rank E = 1 ∧ U ≤ G.c.wr A E ∧ G.c.wr B (E ⊗ₒ F) ≤ V ∧
      G.c.map (swim f E F) (G.rect U S) ≤ V ∧
      G.c.size A - G.c.size U + (G.c.size V - G.c.size B) ≤ G.c.fee x A f B + ε

variable (A : G.c.Cut X) (B : G.c.Cut Y)

@[simp] theorem rect_top_top :
    G.rect (⊤ : G.c.Cut X) (⊤ : G.c.Cut Y) = ⊤ := G.rectangle_top_top

@[simp] theorem rect_bot : G.rect A (⊥ : G.c.Cut Y) = ⊥ := by simp [rect, rectangle]

@[simp] theorem bot_rect : G.rect (⊥ : G.c.Cut X) B = ⊥ := by simp [rect, rectangle]

theorem rect_sup (B' : G.c.Cut Y) :
    G.rect A (B ⊔ B') = G.rect A B ⊔ G.rect A B' := by
  simp only [rect, rectangle, Sb.tensor_sup, Mor.push_sup]

theorem sup_rect (A' : G.c.Cut X) :
    G.rect (A ⊔ A') B = G.rect A B ⊔ G.rect A' B := by
  simp only [rect, rectangle, Sb.sup_tensor, Mor.push_sup]

theorem rect_mono {A A' : G.c.Cut X} {B B' : G.c.Cut Y} (ha : A ≤ A') (hb : B ≤ B') :
    G.rect A B ≤ G.rect A' B' :=
  Mor.push_mono _ (Sb.tensor_mono ha hb)

variable {X' Y' : N}

theorem map_rect (f : Mor X X') (g : Mor Y Y') :
    G.c.map (f ⊗ₐ g) (G.rect A B) = G.rect (G.c.map f A) (G.c.map g B) := G.map_rectangle ..

theorem braid : G.c.Moves (G.rect A B) (tBraid X Y).hom (G.rect B A) := by
  refine ⟨(tBraid ..).hom_isIso, ?_⟩
  rw [map, rect, rect, rectangle, rectangle, ← Mor.seq_push, G.ev.braid, Mor.seq_push, Sb.braid_push_tensor]

theorem assoc (D : G.c.Cut Z) :
    G.c.Moves (G.rect (G.rect A B) D) (tAssoc X Y Z).hom (G.rect A (G.rect B D)) := by
  refine ⟨(tAssoc ..).hom_isIso, ?_⟩
  exact G.assoc_rectangle ..

theorem assoc_wr (Z : N) :
    G.c.Moves (G.c.wr (G.rect A B) Z) (tAssoc X Y Z).hom (G.rect A (G.c.wr B Z)) :=
  G.assoc ..

section
variable {G A B} {A' : G.c.Cut X'} {B' : G.c.Cut Y'} {f : Mor X X'} {g : Mor Y Y'}

theorem leads_rect (hf : G.c.Leads A f A') (hg : G.c.Leads B g B') :
    G.c.Leads (G.rect A B) (f ⊗ₐ g) (G.rect A' B') := by
  rw [Leads, map_rect]; exact G.rect_mono hf hg

theorem moves_rect (hf : G.c.Moves A f A') (hg : G.c.Moves B g B') :
    G.c.Moves (G.rect A B) (f ⊗ₐ g) (G.rect A' B') := by
  refine ⟨?_, by rw [map_rect, hf.eq, hg.eq]⟩
  rw [← wr_seq_wl]
  exact ((tRight Y).map_isIso hf.iso).seq ((tLeft X').map_isIso hg.iso)

end

end Gadget
end OAI.NumberTheory.Langlands.LatticeModifications
