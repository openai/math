module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Gadget
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Rectangles
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.Profile

/-!
# Rectangle law on thick cuts

Rectangles are Lipschitz in directed gap. On thickness slices whose depths sum
to at most the window, their colength inequality saturates, by comparing to
the rectangle of the two slices themselves. This gives exactness on intersections
and inverse images (within a fixed spectator). A shift within the window then
allows testing pullbacks from outside the spectator as well.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {N : Ac} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

/-- Depth slice. -/
def slice (a : ℝ) (X : N) : G.c.Cut X := D a _

/-- Shift cut by depth scalar. -/
def postpone (a : ℝ) (A : G.c.Cut X) : G.c.Cut X := (tau a _).push A

theorem postpone_top (a : ℝ) (X : N) : G.postpone a ⊤ = G.slice a X := by
  rw [postpone, Mor.push_top, tau_range]
  rfl

theorem postpone_mono (a : ℝ) : Monotone (G.postpone (X := X) a) :=
  (tau a _).push_mono

theorem postpone_map (a : ℝ) (A : G.c.Cut X) (f : Mor X Y) :
    G.postpone a (G.c.map f A) = G.c.map f (G.postpone a A) := by
  unfold postpone Palet.map
  rw [← Mor.seq_push, ← tau_nat, Mor.seq_push]

theorem rect_shift (a : ℝ) (A : G.c.Cut X) (B : G.c.Cut Y) :
    G.rect A (G.postpone a B) = G.postpone a (G.rect A B) := by
  unfold rect rectangle postpone
  rw [← Mor.seq_push, ← tau_nat, Mor.seq_push, ProfileTensor.tau_tensor, Sb.push_tensor,
    Mor.aid_push]

theorem shift_rect (a : ℝ) (A : G.c.Cut X) (B : G.c.Cut Y) :
    G.rect (G.postpone a A) B = G.postpone a (G.rect A B) := by
  rw [← (G.braid B _).eq, rect_shift, ← postpone_map, (G.braid ..).eq]

variable {a b : ℝ}

theorem postpone_add (ha : 0 ≤ a) (hb : 0 ≤ b) (A : G.c.Cut X) :
    G.postpone (a+b) A = G.postpone b (G.postpone a A) := by
  unfold postpone
  rw [tau_add ha hb, Mor.seq_push]

theorem shift_slice (ha : 0 ≤ a) (hb : 0 ≤ b) (X : N) :
    G.postpone b (G.slice a X) = G.slice (a+b) X := by
  rw [← postpone_top, ← postpone_add G ha hb, postpone_top]

theorem rect_slice (ha : 0 ≤ a) (hb : 0 ≤ b) (X Y : N) :
    G.rect (G.slice a X) (G.slice b Y) = G.slice (a+b) (X ⊗ₒ Y) := by
  rw [← postpone_top G a, ← postpone_top G b, rect_shift, shift_rect, rect_top_top,
    ← postpone_add G ha hb, postpone_top]

theorem slice_comap (a : ℝ) (f : Mor X Y) :
    G.slice a X ≤ G.c.comap f (G.slice a Y) := by
  rw [← Palet.map_le, ← postpone_top, ← postpone_map, ← postpone_top]
  exact G.postpone_mono _ le_top

theorem profile_zero (Y : N) : (len C).profile (G.ev Y) 0 = G.rank Y := by
  rw [(len C).profile_of_linear (G.h Y)]
  simp [G.pos]

theorem gap_left (A A' : G.c.Cut X) (B : G.c.Cut Y) :
    gap (G.rect A B) (G.rect A' B) ≤ gap A A' * G.rank Y := by
  rw [← G.profile_zero]
  exact ((G.ev.mul ..).hom.gap_push ..).trans
    (Epic.gap_tensor _ _ _ (G.killed _) (G.killed _))

theorem gap_right (A : G.c.Cut X) (B B' : G.c.Cut Y) :
    gap (G.rect A B) (G.rect A B') ≤ gap B B' * G.rank X := by
  rw [← (G.braid B _).eq, ← (G.braid B' _).eq]
  exact ((G.ev.map _).gap_push ..).trans (G.gap_left ..)

theorem gap_rect (A A' : G.c.Cut X) (B B' : G.c.Cut Y) :
    gap (G.rect A B) (G.rect A' B') ≤ gap A A' * G.rank Y + gap B B' * G.rank X :=
  (gap_triangle _ (G.rect A' B) _).trans (add_le_add (G.gap_left ..) (G.gap_right ..))

theorem colength_bound (A : G.c.Cut X) (B : G.c.Cut Y) :
    gap ⊤ (G.rect A B) ≤ gap ⊤ A * G.rank Y + gap ⊤ B * G.rank X := by
  simpa only [rect_top_top] using G.gap_rect ⊤ A ⊤ B

theorem colength_slice (ha : 0 ≤ a) (haw : a ≤ G.W) (X : N) :
    gap ⊤ (G.slice a X) = a * G.rank X := by
  rw [gap, top_inf_eq]
  change (len C).sb ⊤ - (len C).sb (D a (G.ev X)) = _
  rw [(len C).sb_top, (len C).sb_D, sub_sub_cancel, G.h, min_eq_left haw, max_eq_left ha]

section
variable {α : Type*} [Lattice α] [Ranked α] [OrderTop α]

private theorem cg (A B : α) : gap A B = gap ⊤ B - gap ⊤ (A ⊔ B) := by
  rw [gap_eq, gap, gap, top_inf_eq, top_inf_eq]
  ring

private theorem cgl {A B : α} (e : B ≤ A) : gap A B = gap ⊤ B - gap ⊤ A := by
  rw [cg, sup_eq_left.mpr e]

private theorem cgi (A B : α) : gap A B = gap ⊤ (A ⊓ B) - gap ⊤ A := by
  rw [gap, gap, gap, top_inf_eq, top_inf_eq]
  ring

private theorem cid {A B : α} (e : B ≤ A) (d : gap ⊤ B = gap ⊤ A) : B = A :=
  le_antisymm e (gap_eq_zero.mp (by rw [cgl e,d,sub_self]))

end

variable {A A' : G.c.Cut X} {B : G.c.Cut Y}

section
variable (ha : 0 ≤ a) (hb : 0 ≤ b) (w : a+b ≤ G.W)
include ha hb w

theorem colength_eq (l : G.slice a X ≤ A) (r : G.slice b Y ≤ B) :
    gap ⊤ (G.rect A B) = gap ⊤ A * G.rank Y + gap ⊤ B * G.rank X := by
  apply le_antisymm (G.colength_bound A B)
  have d := G.gap_rect A (G.slice a X) B (G.slice b Y)
  rw [cgl (G.rect_mono l r), cgl l, cgl r, rect_slice G ha hb,
    colength_slice G (add_nonneg ha hb) w, colength_slice G ha (by linarith),
    colength_slice G hb (by linarith), G.isRank.tensor] at d
  linarith only [d]

theorem gap_left_eq (A : G.c.Cut X) (l : G.slice a X ≤ A') (r : G.slice b Y ≤ B) :
    gap (G.rect A B) (G.rect A' B) = gap A A' * G.rank Y := by
  rw [cg, ← G.sup_rect, colength_eq G ha hb w l r,
    colength_eq G ha hb w (l.trans le_sup_right) r, cg A]
  ring

omit ha hb w in
theorem gap_gc (A : G.c.Cut X) (f : Mor X Z) (T : G.c.Cut Z) :
    gap (G.c.map f A) T = gap A (G.c.comap f T) := (G.c.ev.map f).gap_gc ..

theorem rect_inf_comap (l : G.slice a X ≤ A) (r : G.slice b Y ≤ B) (f : Mor X Z)
    {T : G.c.Cut Z} (t : G.slice a Z ≤ T) :
    G.rect (A ⊓ G.c.comap f T) B =
      G.rect A B ⊓ G.c.comap (f ▷ₐ Y) (G.rect T B) := by
  apply cid
  · refine le_inf (G.rect_mono inf_le_left le_rfl) ?_
    rw [← Palet.map_le, map_rect, Palet.map_aid]
    exact G.rect_mono (by rw [Palet.map_le]; exact inf_le_right) le_rfl
  · have d := G.gap_gc (G.rect A B) (f ▷ₐ Y) (G.rect T B)
    rw [map_rect, Palet.map_aid, gap_left_eq G ha hb w _ t r, gap_gc] at d
    rw [cgi, cgi (G.rect A B)] at d
    rw [colength_eq G ha hb w l r] at d
    have lt : G.slice a X ≤ G.c.comap f T :=
      (G.slice_comap a f).trans (G.c.comap_mono f t)
    rw [colength_eq G ha hb w (le_inf l lt) r]
    linarith only [d]

theorem rect_comaps (r : G.slice b Y ≤ B) {J : Type*} {V : J → N}
    (s : Finset J) (f : ∀ j, Mor X (V j)) (T : ∀ j, G.c.Cut (V j))
    (t : ∀ j, G.slice a _ ≤ T j) :
    G.rect (s.inf fun j => G.c.comap (f j) (T j)) B =
    G.rect ⊤ B ⊓ s.inf (fun j => G.c.comap (f j ▷ₐ Y) (G.rect (T j) B)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    rw [Finset.inf_insert, inf_comm, rect_inf_comap G ha hb w _ r _ (t j), ih, inf_assoc,
      Finset.inf_insert]
    · exact congrArg _ (inf_comm ..)
    · exact Finset.le_inf fun k _ =>
        (G.slice_comap _ _).trans (G.c.comap_mono _ (t k))

end

theorem gap_shift (a : ℝ) (A A' : G.c.Cut X) :
    gap (G.postpone a A) (G.postpone a A') ≤ gap A A' := (tau a _).gap_push ..

section
variable (ha : 0 ≤ a) (hb : 0 ≤ b) (w : a+b ≤ G.W)
include ha hb w

theorem colength_shift (l : G.slice a X ≤ A) :
    gap ⊤ (G.postpone b A) = gap ⊤ A + b * G.rank X := by
  have c := G.gap_shift b A (G.slice a X)
  have d := G.gap_shift b ⊤ A
  rw [cgl (G.postpone_mono _ l), shift_slice G ha hb,
    colength_slice G (add_nonneg ha hb) w, cgl l, colength_slice G ha (by linarith)] at c
  rw [cgl (G.postpone_mono b (show A ≤ ⊤ from le_top)), postpone_top,
    colength_slice G hb (by linarith)] at d
  linarith only [c,d]

theorem gap_shift_eq (A : G.c.Cut X) (l : G.slice a X ≤ A') :
    gap (G.postpone b A) (G.postpone b A') = gap A A' := by
  have : G.postpone b (A ⊔ A') = G.postpone b A ⊔ G.postpone b A' := Mor.push_sup ..
  rw [cg, ← this, colength_shift G ha hb w l,
    colength_shift G ha hb w (l.trans le_sup_right), cg A]
  ring

end

/-- Pullback estimate with spectator. -/
theorem gap_comaps_rect (ha : 0 ≤ a) (hb : 0 ≤ b) (w : a+b+b ≤ G.W)
    (l : G.slice a X ≤ A) (r : G.slice b Y ≤ B)
    {J : Type*} {V : J → N} (s : Finset J) (f : ∀ j, Mor X (V j)) (T : ∀ j, G.c.Cut (V j))
    (t : ∀ j, G.slice a _ ≤ T j) :
    gap (s.inf fun j => G.c.comap (f j ▷ₐ Y) (G.rect (T j) B)) (G.rect A B) ≤
    gap (s.inf fun j => G.c.comap (f j) (G.postpone b (T j))) (G.postpone b A) * G.rank Y := by
  have lex : G.slice (a+b) _ ≤ G.rect A B := by
    rw [← rect_slice G ha hb]
    exact G.rect_mono l r
  rw [← gap_shift_eq G (add_nonneg ha hb) hb w _ lex, ← shift_rect]
  refine le_trans ?_ (G.gap_left _ _ B)
  apply gap_mono_left
  rw [rect_comaps G (add_nonneg ha hb) hb w r]
  · refine le_inf ((G.postpone_mono _ le_top).trans ?_) ?_
    · rw [← G.rect_top_top, ← rect_shift, postpone_top]
      exact G.rect_mono le_rfl r
    · refine Finset.le_inf fun j hj => ?_
      rw [shift_rect, ← Palet.map_le, ← postpone_map]
      exact G.postpone_mono _ (by rw [Palet.map_le]; exact Finset.inf_le hj)
  · intro j
    rw [← shift_slice G ha hb]
    exact G.postpone_mono _ (t j)

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
