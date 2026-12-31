module

public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.Normalized

/-!
# One-sign correction step

Interface for SP Lemma 7.12 (predicate `HasEase`). In grid coordinates,
move toward sign translate's score, stopping at gap L.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open scoped Ac

def easeFn (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (max p.1 ((p.1 + p.2 - L)/2)) ((p.1 + p.2 + L)/2)

theorem easeFn_mono (L : ℝ) : Monotone (easeFn L) := by
  intro p q h
  have h1 : p.1 ≤ q.1 := h.1
  have h2 : p.2 ≤ q.2 := h.2
  exact min_le_min (max_le_max h1 (by linarith)) (by linarith)

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}

def ease (e : IsoA X X) (L : ℝ) (F : Score (Sb X)) : Score (Sb X) :=
  F.map2 (e.score F) (easeFn L) (easeFn_mono L)

structure EaseSpec (e : IsoA X X) (L : ℝ) : Prop where
  fixs {F} : e.score F = F → ease e L F = F
  range {F} : F.InRange (-1) 1 → (ease e L F).InRange (-1) 1
  loss (F) (t : ℝ) : (e.score (ease e L F)).ge (t + L) ≤ (ease e L F).ge t

  loss_pres {F G : Score (Sb X)} (h : ∀ t, F.ge (t + L) ≤ G.ge t) (t : ℝ) :
    (ease e L F).ge (t + L) ≤ (ease e L G).ge t
  nd1 {F G : Score (Sb X)} : F.L2 → G.L2 →
    (ease e L F).nd1 (ease e L G) ≤ F.nd1 G
  nd2 {F G : Score (Sb X)} : F.L2 → G.L2 →
    (ease e L F).nd2 (ease e L G) ≤ F.nd2 G
  decay {F : Score (Sb X)} : F.L2 →
    L * F.nd1 (ease e L F) + (ease e L F).npair (ease e L F) ≤ F.npair F

universe u

class HasEase : Prop where
  spec {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C] {X : C}
    (e : IsoA X X) (he : e.symm = e) {L : ℝ} (hL : 0 ≤ L) : EaseSpec e L

end OAI.NumberTheory.Langlands.Recording
