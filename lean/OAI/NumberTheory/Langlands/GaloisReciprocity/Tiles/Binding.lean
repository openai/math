module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Panel.Ramp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Rotate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Power
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Binding the pages

Each binding gives a chart in the stack, i.e., a family of flags with
an additive law. It includes the tracks (constant temperatures in
each tier). Grading with the ramp carries triangle-permuted readings
into fixed pages of the chart. Summing the pages gives the track with
heater temperatures.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {A : Alphabet} {S : Static} {L : Mill} {D : Drum A}
  {s : Side} {J : Type} {P : Panel}

structure Binding (D : Drum A) (s : Side) (J : Type) (P : Panel) where
  e : D.bank s P.rear ≃ P.cells J

namespace Binding

variable (B : Binding D s J P)

def chart (C : Climate S) (x : P.Index J → ℝ) (u v : ℝ) : S.Flag (A.prod P.rear) :=
  D.stack s C (P.grid B.e C x) u v

def second (C : Climate S) : Turn S (A.prod P.rear) where
  d := B.chart C (P.ramp D.amp) 0 0
  e := B.chart C (-P.ramp D.amp) 0 0

def sheet (T : Texture L D s J) (C : Climate L.S) (j : J) : L.S.Flag (A.prod P.rear) :=
  B.chart C (P.stencil s j D.amp) (sel s D.amp 0) (T.boost j)

variable [Fintype J]

section

variable {C : Climate S} (h : C.Valid)
include h

theorem track (u v : ℝ) :
    D.track C s P.rear u v =
      B.chart C (fun _ => sel s u v) (sel s v u) u := by
  rw [chart, (P.grid_law B.e h).const, D.track_stack h]

theorem plus (x y : P.Index J → ℝ) (u v u' v' : ℝ) :
    B.chart C x u v + B.chart C y u' v' =
      B.chart C (x+y) (u+u') (v+v') := by
  unfold chart
  rw [D.stack_add s h,(P.grid_law B.e h).add]

theorem zero : B.chart C 0 0 0 = 0 := by
  rw [chart, (P.grid_law B.e h).zero h,D.stack_zero s h]

theorem good : (B.second C).Good := by
  simp [Turn.Good,second,B.plus h,B.zero h]

theorem stays (x : P.Index J → ℝ) (u v : ℝ) :
    (B.second C).Takes (B.chart C x u v) (B.chart C x u v) := by
  simp [Turn.Takes, Transforms, second, B.plus h]

theorem stays_track (u v : ℝ) :
    (B.second C).Takes (D.track C s P.rear u v) (D.track C s P.rear u v) := by
  rw [B.track h]
  exact B.stays h ..

end

variable (T : Texture L D s J) {C : Climate L.S}
  (h : C.Valid)

theorem sheet_step (h : C.Valid) (ha : 0 ≤ D.amp) (j : J) :
    B.sheet T C j = T.step C j (C.tag (P.axis B.e s j) D.amp) := by
  rw [sheet, chart, P.grid_stencil _ h _ _ ha, Texture.step]

theorem erase (h : C.Valid) (ha : 0 ≤ D.amp)
    {g : Equiv.Perm (P.cells J)} (hg : P.Triangle g) (j : J) :
    (B.second C).Takes (T.step C j (C.tag (P.axis (B.e.trans g) s j) D.amp)) (B.sheet T C j) := by
  refine ⟨?_,(B.stays h _ _ _).2⟩
  simp only [sheet, Texture.step, second, chart]
  rw [D.stack_add s h,D.stack_add s h, P.erase B.e h s j hg ha]

private theorem stencil_sum (D : Drum A) (P : Panel) (s : Side) :
    ∑ j : J, P.stencil s j D.amp =
      fun _ => sel s ((copies (Nat.card J) s - 1 : ℝ)*D.amp)
        (copies (Nat.card J) s * D.amp) := by
  funext i
  rw [Finset.sum_apply,P.stencil_sum]
  cases s <;> simp [sel,copies]

private theorem tail_sum (D : Drum A) (s : Side) :
    ∑ _j : J, sel s D.amp 0 =
      sel s (copies (Nat.card J) s * D.amp) ((copies (Nat.card J) s - 1 : ℝ)*D.amp) := by
  cases s <;> simp [sel,copies,Nat.card_eq_fintype_card]

include h

theorem sum_le {f : L.S.Flag (A.prod P.rear) → ℝ}
    (z : f 0 = 0) (p : ∀ x y, f x + f y ≤ f (x+y)) :
    ∑ j, f (B.sheet T C j) ≤ f (D.track C s P.rear
      ((copies (Nat.card J) s - 1 : ℝ)*D.amp) (copies (Nat.card J) s * D.amp)) := by
  classical
  have aux (w : Finset J) :
      ∑ j ∈ w, f (B.sheet T C j) ≤ f (B.chart C (∑ j ∈ w, P.stencil s j D.amp)
        (∑ _j ∈ w, sel s D.amp 0) (∑ j ∈ w, T.boost j)) := by
    induction w using Finset.induction_on with
    | empty => simp [B.zero h,z]
    | @insert j w hj ih =>
      simp only [Finset.sum_insert hj, ← B.plus h]
      exact (add_le_add le_rfl ih).trans (p ..)
  specialize aux Finset.univ
  simp only [Texture.boost] at aux
  rw [stencil_sum,tail_sum,T.bonus_sum] at aux
  rw [B.track h]; exact aux

end Binding

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
