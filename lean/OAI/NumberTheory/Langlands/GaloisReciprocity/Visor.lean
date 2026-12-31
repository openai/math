module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam
public import OAI.NumberTheory.Langlands.Weight.RankedWeight
public import OAI.NumberTheory.Langlands.RankedInterval
import Mathlib.Tactic.LinearCombination

/-!
# Cropping a screen

A label-independent shade on a screen defines a new screen of all
cuts within it, and a beam for cropping to it. Used e.g. for an
aperture or lens within a specialization window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {S : Static}

/-- Label-independent shade: a cut at every label, invariant under extension. -/
structure Visor (X : Screen S) where
  shade (A) : X.Cut A
  push_shade {A B} (f : Port A B) : X.push f (shade A) = shade B

namespace Visor

attribute [simp] push_shade

variable {X Y : Screen S} {A B C : Alphabet} (V : Visor X)

/-- Rank of the shade. -/
def area : ℝ := rk (V.shade finiteKit.unit)

theorem area_nonneg : 0 ≤ V.area := rk_nonneg _
theorem area_le_rank : V.area ≤ X.rank := X.rk_le_rank _

@[simp] theorem rk_shade (A) : rk (V.shade A) = V.area := by
  unfold area
  rw [← X.rk_push (.left A finiteKit.unit) (V.shade A),
    ← X.rk_push (.right A finiteKit.unit) (V.shade finiteKit.unit),
    V.push_shade, V.push_shade]

theorem indep (d : S.Cut A) :
    rk (V.shade A ⊓ X.st d) = V.area * rk d := by
  rw [← X.rk_push (.right A A), X.push_inf, V.push_shade,
    ← V.push_shade (.left A A), X.indep (Port.apart _ _), rk_shade]

theorem shade_st_sup (c d : S.Cut A) :
    V.shade A ⊓ X.st (c ⊔ d) = (V.shade A ⊓ X.st c) ⊔ (V.shade A ⊓ X.st d) := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [X.st_sup]
    exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  · have h := rk_sup_add_rk_inf (V.shade A ⊓ X.st c) (V.shade A ⊓ X.st d)
    rw [inf_inf_inf_comm, inf_idem, ← X.st_inf, indep, indep, indep] at h
    rw [indep]
    apply le_of_eq
    linear_combination V.area * rk_sup_add_rk_inf c d - h

theorem cut_hull {f : Port A C} {g : Port B C} (h : f.Apart g)
    (x : X.Cut A) (d : S.Cut B) :
    V.shade C ⊓ (X.push f x ⊔ X.push g (X.st d)) =
      X.push f (V.shade A ⊓ x) ⊔ X.push g (V.shade B ⊓ X.st d) := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [X.push_inf, X.push_inf, V.push_shade, V.push_shade]
    exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  · have h₁ := rk_sup_add_rk_inf (V.shade C) (X.push f x ⊔ X.push g (X.st d))
    have h₂ := rk_sup_add_rk_inf (X.push f x) (X.push g (X.st d))
    have h₃ := rk_sup_add_rk_inf (X.push f (V.shade A ⊔ x)) (X.push g (X.st d))
    have h₄ := rk_sup_add_rk_inf (X.push f (V.shade A ⊓ x))
      (X.push g (V.shade B ⊓ X.st d))
    have h₅ := rk_sup_add_rk_inf (V.shade A) x
    have e : X.push f (V.shade A ⊓ x) ⊓ X.push g (V.shade B ⊓ X.st d) =
        X.push f (V.shade A ⊓ x) ⊓ X.push g (X.st d) := by
      rw [X.push_inf, X.push_inf, V.push_shade, V.push_shade, inf_inf_inf_comm, inf_idem,
        inf_assoc]
    rw [rk_shade] at h₁ h₅
    rw [X.indep h, X.rk_push] at h₂ h₃
    rw [X.push_sup, V.push_shade, sup_assoc] at h₃
    rw [e, X.indep h, X.rk_push, X.rk_push, V.indep] at h₄
    apply le_of_eq
    linear_combination h₁ + h₂ - h₃ - h₄ - (1 - rk d) * h₅

/-- Rank scaling to normalize. -/
def scale : PosReal :=
  if h : 0 < V.area then ⟨V.area⁻¹, inv_pos.mpr h⟩ else 1

/-- Cuts within the shade. -/
abbrev Cut (A) :=
  Weight V.scale (RankIcc (bot_le (a := V.shade A)))

/-- Forgetful. -/
def forget (x : V.Cut A) : X.Cut A := x.val.val

theorem forget_injective : Function.Injective (V.forget (A := A)) :=
  fun _ _ h => Weight.val_injective (RankIcc.val_injective h)

theorem forget_le (x : V.Cut A) : V.forget x ≤ V.shade A := x.val.upper

theorem rk_eq (x : V.Cut A) : rk x = V.scale * rk (V.forget x) := by
  rw [Weight.rk_def, RankIcc.rk_eq, CutOK.rk_bot, sub_zero]
  rfl

theorem rank_eq_one : (V.scale : ℝ) * V.area = 1 ↔ 0 < V.area := by
  rcases V.area_nonneg.eq_or_lt with h | h
  · simp [← h]
  · exact iff_of_true (by rw [scale, dite_eq_left h]; exact inv_mul_cancel₀ h.ne') h

def wrap (x : X.Cut A) (h : x ≤ V.shade A) : V.Cut A := ⟨⟨x, bot_le, h⟩⟩

def push (f : Port A B) (x : V.Cut A) : V.Cut B :=
  V.wrap (X.push f (V.forget x)) (by
    rw [← V.push_shade f]
    exact (X.push_le_push ..).mpr (V.forget_le _))

def cut (x : X.Cut A) : V.Cut A :=
  V.wrap (V.shade A ⊓ x) inf_le_left

theorem push_cut (f : Port A B) (x : X.Cut A) :
    V.push f (V.cut x) = V.cut (X.push f x) :=
  V.forget_injective (show X.push f (V.shade _ ⊓ x) = V.shade _ ⊓ _ by
    rw [X.push_inf, V.push_shade])

/-- Screen cropped to a visor. -/
@[instance_reducible] def screen : Screen S where
  Cut := V.Cut
  rank := V.scale * V.area
  rank_spec := by
    rcases V.area_nonneg.eq_or_lt with h | h
    · left; rw [← h, mul_zero]
    · right; exact V.rank_eq_one.mpr h
  rk_top A := (V.rk_eq _).trans (congrArg (_ * ·) (V.rk_shade A))
  push := V.push
  push_refl x := V.forget_injective (X.push_refl (V.forget x))
  push_trans f g x := V.forget_injective (X.push_trans f g (V.forget x))
  rk_push f x := by
    rw [rk_eq, rk_eq]
    exact congrArg (_ * ·) (X.rk_push f (V.forget x))
  push_top f := V.forget_injective (V.push_shade f)
  push_bot f := V.forget_injective (X.push_bot f)
  push_inf f x y := V.forget_injective (X.push_inf f (V.forget x) (V.forget y))
  push_sup f x y := V.forget_injective (X.push_sup f (V.forget x) (V.forget y))
  st d := V.cut (X.st d)
  rk_st d := by
    rw [rk_eq, mul_assoc, ← V.indep d]
    rfl
  st_top := by
    intro A
    apply V.forget_injective
    rw [X.st_top]
    exact inf_top_eq _
  st_bot := by
    intro A
    apply V.forget_injective
    rw [X.st_bot]
    exact inf_bot_eq _
  st_inf c d := V.forget_injective
    (show V.shade _ ⊓ X.st (c ⊓ d) = (_ ⊓ _) ⊓ (_ ⊓ _) by
      rw [X.st_inf, inf_inf_inf_comm (V.shade _) (X.st c), inf_idem])
  st_sup c d := V.forget_injective (V.shade_st_sup c d)
  st_push f d := by rw [push_cut, X.st_push]
  indep {_ _ _ f g} h x d := by
    rw [push_cut, rk_eq, rk_eq, mul_assoc, ← X.indep h]
    change _ * rk (X.push f _ ⊓ (V.shade _ ⊓ _)) = _
    have hi : X.push f (V.forget x) ≤ V.shade _ := V.forget_le (V.push f x)
    rw [← inf_assoc, inf_eq_left.mpr hi]

/-- The underlying cut (same as `forget`). -/
def raw (x : V.screen.Cut A) : X.Cut A := V.forget x

def castCut (x : X.Cut A) (h : x ≤ V.shade A) : V.screen.Cut A := V.wrap x h

@[simp] theorem raw_castCut (x : X.Cut A) (h) : V.raw (V.castCut x h) = x := rfl

theorem raw_injective : Function.Injective (V.raw (A := A)) := V.forget_injective

theorem le_shade (x : V.screen.Cut A) : V.raw x ≤ V.shade A := V.forget_le x

@[simp] theorem raw_top : V.raw (⊤ : V.screen.Cut A) = V.shade A := rfl
@[simp] theorem raw_bot : V.raw (⊥ : V.screen.Cut A) = ⊥ := rfl
@[simp] theorem raw_le {x y : V.screen.Cut A} : V.raw x ≤ V.raw y ↔ x ≤ y := Iff.rfl
@[simp] theorem raw_inf (x y : V.screen.Cut A) : V.raw (x ⊓ y) = V.raw x ⊓ V.raw y := rfl
@[simp] theorem raw_sup (x y : V.screen.Cut A) : V.raw (x ⊔ y) = V.raw x ⊔ V.raw y := rfl

@[simp] theorem raw_push (f : Port A B) (x : V.screen.Cut A) :
    V.raw (V.screen.push f x) = X.push f (V.raw x) := rfl

@[simp] theorem raw_st (d : S.Cut A) : V.raw (V.screen.st d) = V.shade A ⊓ X.st d := rfl

@[simp] theorem screen_rank : V.screen.rank = 1 ↔ 0 < V.area := V.rank_eq_one

theorem screen_rk (x : V.screen.Cut A) : rk x = V.scale * rk (V.raw x) := V.rk_eq x

@[simp] theorem rk_raw (x : V.screen.Cut A) : rk (V.raw x) = V.area * rk x := by
  rcases V.area_nonneg.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact le_antisymm ((rk_mono (V.le_shade x)).trans_eq ((V.rk_shade A).trans h.symm))
      (rk_nonneg _)
  · rw [screen_rk, ← mul_assoc, mul_comm V.area, V.rank_eq_one.mpr h, one_mul]

/-- Crop to the visor. -/
def crop : Beam X V.screen where
  cut := V.cut
  monotone {_} := fun _ _ h => V.raw_le.mp (inf_le_inf_left _ h)
  bound A := ⟨V.scale, V.scale.property.le, fun x y h => by
    rw [V.screen_rk, V.screen_rk, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ V.scale.property.le
    change rk (V.shade A ⊓ y) - rk (V.shade A ⊓ x) ≤ _
    linarith [rk_sup_add_rk_inf (V.shade A) x, rk_sup_add_rk_inf (V.shade A) y,
      rk_mono (sup_le_sup_left h (V.shade A))]⟩
  cut_push f x := (V.push_cut f x).symm
  cut_st _ := rfl
  cut_box {A B C f g} _ x d := by
    apply V.raw_injective
    change V.shade C ⊓ _ =
      X.push f (V.shade A ⊓ x) ⊓ X.push g (V.shade B ⊓ X.st d)
    rw [X.push_inf, X.push_inf, V.push_shade, V.push_shade, inf_inf_inf_comm, inf_idem]
  cut_hull h x d := V.raw_injective (V.cut_hull h x d)

@[simp] theorem raw_crop (x : X.Cut A) :
    V.raw (V.crop.cut x) = V.shade A ⊓ x := rfl

@[simp] theorem crop_raw (x : V.screen.Cut A) : V.crop.cut (V.raw x) = x :=
  V.raw_injective (inf_eq_right.mpr (V.le_shade x))

theorem beam_shade_static (b : Beam X Y) (d : S.Cut A) :
    b.cut (V.shade A ⊓ X.st d) = b.cut (V.shade A) ⊓ Y.st d := by
  apply Y.push_injective (.right A A)
  rw [← b.cut_push, X.push_inf, Y.push_inf, ← b.cut_push, V.push_shade,
    ← V.push_shade (.left A A), b.cut_box (Port.apart _ _), b.cut_push]

/-- Restrict source of a beam to a visor (when it still maps onto top). -/
def feed (b : Beam X Y) (hb : ∀ A, b.cut (V.shade A) = ⊤) :
    Beam V.screen Y where
  cut x := b.cut (V.raw x)
  monotone {_} := fun _ _ h => b.monotone (V.raw_le.mpr h)
  bound A := by
    obtain ⟨c, hc, h⟩ := b.bound A
    refine ⟨c * V.area, mul_nonneg hc V.area_nonneg, fun x y e => ?_⟩
    rw [mul_assoc, mul_sub V.area, ← rk_raw, ← rk_raw]
    exact h (V.raw_le.mpr e)
  cut_push p x := b.cut_push p (V.raw x)
  cut_st d := by rw [raw_st, beam_shade_static, hb, top_inf_eq]
  cut_box h x d := by
    rw [raw_inf, raw_push, raw_push, raw_st, X.push_inf, V.push_shade, ← inf_assoc,
      inf_eq_left.mpr (show X.push _ (V.raw x) ≤ _ from V.le_shade (V.screen.push _ x)),
      b.cut_box h]
  cut_hull h x d := by
    rw [raw_sup, raw_push, raw_push, raw_st]
    apply le_antisymm
    · rw [← b.cut_hull h, X.push_inf]
      exact b.monotone (sup_le_sup le_rfl inf_le_right)
    · rw [← b.cut_push]
      refine sup_le (b.monotone le_sup_left) ?_
      have hst : b.cut (V.shade _ ⊓ X.st d) = Y.st d := by
        rw [beam_shade_static, hb, top_inf_eq]
      rw [← hst, ← b.cut_push]
      exact b.monotone le_sup_right

@[simp] theorem cut_feed (b : Beam X Y) (hb) (x : V.screen.Cut A) :
    (V.feed b hb).cut x = b.cut (V.raw x) := rfl

instance : PartialOrder (Visor X) :=
  PartialOrder.lift shade (by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl)

/-- Restriction between visors. -/
def res {U V : Visor X} (h : U ≤ V) : Beam V.screen U.screen :=
  V.feed U.crop (fun A => U.raw_injective (inf_eq_left.mpr (h A)))

@[simp] theorem raw_res {U V : Visor X} (h : U ≤ V) (x : V.screen.Cut A) :
    U.raw ((res h).cut x) = U.shade A ⊓ V.raw x := rfl

@[simp] theorem res_crop {U V : Visor X} (h : U ≤ V) (x : X.Cut A) :
    (res h).cut (V.crop.cut x) = U.crop.cut x := by
  apply U.raw_injective
  rw [raw_res, raw_crop, raw_crop, ← inf_assoc, inf_eq_left.mpr (h A)]

end Visor
end OAI.NumberTheory.Langlands.GaloisReciprocity
