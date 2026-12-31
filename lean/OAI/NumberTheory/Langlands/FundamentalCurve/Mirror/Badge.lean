module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tile

/-! Basic path and lift operations on badges. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space

section
variable {d : Type}

@[simp] lemma redV_apply (p : d → P) (i) : redV p i = red (p i) := rfl

lemma redV_onto : Function.Surjective (redV (d := d)) := by
  intro r
  choose p hp using fun i => red_surjective (r i)
  exact ⟨p, funext hp⟩

def origin (r : d → DeckMod) : d → P := (redV_onto r).choose

@[simp] lemma red_origin (r : d → DeckMod) : redV (origin r) = r :=
  (redV_onto r).choose_spec

@[simp] lemma redV_zero {p : d → P} : redV p = 0 ↔ Periods p := by
  simp [funext_iff, Periods]

lemma redV_eq {p q : d → P} (h : redV p = redV q) :
    ∃ l, Periods l ∧ q = p + l :=
  ⟨q-p, redV_zero.mp (by simp [h]), by abel⟩

variable [Fintype d] [Phases] [PhaseLaws]

lemma gauge {B : Matrix d d ℤ} (h : B.IsSymm) :
    ∃ c : (d → P) → K0, (∀ p, c p ≠ 0) ∧
      ∀ p l, Periods l → c (p + l) = deck B 0 l p * c p := by
  refine ⟨fun p => deck B 0 (p-origin (redV p)) (origin (redV p)),
    fun _ => deck_ne _ _ _ _, ?_⟩
  intro p l hl
  have hl' : Periods (p-origin (redV p)) := redV_zero.mp (by simp)
  dsimp only
  rw [map_add, redV_zero.mpr hl, add_zero, add_comm p l, add_sub_assoc, deck_add h _ hl hl',
    add_sub_cancel]

end

namespace Badge

variable [Phases] {L : Type} [AddCommGroup L]
variable (b : Badge L)

lemma red_path (x : L) (p : b.Pts) (s) :
    redV (b.path x p s) = redV p + b.adr x s := map_add ..

lemma path_add (x : L) (p : b.Pts) (s t) :
    b.path x p (s+t) = b.path x (b.path x p s) t := along_add ..

@[simp] lemma path_zero (x : L) (p : b.Pts) :
    b.path x p 0 = p := along_zero ..

lemma tw_path (x : L) (p : b.Pts) (s) :
    b.tw x (b.path x p s) = b.tw x p + b.q x * s := twist_along ..

lemma tw_add (x : L) (p p' : b.Pts) :
    b.tw x (p + p') = b.tw x p + b.tw x p' := by
  simp [tw, twist, mulVec_add, dotProduct_add]

lemma tw_period (x : L) {l} (hl : Periods l) :
    Period (b.tw x l) := by
  simp only [tw, twist, add_zero]
  exact (Periods.of_vp _).dot (hl.mulVec _)

lemma adr_add (x : L) (s t) :
    b.adr x (s+t) = b.adr x s + b.adr x t := by simp [adr, add_smul]

lemma adr_period (x : L) {s} (hs : Period s) :
    b.adr x s = 0 := redV_zero.mpr ((Periods.of_vp _).smul hs)

variable [PhaseLaws]

lemma c_origin_add (x : L) (p : b.Pts) {l} (hl : Periods l) (s) :
    b.c (b.path x (p + l) s) =
      deck b.B 0 l p * phase (b.tw x l) s * b.c (b.path x p s) := by
  have he : pairing l (mp b.B *ᵥ s • vp (b.v x)) = phase (b.tw x l) s := by
    rw [tw, twist, add_zero, ← pairing_smul_vp_right]
    rw [pairing_mp_mulVec, (mp_symm b.symm).eq]
  simp only [path, along]
  rw [add_right_comm p l, b.cocycle _ hl]
  simp only [deck, add_zero, mulVec_add, pairing_add_right, he, mul_assoc]

lemma c_time_add (x : L) (p : b.Pts) (s) {l} (hl : Period l) :
    b.c (b.path x p (s + l)) =
      multiplier (b.q x) (b.tw x p) l s * b.c (b.path x p s) := by
  rw [path_add, path, along, b.cocycle _ ((Periods.of_vp _).smul hl), path, deck_along _ _ _ _ hl]
  rfl

end Badge

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
