module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.SparkGap
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Koszul expense identity

Price crossings and gap length. No literal inclusions needed.
Under square-zero:
* Gap length + crossing prices ≤ layer mass + two diagonal errors.
* Equality for full range.

Also map-diff lemmas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fire
open Cube
open scoped Ac
variable {N C : Ac.{0}} {n : ℕ}

def lamp (F : AF N C) {X : Vtx n → N} (e : ∀ s t, Edge s t → Mor (X s) (X t)) s t h :=
  F.map (e s t h)

section
variable (F : AF N C) {X : Vtx n → N} (e : ∀ s t, Edge s t → Mor (X s) (X t))

variable (X) in
abbrev store (k : ℕ) := bipro (fun s : Layer n k => X s)

variable (X) in
def align (k) : IsoA (F (store X k)) (store (fun s => F (X s)) k) := F.biproIso _

lemma lamp_inc (s t) :
    F.map (inc s t (e s t)) = inc s t (lamp F e s t) := by
  by_cases h : Edge s t
  · rcases variants h with p|p <;> simp [inc_edge h,p,lamp]
  · simp [inc_zero h]

lemma align_diff (k) :
    F.map (diff _ e k) ≫ₐ (align F X (k+1)).hom =
      (align F X k).hom ≫ₐ diff _ (lamp F e) k := by
  simp only [align,diff,F.biproIso_matrix,lamp_inc]

lemma align_sq {k} (h : diff _ e k ≫ₐ diff _ e (k+1) = 0) :
    diff _ (lamp F e) k ≫ₐ diff _ (lamp F e) (k+1) = 0 := by
  apply (align F X k).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc,← align_diff,Mor.seq_assoc,← align_diff,
    ← Mor.seq_assoc,← F.map_seq,h,F.map_zero,Mor.zero_seq,Mor.seq_zero]

end

variable [Abel C] (L : Length C ℝ)
section
variable {X Y : C}

def lag (A B : Sb X) := L.sb (A ⊔ B) - L.sb B

lemma lag_nonneg (A B : Sb X) : 0 ≤ lag L A B := sub_nonneg.mpr (L.sb_mono le_sup_right)

lemma lag_inf (A B : Sb X) : lag L A B = L.sb A - L.sb (A ⊓ B) := by
  unfold lag; linarith [L.modular A B]

lemma lag_defect (A B : Sb X) : L (A.defect B) = lag L A B := by
  rw [lag_inf]
  have h := L.sb_push_add B.proj A
  rw [Sb.ker_proj] at h
  exact eq_sub_of_add_eq h

lemma lag_sup (A B D : Sb X) :
    lag L (A ⊔ B) D ≤ lag L A D + lag L B D := by
  have h : lag L A (B ⊔ D) ≤ lag L A D := by
    rw [lag_inf,lag_inf]
    exact sub_le_sub le_rfl (L.sb_mono (inf_le_inf le_rfl le_sup_right))
  unfold lag at *
  rw [sup_assoc]
  linarith

lemma lag_meet (A B D : Sb X) :
    lag L A (B ⊓ D) ≤ lag L A B + lag L A D := by
  have h : lag L (A ⊓ B) D ≤ lag L A D :=
    sub_le_sub (L.sb_mono (sup_le_sup inf_le_left le_rfl)) le_rfl
  rw [lag_inf] at h
  rw [lag_inf,← inf_assoc,lag_inf L A B]
  linarith

lemma lag_pull (f : Mor X Y) (A : Sb X) (B : Sb Y) :
    lag L A (f.pull B) = lag L (f.push A) B := by
  rw [lag_inf,← lag_defect,Sb.defect]
  have h := L.sb_push_add (f ≫ₐ B.proj) A
  rw [Mor.ker_seq,Sb.ker_proj,Mor.seq_push] at h
  exact (eq_sub_of_add_eq h).symm

end

variable {X : Vtx n → C} (e : ∀ s t, Edge s t → Mor (X s) (X t))
  (A B : ∀ s, Sb (X s))

def arc (k) :=
  lag L ((diff _ e k).push (layerCut X A k)) (layerCut X B (k+1))

def arcIn (k) :=
  if k = 0 then 0 else arc L e A B (k-1)

/-- Accounting identity. -/
lemma tally (k) :
    L (gap _ e A B k) + (arc L e A B k + arcIn L e A B k) =
      L.sb (layerCut X A k) - L.sb (layerCut X B k) +
        lag L (supply _ e A B k) (demand _ e A B k) := by
  have h : arc L e A B k = L.sb (layerCut X A k) - L.sb (demand _ e A B k) := by
    rw [arc, ← lag_pull,lag_inf,demand]
  have i : arcIn L e A B k = L.sb (supply _ e A B k) - L.sb (layerCut X B k) := by
    cases k
    · simp [arcIn,supply]
    · rw [arcIn, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, arc,supply,lag,sup_comm]
  rw [gap, lag_defect,h,i,lag,lag,sup_comm]
  abel

def Round (k : ℕ) :=
  k ≠ 0 → diff _ e (k-1) ≫ₐ diff _ e (k-1+1) = 0

lemma bound {k} (h : Round e k) :
    L (gap _ e A B k) + (arc L e A B k + arcIn L e A B k) ≤
      lag L (layerCut X A k) (layerCut X B k) +
        arc L e B B k + arcIn L e A A k := by
  rw [tally]
  have t :
      lag L (layerCut X B k) (demand _ e A B k) ≤
        lag L (layerCut X B k) (layerCut X A k) + arc L e B B k := by
    rw [arc, ← lag_pull]
    exact lag_meet ..
  have u : lag L (supply _ e A B k) (demand _ e A B k) ≤
      lag L (layerCut X B k) (demand _ e A B k) + arcIn L e A A k := by
    cases k with
    | zero => simp [supply,arcIn]
    | succ k =>
      rw [supply,arcIn,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
      apply (lag_sup ..).trans
      apply add_le_add le_rfl
      rw [demand]
      apply (lag_meet ..).trans
      specialize h (Nat.succ_ne_zero _)
      change diff X e k ≫ₐ diff X e (k+1) = 0 at h
      rw [lag_pull, ← Mor.seq_push,h]
      simp [arc,lag]
  unfold lag at *
  rw [sup_comm (layerCut X A k)]
  linarith

lemma band_bot (k) : layerCut X (fun _ => ⊥) k = ⊥ := Sb.prodPi_bot _
lemma band_top (k) : layerCut X (fun _ => ⊤) k = ⊤ := Sb.prodPi_top _

lemma arc_full (k) : arc L e (fun _ => ⊤) (fun _ => ⊥) k = L.rk (diff _ e k) := by
  simp [arc,band_top,band_bot,lag,Length.rk]

lemma raw_eq {k} (h : Round e k) :
    let a := fun s => (⊤ : Sb (X s)); let b := fun s => (⊥ : Sb (X s))
    L (gap _ e a b k) + (arc L e a b k + arcIn L e a b k) = L (store X k) := by
  dsimp only
  apply le_antisymm
  · apply (bound _ _ _ _ h).trans
    simp [band_top,band_bot,arcIn,arc,lag,store]
  · rw [tally,band_top,band_bot,L.sb_top,L.sb_bot,sub_zero]
    exact le_add_of_nonneg_right (lag_nonneg ..)


lemma View.raw [Measured C] {c : Supply.Cost N} {F : AF N C} {w}
    (g : View c F w) (X : Vtx n → N) (a : ∀ s t, Edge s t → Mor (X s) (X t))
    (h : ∀ k, diff _ a k ≫ₐ diff _ a (k+1) = 0) : Law c F w X a := by
  intro k
  let A := fun s => (⊤ : Sb (F (X s)))
  let B := fun s => (⊥ : Sb (F (X s)))
  have price j : arc (len C) (lamp F a) A B j = c.cost (diff _ a j) * w := by
    rw [arc_full, ← (len C).rk_epic_seq (align F X j).hom_epic,
      ← align_diff, (len C).rk_seq_monic _ (align F X _).hom_monic]
    exact g.cost _
  have prev : arcIn (len C) (lamp F a) A B k = incoming c X a k * w := by
    cases k <;> simp [incoming,arcIn,price]
  have t : Round (lamp F a) k := fun _ => align_sq _ _ (h _)
  have q := raw_eq (len C) (lamp F a) t
  dsimp only at q
  rw [price,prev,← (len C).iso (align F X k),g.rank] at q
  change len C (gap _ (lamp F a) A B k) =
    (c.rank (store X k) - _ - _) * w
  linarith

theorem gapKit : GapKit where
  raw h := h.raw
  bolt_zero h a p r k :=
    bolt_local r k (fun u _ => ⟨_, h, a u⟩) (fun st _ => p _ _ _ st)

end OAI.NumberTheory.Langlands.LatticeModifications.Fire
