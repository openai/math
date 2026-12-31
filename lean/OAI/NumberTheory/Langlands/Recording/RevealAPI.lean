module

public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.DeskRun
public import OAI.NumberTheory.Langlands.Recording.Spectator
public import OAI.NumberTheory.Langlands.Recording.Reveal
public import OAI.NumberTheory.Langlands.Normalized

import OAI.NumberTheory.Langlands.Score.Bounds

/-! # Further grading by reveals on records -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open CategoryTheory.Langlands
open Equiv
open scoped Ac

/-- The record scores satisfy: loss, and the spectator property
after any history of further reveals. -/
structure Plays
    {C D : Ac.{0}} [Tensor C] [Abel C] [Tensor D] [Abel D]
    [Measured D] [TensorMeasured D] [LengthComplete D]
    {S I L : Type} [Finite S] [Finite I] [Finite L] [LinearOrder I] [LinearOrder L]
    (R : Desk C I L) (f : TFun C D) {X : S → C} (p : S → Perm I)
    (F : Score (Sb (bipro fun s => f (X s)))) (l : I → L) : Prop where
  inRange {a b : ℝ} : F.InRange a b → (R.run f p F l).InRange a b
  loss {H : Type} [Finite H] {k : Reveal S H} {d : ℝ} :
    k.Loss F d → k.Loss (R.run f p F l) d
  spectator {H : Type} [Finite H] {J K : Type}
      [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
      (w : List (Reveal S H)) (k : Reveal S H) (j : H)
      (e g : J ⊕ K ≃ I) (q : k.fiber j → Perm J) (d : ℝ)
      (hf : F.L2) (hlift : ∀ t, ∃ U, f.biproCut U = F.ge t)
      (hk : k.Loss F d) (hd : 0 ≤ d)
      (hc : ∀ s, Spectator.Factors e g (p s.val) (q s))
      (hl : StrictMono fun i => e (.inl i)) (hr : StrictMono fun i => e (.inr i)) :
    -- smaller desk, on restricted sectors
    let Z := k.restrict X j
    let Q := R.restrict (fun i => e (.inl i))
    let m := fun i => l (e (.inl i))
    let v := w.map (fun a => a.reindex (Subtype.val : k.fiber j → S))
    let small := Reveal.path (Q.run f (X := Z) q (k.read F j) m) v
    -- full reference on this group
    let large := k.read (Reveal.path (R.run f p F l) w) j
    -- compare in realized, split coordinates
    let Y := Spectator.rest e (R.cell l)
    let T := f.iso (Spectator.deskSplit e Z R l)
    (T.score ((f.biproIso (R.pieces Z l)).symm.score large)).nd2
      ((f.mul _ Y).score ((tRight_scales (f Y)).score
        ((f.biproIso (Q.pieces Z m)).symm.score small))) ≤ d

class HasReveals : Prop where
  displacement {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] [QLinear D]
      {S H : Type} [Finite S] [Finite H] {X : S → D} {F : Score (Sb (bipro X))}
      (hf : F.L2) (w : List (Reveal S H)) (d : ℝ) (hd : 0 ≤ d)
      (hloss : ∀ k ∈ w, Reveal.Loss k F d) :
    F.nd2 (Reveal.path F w) ≤ 2 * d * √w.length
  plays {C D : Ac.{0}} [Tensor C] [Abel C] [TensorExact C]
      [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]
      {S I L : Type} [Finite S] [Finite I] [Finite L] [LinearOrder I] [LinearOrder L]
      (R : Desk C I L) (f : TFun C D) (hr : R.Ready) (hf : f.Exact)
      {X : S → C} (p : S → Perm I)
      (F : Score (Sb (bipro fun s => f (X s)))) (l : I → L) :
    Plays R f p F l

namespace Reveal

variable {S H : Type} [Finite S] [Finite H] (k : Reveal S H)
variable {C D : Ac} (X : S → C)

open Backstage Lift

lemma has_join {M : Ac} [Tensor C] {W : Backstage C M} (E : ∀ s, W.Lift (X s)) :
    (Lift.sum (fun j => Lift.sum (fun s : k.fiber j => E s))).Has (Lift.sum E)
      (k.joinIso X) := by
  refine ⟨k.joinIso (fun s => (E s).obj), ?_⟩
  apply shows_of_incl
  intro j
  apply shows_of_incl
  intro s
  change Shows (E s) (Lift.sum E)
    (bipro.incl (k.restrict (fun s => (E s).obj) j) s ≫ₐ k.insert (fun s => (E s).obj) j)
    (bipro.incl (k.restrict X j) s ≫ₐ k.insert X j)
  rw [incl_insert, incl_insert]
  exact shows_incl ..

/-- Joining realized groups: i.e. `joinIso` after using bipro comparison isos. -/
lemma map_join (f : AF C D) :
    f.map (k.joinIso X).hom ≫ₐ (f.biproIso X).hom =
      (f.biproIso (k.groups X)).hom ≫ₐ
        bipro.map (fun j => (f.biproIso (k.restrict X j)).hom) ≫ₐ
        (k.joinIso (fun s => f (X s))).hom := by
  apply bipro.ext_in
  intro s
  obtain ⟨j, hj⟩ : ∃ j, k.key s = j := ⟨_,rfl⟩
  lift s to k.fiber j using hj
  simp only [Mor.seq_assoc, AF.biproIso_hom_proj, ← AF.map_seq, k.join_hom_proj]
  rw [f.map_seq, ← Mor.seq_assoc (bipro.map _), bipro.map_proj, Mor.seq_assoc,
    AF.biproIso_hom_proj, ← Mor.seq_assoc, AF.biproIso_hom_proj]

variable [Abel C] [Measured C] [LengthComplete C] {a b : ℝ}
private lemma iso_range {X Y : C} (e : IsoA X Y) {F : Score (Sb X)} (h : F.InRange a b) :
    (e.score F).InRange a b := by
  rw [Score.InRange, ← Score.ge_eq_top, ← Score.gt_eq_bot] at *
  simp [IsoA.ge_score, IsoA.gt_score, h]

variable {X} {F : Score (Sb (bipro X))}

lemma read_inRange (h : F.InRange a b) (j) : (k.read F j).InRange a b := by
  have h' := iso_range (k.joinIso X).symm h
  unfold read
  rw [Score.InRange, ← Score.ge_eq_top, ← Score.gt_eq_bot] at h' ⊢
  rw [Score.ge_head, Score.gt_head, h'.1, h'.2, Sb.head_top, Sb.head_bot]
  exact ⟨rfl,rfl⟩

lemma path_inRange (h : F.InRange a b) (w : List (Reveal S H)) :
    (path F w).InRange a b := by
  induction w with
  | nil => exact h
  | cons k _ ih => exact iso_range _ ((Score.inRange_direct _).2 (k.read_inRange ih))

end Reveal
end OAI.NumberTheory.Langlands.Recording
