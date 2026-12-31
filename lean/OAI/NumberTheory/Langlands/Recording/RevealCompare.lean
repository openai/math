module

public import OAI.NumberTheory.Langlands.Recording.RevealDesk
public import OAI.NumberTheory.Langlands.Normalized
import OAI.NumberTheory.Langlands.Score.OverlapCost

/-! Compare restriction-then-run with run-then-restriction. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac
open bipro

namespace Reveal
variable {S H : Type} [Finite S] [Finite H] (k : Reveal S H) (j : H)

/-- Pull back the history to a fiber. -/
abbrev subpath (w : List (Reveal S H)) : List (Reveal (k.fiber j) H) :=
  w.map (fun a => a.reindex Subtype.val)

variable {C D : Ac}

lemma mask_insert (X : S → C) (a : Reveal S H) (i) :
    (a.reindex Subtype.val).mask (k.restrict X j) i ≫ₐ k.insert X j =
      k.insert X j ≫ₐ a.mask X i := by
  refine ext_out fun s => ?_
  rw [← Mor.seq_assoc _ (k.insert X j), incl_insert, mask, mask, incl_map_seq, incl_map,
    incl_insert]
  rfl

lemma mask_select_swap (X : S → C) (a : Reveal S H) (i) :
    a.mask X i ≫ₐ k.select X j =
      k.select X j ≫ₐ (a.reindex Subtype.val).mask (k.restrict X j) i := by
  refine ext_in fun s => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, select_proj, mask, mask, map_proj, map_proj,
    ← Mor.seq_assoc, select_proj]
  rfl

lemma map_insert (f : AF C D) (X : S → C) :
    f.Carries (f.biproIso (k.restrict X j)) (f.biproIso X)
      (k.insert X j) (k.insert (fun s => f (X s)) j) := by
  rw [← AF.biproVia_refl, ← f.biproVia_refl X]
  exact k.via_insert ..

lemma map_select (f : AF C D) (X : S → C) :
    f.Carries (f.biproIso X) (f.biproIso (k.restrict X j))
      (k.select X j) (k.select (fun s => f (X s)) j) := by
  rw [← AF.biproVia_refl, ← AF.biproVia_refl]
  exact k.via_select ..

variable [Abel C] {X : S → C} {U : Sb (k.groups X j)} {V : Sb (bipro X)}

lemma path_insert (h : (k.insert X j).Sends U V) (w : List (Reveal S H)) :
    (k.insert X j).Sends (pathCut U (k.subpath j w)) (pathCut V w) := by
  induction w with
  | nil => exact h
  | cons a _ ih =>
    exact (a.reindex Subtype.val).sends_stepCut a rfl (k.mask_insert j X a) ih

lemma path_select (h : (k.select X j).Sends V U) (w : List (Reveal S H)) :
    (k.select X j).Sends (pathCut V w) (pathCut U (k.subpath j w)) := by
  induction w with
  | nil => exact h
  | cons a _ ih => exact a.sends_stepCut (a.reindex Subtype.val) rfl (k.mask_select_swap j X a) ih

end Reveal

open Equiv Reveal
namespace Desk

open CategoryTheory.Langlands

variable {C D : Ac} [Tensor C] [Abel C] [TensorExact C]
    [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]
    {S H I L : Type} [Finite S] [Finite H] [Finite I] [Finite L] [LinearOrder I] [LinearOrder L]

lemma compare (R : Desk C I L) (f : TFun C D) (hr : R.Ready) (hf : f.Exact)
    {X : S → C} (p : S → Perm I) (F : Score (Sb (bipro fun s => f (X s))))
    (l : I → L) (w : List (Reveal S H)) (k : Reveal S H) (j : H)
    {d : ℝ} (hd : 0 ≤ d) (hk : k.Loss F d) :
    (k.read (path (R.run f p F l) w) j).nd2
      (path (R.run f (X := k.restrict X j) (fun s => p s) (k.read F j) l)
        (k.subpath j w)) ≤ d := by
  apply Score.nd2_le_of_overlap hd
  · intro t
    rw [ge_readCut, ge_pathCut, ge_pathCut]
    apply k.readCut_upper
    apply k.path_select
    refine R.sends_run f hf hr (R.compat_select X p k j) l
      (k.map_select j f.toAF X) (k.map_select ..) ?_
    rw [ge_readCut]
    exact k.sends_select (hk j t)
  · intro t
    rw [ge_readCut, ge_pathCut, ge_pathCut]
    apply (show ∀ {U V}, (k.insert (R.sectorsAfter f X l) j).Sends U V → U ≤ k.readCut V j
      from fun h _ hx => k.readCut_lower (h hx))
    apply k.path_insert
    refine R.sends_run f hf hr (R.compat_insert X p k j) l
      (k.map_insert j f.toAF X) (k.map_insert ..) ?_
    rw [ge_readCut]
    exact k.sends_insert (hk j t)

end Desk
end OAI.NumberTheory.Langlands.Recording
