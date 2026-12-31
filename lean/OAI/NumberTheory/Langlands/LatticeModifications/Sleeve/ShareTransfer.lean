module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Tag
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.AF.SaturatedEmbedding
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers

/-!
# Keeping a spread across an exact scaling
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open Cube
open scoped Ac

variable {C D : Ac.{0}}
  [Abel C] [Measured C]
  [Abel D] [Measured D]
  {F : AF C D}

open Tag

lemma spans_post (scale : F.Scales 1) (sat : F.SaturatedEmbedding)
    {Z : Type*} {V : Tag C Z} {S : Share V} (s : S.Spans) :
    (S.post F).Spans where
  spreads a := by
    change (F.map _).push (F.sub _) ≤ F.sub _
    rw [← scale.exact.sub_push]
    exact F.sub_mono (s.spreads a)
  least {T} h := by
    obtain ⟨T,rfl⟩ := sat.sub_surj _ T
    apply F.sub_mono
    exact s.least fun a => scale.faithful_one.sub_le_sub.mp (by rw [scale.exact.sub_push]; exact h a)

variable {X Y : C}

lemma trip_fee (scale : F.Scales 1) (e : Mor X Y) (S : Sb X) (T : Sb Y) :
    len _ (((F.map e).push (F.sub S)).defect (F.sub T)) = len _ ((e.push S).defect T) := by
  rw [defect_back,defect_back, ← scale.exact.sub_pull, ← scale.exact.sub_inf,
    scale.sb_eq,scale.sb_eq]

lemma straight_fee (scale : F.Scales 1) (S T : Sb X) :
    len _ ((F.sub S).defect (F.sub T)) = len _ (S.defect T) := by
  simpa using trip_fee scale (aid _) S T

lemma layer_fee (scale : F.Scales 1)
    {n : ℕ} (X : Vtx n → C) (e : ∀ s t, Edge s t → Mor (X s) (X t)) (S : ∀ s, Sb (X s)) (k) :
    len _ (gap (fun s => F (X s)) (fun s t g => F.map (e s t g))
      (fun s => F.sub (S s)) (fun _ => ⊥) k) =
      len _ (gap X e S (fun _ => ⊥) k) := by
  obtain ⟨i⟩ := PIT.Fuse.af_gap_iso scale.exact X e S (fun _ => ⊥) k
  simpa [scale.len_eq] using ((len _).iso i).symm
