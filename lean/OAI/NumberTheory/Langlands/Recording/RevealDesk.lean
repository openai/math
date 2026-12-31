module

public import OAI.NumberTheory.Langlands.DeskRun
public import OAI.NumberTheory.Langlands.RevealVia
import OAI.NumberTheory.Langlands.Recording.Desk.DeskComponent
import OAI.NumberTheory.Langlands.AFBasic

/-! # Fiber-restriction intertwiners through desk recording -/

public section
namespace OAI.NumberTheory.Langlands.Recording
open scoped Ac

namespace Layers.Compatible

variable {C D : Ac} {X Y Z : C} {L : Type} {P : Layers X L}
    {Q : Layers Y L} {R : Layers Z L}
    {a : Mor X Y} {b : ∀ l, Mor (P.obj l) (Q.obj l)}

lemma seq {a' : Mor Y Z} {b' : ∀ l, Mor (Q.obj l) (R.obj l)}
    (h : P.Compatible Q a b) (h' : Q.Compatible R a' b') :
    P.Compatible R (a ≫ₐ a') (fun l => b l ≫ₐ b' l) := by
  intro l
  obtain ⟨u,h₁,h₂⟩ := h l
  obtain ⟨v,h₃,h₄⟩ := h' l
  refine ⟨u ≫ₐ v, ?_, ?_⟩
  · rw [← Mor.seq_assoc, h₁, Mor.seq_assoc, Mor.seq_assoc, h₃]
  · rw [← Mor.seq_assoc, h₂, Mor.seq_assoc, Mor.seq_assoc, h₄]

lemma map (f : AF C D) (h : P.Compatible Q a b) :
    (P.map f).Compatible (Q.map f) (f.map a) (fun l => f.map (b l)) := by
  intro l
  obtain ⟨u,h₁,h₂⟩ := h l
  refine ⟨f.map u, ?_, ?_⟩
  · simp only [Layers.map, ← f.map_seq, h₁]
  · simp only [Layers.map, ← f.map_seq, h₂]

end Layers.Compatible

open Equiv bipro Reveal
namespace Desk

open CategoryTheory.Langlands

variable {C D : Ac} [Tensor C] {S T I H L : Type}
    [Finite S] [Finite T] [Finite H] [Finite I]
    (R : Desk C I L) (X : S → C) (p : S → Perm I)
    (k : Reveal S H) (j : H)

lemma compat_insert :
    (R.layers (k.restrict X j) (fun s => p s)).Compatible (R.layers X p)
      (k.insert X j ▷ₐ R.slot) (fun l => k.insert (R.pieces X (ofLex l)) j) := by
  intro l
  refine ⟨k.insert (R.sources X (ofLex l)) j, ext_out fun s => ?_, ext_out fun s => ?_⟩
  · erw [← Mor.seq_assoc, R.incl_inc, ← tMap_seq, k.incl_insert, Mor.seq_aid,
      ← Mor.seq_assoc (incl _ s) (k.insert (R.sources X (ofLex l)) _),
      k.incl_insert (R.sources X (ofLex l)) j s, R.incl_inc]
  · erw [← Mor.seq_assoc, R.incl_read, Mor.seq_assoc,
      k.incl_insert (R.pieces X (ofLex l)) j s,
      ← Mor.seq_assoc (incl _ s) (k.insert (R.sources X (ofLex l)) _),
      k.incl_insert (R.sources X (ofLex l)) j s, R.incl_read]
    rfl

lemma compat_select :
    (R.layers X p).Compatible (R.layers (k.restrict X j) (fun s => p s))
      (k.select X j ▷ₐ R.slot) (fun l => k.select (R.pieces X (ofLex l)) j) := by
  intro l
  refine ⟨k.select (R.sources X (ofLex l)) j, ?_, ext_in fun s => ?_⟩
  · apply (((tRight R.slot).biproIso (k.restrict X j)).hom_isIso.cancel_right).mp
    apply ext_in
    intro s
    simp only [Mor.seq_assoc, AF.biproIso_hom_proj]
    erw [← (tRight R.slot).map_seq (k.select X j), k.select_proj,
      R.inc_proj X, R.inc_proj (k.restrict X j),
      ← Mor.seq_assoc (k.select _ _), k.select_proj]
  · erw [Mor.seq_assoc, k.select_proj, R.read_proj, Mor.seq_assoc, R.read_proj,
      ← Mor.seq_assoc, k.select_proj]
    rfl

lemma compat_mask :
    (R.layers X p).Compatible (R.layers X p)
      (k.mask X j ▷ₐ R.slot) (fun l => k.mask (R.pieces X (ofLex l)) j) := by
  simpa only [← tMap_seq, Mor.aid_seq, select_insert] using
    (R.compat_select X p k j).seq (R.compat_insert X p k j)

variable [Abel C] [TensorExact C] [Tensor D] [Abel D]
  [Measured D] [TensorMeasured D] [LengthComplete D]
  [LinearOrder I] [Finite L] [LinearOrder L]
  {X p} (f : TFun C D)

lemma sends_run (hf : f.Exact) (hr : R.Ready) {Y : T → C} {q : T → Perm I}
    {a : Mor (bipro X) (bipro Y)}
    {b : ∀ l, Mor (R.block X (ofLex l)) (R.block Y (ofLex l))}
    (h : (R.layers X p).Compatible (R.layers Y q) (a ▷ₐ R.slot) b)
    (l : I → L) {a' b'}
    (ha : f.Carries (f.biproIso X) (f.biproIso Y) a a')
    (hb : f.Carries (f.biproIso (R.pieces X l)) (f.biproIso (R.pieces Y l)) (b (toLex l)) b')
    {F : Score (Sb (bipro fun s => f (X s)))} {G : Score (Sb (bipro fun s => f (Y s)))}
    {u v} (hs : a'.Sends (F.ge u) (G.ge v)) :
    b'.Sends ((R.run f p F l).ge u) ((R.run f q G l).ge v) := by
  erw [Mor.sends_iff_push, run, run, IsoA.ge_score, IsoA.ge_score,
      ((R.valid_layers p hr).map hf).ge_score, ((R.valid_layers q hr).map hf).ge_score]
  change b'.push ((f.biproIso (R.pieces X l)).hom.push _) ≤ Mor.push _ _
  erw [← Mor.seq_push, ← hb.comm, Mor.seq_push]
  apply Mor.push_mono
  apply (h.map f.toAF).cut
  simp only [start, IsoA.ge_score, AF.Scales.ge_score]
  change Mor.push _ ((f.mul _ _).hom.push _) ≤ Mor.push _ _
  rw [← Mor.seq_push, ← f.mul_nat, AF.map_aid, Mor.seq_push]
  apply Mor.push_mono
  change ((tRight (f R.slot)).map _).push ((tRight _).sub _) ≤ (tRight _).sub _
  rw [← (tRight_exact _).sub_push]
  apply AF.sub_mono
  change (f.map a).push ((f.biproIso X).inv.push _) ≤ Mor.push _ _
  rw [← Mor.seq_push, ← ha.inv_comm, Mor.seq_push]
  exact Mor.push_mono _ (Mor.sends_iff_push.mp hs)

lemma loss_run (hf : f.Exact) (hr : R.Ready)
    {F : Score (Sb (bipro fun s => f (X s)))} {d : ℝ}
    (hk : k.Loss F d) (l : I → L) :
    k.Loss (R.run f p F l) d := by
  have carr (Z : S → C) (h : H) : f.Carries (f.biproIso Z) (f.biproIso Z)
      (k.mask Z h) (k.mask (fun s => f (Z s)) h) := by
    rw [← AF.biproVia_refl]
    exact k.via_mask ..
  intro j t
  exact R.sends_run f hf hr (R.compat_mask X p k j) l (carr _ _) (carr _ _) (hk j t)

end Desk
end OAI.NumberTheory.Langlands.Recording
