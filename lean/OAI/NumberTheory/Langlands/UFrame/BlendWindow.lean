module

public import OAI.NumberTheory.Langlands.ThroughBlend
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension

/-!
# Action of blend on windows

Componentwise on raw arrows (even mixed widths), hence on all cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac

open Cloud Filter

variable [Serre.Available.{0}] [Brew]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (r : V.Reindex U) (P : I → Cloud) (Q : J → Cloud)
variable (e : ∀ j, Emb (P (r j)) (Q j))

open Wires

private lemma cross (d c b : ℝ) (X Y : (U.brew P).N) (f : U.RawEdge P d c X Y)
    (g : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y))
    (h : d ≤ b) (k : c ≤ b)
    (hg : ∀ i, (P i).W.down h _ ≫ₐ f i = (P i).W.down k _ ≫ₐ (P i).W.coeff (g i) c) :
    (U.brew P).W.down h X ≫ₐ U.bedge P d c X Y f =
      (U.brew P).W.down k X ≫ₐ (U.brew P).W.coeff (U.bmat P X Y g) c := by
  rw [← bedge_down, ← bedge_down, ← bedge_coeff, ← bedge_seq, ← bedge_seq]
  exact congrArg _ (funext hg)

variable [ExtensionKit.{0,0}] (d c : ℝ)

section
variable (U) (B : Cloud)

lemma bdiag_arr (d c : ℝ) (X Y) (f : Mor (B.W.eval d X) (B.W.eval c Y)) :
    (U.bdiag B).arr f =
      U.bedge _ d c ((U.bdiag B).F X) ((U.bdiag B).F Y) (fun _ => f) := by
  obtain ⟨g, hg⟩ := B.W.X_arrow f (le_max_left d c) (le_max_right d c)
  apply ((U.brew _).W.down_epic (le_max_left d c) ((U.bdiag B).F X)).cancel.mp
  rw [(U.bdiag B).arr_of_down hg]
  exact (cross _ d c _ ((U.bdiag B).F X) ((U.bdiag B).F Y)
    (fun _ => f) (fun _ => g) _ _ (fun _ => hg)).symm

lemma bdiag_sub (d : ℝ) (X) (p : Sb (B.W.eval d X)) :
    (U.bdiag B).sub p =
      U.bsub _ d ((U.bdiag B).F X) (fun _ => p) := by
  obtain ⟨Y, f, rfl⟩ := B.W.X_range_surj p
  rw [Emb.sub_range, bdiag_arr, ← bsub_range]

end

variable [Blend]

namespace Reindex

lemma mix_bedge (X Y) (f : U.RawEdge P d c X Y) :
    (r.mix P Q e).arr (U.bedge P d c X Y f) =
      V.bedge Q d c ((r.mix P Q e).F X) ((r.mix P Q e).F Y)
        (fun j => (e j).arr (f (r j))) := by
  choose g hg using fun i => (P i).W.X_arrow (f i) (le_max_left d c) (le_max_right d c)
  apply ((V.brew Q).W.down_epic (le_max_left d c) ((r.mix P Q e).F X)).cancel.mp
  rw [(r.mix P Q e).arr_of_down (cross P d c _ X Y f g _ _ hg), mix_bmat]
  exact (cross Q d c _ _ _ _ _ _ _ (fun j => (e j).arr_of_down (hg (r j)))).symm

lemma mix_bsub (X) (p : U.RawCut P d X) :
    (r.mix P Q e).sub (U.bsub P d X p) =
      V.bsub Q d ((r.mix P Q e).F X) (fun j => (e j).sub (p (r j))) := by
  obtain ⟨f, rfl⟩ := U.raw_column P d X p
  rw [bsub_range, Emb.sub_range, mix_bedge, ← bsub_range]
  simp only [Emb.sub_range]

lemma brook_bedge (X Y) (f : U.RawEdge P d c X Y) :
    (r.brook P).arr (U.bedge P d c X Y f) =
      V.bedge _ d c ((r.brook P).F X) ((r.brook P).F Y) (fun j => f (r j)) := by
  unfold brook
  rw [mix_bedge]
  simp only [Emb.id_arr]

lemma brook_bsub (X) (p : U.RawCut P d X) :
    (r.brook P).sub (U.bsub P d X p) =
      V.bsub _ d ((r.brook P).F X) (fun j => p (r j)) := by
  unfold brook
  rw [mix_bsub]
  simp only [Emb.id_sub]

end Reindex

section
variable (U) (R : I → Cloud) (b : ∀ i, Emb (P i) (R i))

lemma blend_bedge (d c : ℝ) (X Y) (f : U.RawEdge P d c X Y) :
    (U.blend P R b).arr (U.bedge P d c X Y f) =
      U.bedge R d c ((U.blend P R b).F X) ((U.blend P R b).F Y)
        (fun i => (b i).arr (f i)) :=
  (Reindex.id U).mix_bedge P R b d c X Y f

lemma blend_bsub (d : ℝ) (X) (p : U.RawCut P d X) :
    (U.blend P R b).sub (U.bsub P d X p) =
      U.bsub R d ((U.blend P R b).F X) (fun i => (b i).sub (p i)) :=
  (Reindex.id U).mix_bsub P R b d X p

end

variable (U) (B : Cloud) (W : UFrame J)

lemma tint_bedge (d c : ℝ) (X Y) (f : U.RawEdge (fun _ => B) d c X Y) :
    (U.tint B W).arr (U.bedge _ d c X Y f) =
      U.bedge _ d c ((U.tint B W).F X) ((U.tint B W).F Y)
        (fun i => (W.bdiag B).arr (f i)) :=
  U.blend_bedge _ _ (fun _ => W.bdiag B) d c X Y f

lemma tint_bsub (d : ℝ) (X) (p : U.RawCut (fun _ => B) d X) :
    (U.tint B W).sub (U.bsub _ d X p) =
      U.bsub _ d ((U.tint B W).F X) (fun i => (W.bdiag B).sub (p i)) :=
  U.blend_bsub _ _ (fun _ => W.bdiag B) d X p

end OAI.NumberTheory.Langlands.UFrame
