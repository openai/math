module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Panel
import OAI.NumberTheory.Langlands.StringDiagramTactic
public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
# Packing

Present the tensor of scene relation and passive E through a wire X.
This presents all template cuts (on books this session can see) in X.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}
variable {X Y Z G : N} {g : Gallery D} {s : Session g ι} {t : Session g κ}

structure Pack (s : Session g ι) (E X : N) where
  load : Mor X (s.scene.amb ⊗ₒ E)
  monic : load.Monic
  range : load.range = (D.S.rel s.scene).tensor ⊤

namespace Pack
variable (P : Pack s E X)

open Classical in
/-- Cut in the wire (defaulting to bottom on books beyond support). -/
def read (b : Book g ι m) (T : Rule m E) :=
  if h : s.Sees b then P.load.pull (T _ h.showing) else ⊥

variable {b : Book g ι m}

lemma read_eq (h : s.Sees b) (T) : P.read b T = P.load.pull (T _ h.showing) :=
  dite_eq_left h

lemma read_extend {b' : Book g ι n} (h : s.Sees b') {i} (hi : b.Into b' i) (T) :
    P.read b' (Rule.extend T i) = P.read b T := by
  rw [P.read_eq h, P.read_eq (h.mono hi), h.showing_mono hi]; rfl

lemma loading (h : s.Sees b) {T : Rule m E} (ht : D.Formula T) :
    P.load.push (P.read b T) = T _ h.showing := by
  rw [P.read_eq h, Mor.push_pull, P.range]
  exact inf_eq_left.mpr (ht.le _ _)

lemma rk_read [SurfaceTheorem] [Fintype ι] (h : s.Sees b) {T : Rule m E} (ht : D.Formula T) :
    rk (P.read b T) = D.mass T b.X := by
  rw [(SurfaceTheorem.surface D).weight b.legal h.here ht, Rule.weight, s.total, div_one,
    ← P.loading h ht]
  exact ((len N).sb_push_monic P.monic _).symm

include P in
lemma len_eq : len N X = len N E := by
  have h : rk (P.load.push ⊤) = rk (⊤ : Sb X) := (len N).sb_push_monic P.monic _
  rw [Mor.push_top, P.range, Sb.rk_tensor, Sb.rk_top, Sb.rk_top,
    show rk _ = 1 from s.total, one_mul] at h
  exact h.symm

lemma read_full (h : s.Sees b) : P.read b (Rule.full D.S m E) = ⊤ := by
  apply P.monic.push_injective
  rw [P.loading h (.full D.scene ..), Mor.push_top, P.range]
  rfl

lemma read_bot (h : s.Sees b) : P.read b ⊥ = ⊥ := by
  apply P.monic.push_injective
  rw [P.loading h .bot, Mor.push_bot]
  rfl

lemma read_inf (h : s.Sees b) (T U) :
    P.read b (T ⊓ U) = P.read b T ⊓ P.read b U := by
  rw [P.read_eq h, P.read_eq h, P.read_eq h, ← Mor.pull_inf]
  rfl

lemma read_sup (h : s.Sees b) {T U : Rule m E}
    (ht : D.Formula T) (hu : D.Formula U) :
    P.read b (T ⊔ U) = P.read b T ⊔ P.read b U := by
  apply P.monic.push_injective
  rw [P.loading h (.sup ht hu), Mor.push_sup, P.loading h ht, P.loading h hu]
  rfl

/-- Transport a passive morphism. -/
def Slides (V : Pack s F Y) (f : Mor E F) (u : Mor X Y) :=
  u ≫ₐ V.load = P.load ≫ₐ s.scene.amb ◁ₐ f

section
variable {P} {V : Pack s F Y} {f : Mor E F} {u : Mor X Y}

lemma Slides.sortLo (hf : P.Slides V f u) (h : s.Sees b)
    {T : Rule m E} {U : Rule m F} (ht : D.Formula T) (hu : D.Formula U) :
    P.read b (Rule.sortLo f T U) = low u (P.read b T) (V.read b U) := by
  apply P.monic.push_injective
  rw [P.loading h (.sortLo ht hu f), push_low _ _ V.monic _ hf, P.loading h ht, V.loading h hu]
  rfl

lemma Slides.sortHi (hf : P.Slides V f u) (h : s.Sees b)
    {T : Rule m E} {U : Rule m F} (ht : D.Formula T) (hu : D.Formula U) :
    V.read b (Rule.sortHi f T U) = high u (P.read b T) (V.read b U) := by
  apply V.monic.push_injective
  rw [V.loading h (.sortHi ht hu f), push_high _ _ _ hf, P.loading h ht, V.loading h hu]
  rfl

lemma Slides.push (hf : P.Slides V f u) (h : s.Sees b)
    {T : Rule m E} (ht : D.Formula T) :
    V.read b (Rule.push f T) = u.push (P.read b T) := by
  apply V.monic.push_injective
  rw [V.loading h (.push ht f), ← Mor.seq_push, hf, Mor.seq_push, P.loading h ht]
  rfl

end

/-- Amplify by spectator. -/
@[instance_reducible]
def amp (F : N) : Pack s (E ⊗ₒ F) (X ⊗ₒ F) where
  load := (P.load ▷ₐ F) ≫ₐ (tAssoc ..).hom
  monic := (P.monic.tensor (IsoA.refl F).hom_monic).seq (tAssoc ..).hom_monic
  range := by
    rw [Mor.range_seq, Mor.range_tensor, P.range, Mor.range_aid,
      Sb.assoc_push_tensor, Sb.top_tensor_top]

lemma read_amplify (h : s.Sees b) {T : Rule m E} (ht : D.Formula T) (U : Sb F) :
    (P.amp F).read b (Rule.amplify T U) = (P.read b T).tensor U := by
  apply (P.amp F).monic.push_injective
  rw [(P.amp F).loading h (.amplify ht U)]
  dsimp only [amp]
  rw [Mor.seq_push, Sb.push_tensor, P.loading h ht, Mor.aid_push]
  rfl

lemma amp_slides (f : Mor F G) :
    (P.amp F).Slides (P.amp G) (E ◁ₐ f) (X ◁ₐ f) := by
  simp only [Slides, amp]
  strings

end Pack
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
