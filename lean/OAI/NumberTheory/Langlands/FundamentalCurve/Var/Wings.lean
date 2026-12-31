module

public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Folio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rank
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
Cylinder and sail calculus
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {X E F G H I J K : N}
namespace Wings

section
variable (U : Sb (X ⊗ₒ E)) (W : Sb F)

lemma wing_rank : rk (wing U W) = rk U * rk W := by rw [wing, rk_iso, Sb.rk_tensor]

lemma wing_top_rank : rk (wing U (⊤ : Sb F)) = rk U * len N F := by
  rw [wing_rank,Sb.rk_top]

omit [Measured N] [TensorMeasured N] in
lemma wing_mono {U V : Sb (X ⊗ₒ E)} {W T : Sb F}
    (h : U ≤ V) (k : W ≤ T) : wing U W ≤ wing V T :=
  Mor.push_mono _ (Sb.tensor_mono h k)

lemma wing_push (f : Mor E G) (g : Mor F H) :
    (X ◁ₐ (f ⊗ₐ g)).push (wing U W) = wing ((X ◁ₐ f).push U) (g.push W) := by
  rw [wing, ← Mor.seq_push, wing, ← Sb.push_tensor, ← Mor.seq_push]
  congr 1
  strings

lemma wing_pushR (g : Mor F H) :
    (X ◁ₐ (E ◁ₐ g)).push (wing U W) = wing U (g.push W) := by
  simpa using wing_push U W (aid E) g

lemma wing_pushL (f : Mor E G) :
    (X ◁ₐ (f ▷ₐ F)).push (wing U W) = wing ((X ◁ₐ f).push U) W := by
  simpa using wing_push U W f (aid F)


omit [Measured N] [TensorMeasured N] in
lemma wing_bot (W : Sb F) : wing (⊥ : Sb (X ⊗ₒ E)) W = ⊥ := by simp [wing]

lemma wing_low (f : Mor E G) (V) :
    low (X ◁ₐ (f ▷ₐ F)) (wing U W) (wing V W) = wing (low (X ◁ₐ f) U V) W := by
  symm; unfold wing; rw [low_tensor]
  exact push_low _ _ (IsoA.hom_monic _) _ (by strings) ..

lemma wing_high (f : Mor E G) (V) :
    high (X ◁ₐ (f ▷ₐ F)) (wing U W) (wing V W) = wing (high (X ◁ₐ f) U V) W := by
  symm; unfold wing; rw [high_tensor]
  exact push_high _ _ _ (by strings) ..

lemma wing_inf (V) : wing (U ⊓ V) W = wing U W ⊓ wing V W := by
  simpa [low] using (wing_low U W (aid _) V).symm

lemma wing_gap (V) : gap (wing U W) (wing V W) = gap U V * rk W := by
  rw [gap, gap, ← wing_inf, wing_rank, wing_rank, sub_mul]

lemma wing_chain (T : Sb G) :
    (X ◁ₐ (tAssoc ..).hom).push (wing (wing U W) T) = wing U (W.tensor T) := by
  unfold wing
  rw [Rule.tensor_push_r, ← Mor.seq_push, ← Mor.seq_push,
    ← Sb.assoc_push_tensor, ← Mor.seq_push]
  congr 1
  strings

omit [TensorMeasured N] in
lemma flip_rank (U : Sb (X ⊗ₒ E ⊗ₒ F)) : rk (flipWing U) = rk U :=
  rk_iso ((IsoA.refl X).tensor (tBraid ..)) _

lemma sail_rank : rk (sail U F) = rk U * len N F := by rw [sail,flip_rank,wing_top_rank]

omit [Measured N] [TensorMeasured N] in
lemma sail_mono {U V : Sb (X ⊗ₒ E)} (h : U ≤ V) (F) : sail U F ≤ sail V F :=
  Mor.push_mono _ (wing_mono h le_rfl)

lemma sail_push (f : Mor E G) (g : Mor F H) :
    (X ◁ₐ (g ⊗ₐ f)).push (sail U F) = flipWing (wing ((X ◁ₐ f).push U) (g.push ⊤)) := by
  rw [sail, flipWing, ← Mor.seq_push, ← wing_push, flipWing, ← Mor.seq_push]
  congr 1
  strings

lemma sail_pushR (f : Mor E G) (F) :
    (X ◁ₐ (F ◁ₐ f)).push (sail U F) = sail ((X ◁ₐ f).push U) F := by
  simpa [sail] using sail_push U f (aid F)

lemma sail_pushL (g : Mor F H) :
    (X ◁ₐ (g ▷ₐ E)).push (sail U F) ≤ sail U H := by
  have e := sail_push U (aid E) g
  simp only [show X ◁ₐ aid E = aid _ from by strings,Mor.aid_push] at e
  exact e.le.trans (Mor.push_mono _ (wing_mono le_rfl le_top))

lemma sail_inf (V) : sail (U ⊓ V) F = sail U F ⊓ sail V F := by
  unfold sail flipWing
  rw [wing_inf]
  exact ((IsoA.refl X).tensor (tBraid ..)).hom_monic.push_inf ..

lemma sail_wing (W : Sb F) (G) :
    (X ◁ₐ (tAssoc ..).hom).push (wing (sail U G) W) = sail (wing U W) G := by
  unfold sail flipWing
  rw [← wing_pushL, ← Mor.seq_push]
  suffices aux : wing (wing U (⊤ : Sb G)) W =
      (X ◁ₐ (tAssoc ..).inv).push (wing U ((⊤ : Sb G).tensor W)) by
    rw [aux,
      ← Sb.braid_push_tensor W ⊤, ← wing_pushR, ← wing_chain]
    simp only [← Mor.seq_push]
    congr 1
    strings
  rw [← wing_chain, ← Mor.seq_push, show _ ≫ₐ _ = aid _ from by strings, Mor.aid_push]

lemma sail_sail (F G : N) :
    sail (sail U G) F =
      (X ◁ₐ (tAssoc ..).hom).push (sail U (F ⊗ₒ G)) := by
  unfold sail flipWing
  rw [← wing_pushL, ← Sb.top_tensor_top F G]
  rw [← Sb.braid_push_tensor (⊤ : Sb G) ⊤, ← wing_pushR, ← wing_chain]
  simp only [← Mor.seq_push]
  congr 1
  strings

end

def lid (a : Sb X) (E) := a.tensor (⊤ : Sb E)

lemma lid_wing (a : Sb X) (E F : N) :
    wing (lid a E) (⊤ : Sb F) = lid a _ := by
  rw [wing,lid,lid,Sb.assoc_push_tensor,Sb.top_tensor_top]

lemma lid_sail (a : Sb X) (E F : N) :
    sail (lid a E) F = lid a _ := by
  rw [sail, lid_wing, flipWing, lid]
  rw [Sb.push_tensor, Mor.aid_push, ← Mor.pull_top (tBraid E F).hom,
    (tBraid E F).hom_epic.push_pull]; rfl

lemma lid_rank (a : Sb X) (E) : rk (lid a E) = rk a * len N E := by
  rw [lid, Sb.rk_tensor, Sb.rk_top]

variable {a : Sb X} {U : Sb (X ⊗ₒ E)} {V : Sb (X ⊗ₒ F)}

lemma lid_push (h : U ≤ lid a E) (f : Mor E F) :
    (X ◁ₐ f).push U ≤ lid a F := by
  refine (Mor.push_mono _ h).trans ?_
  unfold lid
  rw [Sb.push_tensor, Mor.aid_push]
  exact Sb.tensor_mono le_rfl le_top

lemma lid_high (h : U ≤ lid a E) (k : V ≤ lid a F) (f : Mor E F) :
    high (X ◁ₐ f) U V ≤ lid a F := sup_le (lid_push h f) k

end Wings
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
