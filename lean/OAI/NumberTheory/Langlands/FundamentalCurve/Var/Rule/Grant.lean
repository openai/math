module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pledge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Exit
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Grant: rank bounds on a template preimage under exit
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {P : Palette N} {S : Scene P} {B : Badge P}
variable {m n : Machine P} {E F : N}
namespace Rule
variable {c : Loom P m.A} {A T : Rule m E} {W : Rule (m.take c) E}

abbrev fat (A : Rule m E) (c : Loom P m.A) : Rule (m.take c) E :=
  A.extend (.take m c)

def Grant (A T : Rule m E) (f : Mor (cash c) F) (W : Rule (m.take c) E) :=
  ∀ {n} (i : m.Emb n),
    W _ (i.add c) = low (pay n (shiftL i.a c) f E)
      (fat A c _ (i.add c)) ((T _ i).tensor ⊤)

theorem Template.grant (hs : S.Sound) (ha : Template S B A) (ht : Template S B T)
    (c : Loom P m.A) (f : Mor (cash c) F) :
    ∃ W : Rule (m.take c) E, Template S B W ∧ Grant A T f W := by
  let g := (tBraid (cash c) E).hom ≫ₐ E ◁ₐ f
  have ha' : Template S B (fat A c) := .extend ha _
  obtain ⟨W,hw,h⟩ := Template.uncurry hs c
    ((ha'.curry hs).sortLo (ht.amplify ⊤) g)
    (fun _ _ => inf_le_left.trans (Mor.push_mono _ (ha'.le ..)))
  refine ⟨W, hw, fun {n} i => ?_⟩
  apply (hatch n (shiftL i.a c) E).hom_monic.push_injective
  change Rule.curry c W n i = _
  rw [h]
  symm
  exact push_low _ _ (tAssoc n.amb E F).hom_monic _
    (by unfold pay hatch leanRight g; strings!) ..

namespace Grant

open Combinatorics.Langlands

variable {f : Mor (cash c) F} (h : Grant A T f W)
include h
omit [Measured N] [TensorMeasured N] in
lemma le (i : m.Emb n) : W _ (i.add c) ≤ fat A c _ (i.add c) :=
  (h i).le.trans inf_le_left

omit [TensorMeasured N] [Measured N] in
lemma push (i : m.Emb n) :
    (pay n (shiftL i.a c) f E).push (W _ (i.add c)) ≤ (T _ i).tensor ⊤ := by
  rw [h,Mor.push_le_iff]
  exact inf_le_right

lemma gap_fat {U : Rule m E} (hu : Structural S U) (hua : U ≤ A) (i : m.Emb n) :
    gap (fat U c _ (i.add c)) (W _ (i.add c)) ≤ gap (U n i) (T n i) * len N F := by
  rw [h]
  have he : fat U c _ (i.add c) ≤ low (pay n (shiftL i.a c) f E)
      (fat A c _ (i.add c)) ((U _ i).tensor ⊤) :=
    le_inf (hua ..) ((Mor.push_le_iff ..).mp (hu.pay_le ..))
  apply le_trans (gap_mono_left he _)
  refine (gap_inf₂ ..).trans ?_
  rw [gap_self,zero_add]
  refine (Mor.gap_pull ..).trans ?_
  rw [gap,gap,sub_mul,← Sb.rk_top,← Sb.rk_tensor,← Sb.rk_tensor]
  exact sub_le_sub le_rfl (rk_mono (le_inf (Sb.tensor_mono inf_le_left le_rfl)
    (Sb.tensor_mono inf_le_right le_rfl)))

end Grant
end Rule
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
