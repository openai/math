module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Home
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Sheet intertwining coherence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}


attribute [local instance_reducible] Sheet.tensor emptySheet

open Ctx.Iso

variable {X Y Z W : C}

namespace Renovate

variable (s : Sheet S X) (t : Sheet S Y) (u : Sheet S Z)

lemma braid :
    Renovate (s.tensor t) (t.tensor s) (tBraid ..) (.braid ..) := by
  refine ⟨tBraid .., ?_⟩
  simp only [Sheet.tensor, pairMove, Stage.join,tInterchange,coh_braid]
  strings [S.amp]

lemma assoc :
    Renovate ((s.tensor t).tensor u) (s.tensor (t.tensor u))
      (tAssoc ..) (.assoc ..) := by
  refine ⟨tAssoc ..,?_⟩
  simp only [Sheet.tensor,pairMove,Stage.join,tInterchange,coh_assoc]
  strings [S.amp]

lemma leftUnit :
    Renovate ((emptySheet S).tensor s) s (tLUnit _) (.lunit _) := by
  refine ⟨tLUnit _,?_⟩
  simp only [Sheet.tensor,pairMove,Stage.join,tInterchange,emptySheet,coh_lunit]
  strings [S.amp]

lemma rightUnit :
    Renovate (s.tensor (emptySheet S)) s (tRUnit _) (.runit _) := by
  refine ⟨tRUnit _,?_⟩
  simp only [Sheet.tensor,pairMove,Stage.join,tInterchange,emptySheet,coh_runit]
  strings [S.amp]

lemma refl : Renovate s s (.refl _) (.refl _) := by
  refine ⟨.refl _,?_⟩
  rw [pairMove,coh_refl]
  strings [S.amp]

variable {s t u} {a : IsoA X Y} {e : s.w.Iso t.w}

lemma trans (h : Renovate s t a e) {b f} (k : Renovate t u b f) :
    Renovate s u (a.trans b) (e.trans f) := by
  obtain ⟨m,p⟩ := h
  obtain ⟨n,q⟩ := k
  refine ⟨m.trans n,?_⟩
  rw [IsoA.trans_hom,Mor.seq_assoc,← q,← Mor.seq_assoc a.hom,← p]
  simp only [pairMove,coh_trans]
  strings [S.amp]

lemma symm (h : Renovate s t a e) : Renovate t s a.symm e.symm := by
  obtain ⟨m,p⟩ := h
  refine ⟨m.symm,?_⟩
  have : pairMove S e.symm m.symm = (pairMove S e m).symm := by
    simp only [pairMove,coh_symm]
    strings [S.amp]
  rw [this,IsoA.seq_hom_eq_iff,Mor.seq_assoc,IsoA.symm_inv,p,IsoA.symm_hom,IsoA.inv_hom_seq]

lemma pair (h : Renovate s t a e) {v : Sheet S W} {b f} (k : Renovate u v b f) :
    Renovate (s.tensor u) (t.tensor v) (a.tensor b) (e.pair f) := by
  obtain ⟨m,p⟩ := h
  obtain ⟨n,q⟩ := k
  refine ⟨m.tensor n,?_⟩
  simp only [Sheet.tensor]
  rw [IsoA.tensor_hom,← Mor.seq_assoc (_ ⊗ₐ _), tMap_seq_tMap, ← p,← q]
  simp only [Stage.join,tInterchange,pairMove,coh_pair]
  strings [S.amp]

end Renovate
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
