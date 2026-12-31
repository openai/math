module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bounds

/-!
# Ribbon families: background on normalized poses
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
@[expose] public section

open scoped Ac
variable {G : Ground} {A : Arena G} {c : Context G.Z} {ι : Type}
variable {k : Type} [Field k] {W : Wires A k} {X Y Z : W.C}

structure RayGrid (G : Ground) (c : Context G.Z) (ι : Type) where
  pose : ι → Fin c.n → G.Z
  covers (p) : ∃ i z, p = fun a => pose i a * z
  normal : ∃ l : c.Label, ∀ i, l.eval (pose i) = 1

namespace Wires.Denoms

def Ribbon (D : W.Denoms) (r : RayGrid G c ι) (f : ι → Mor X Y) : Prop :=
  ∃ a, D.Background c a ∧ ∀ i, a (r.pose i) = f i

variable {r : RayGrid G c ι} {D : W.Denoms} {f g : ι → Mor X Y}

namespace Ribbon

lemma congr (h : D.Ribbon r f) (he : ∀ i, f i = g i) : D.Ribbon r g :=
  (funext he) ▸ h

variable [W.Laws]

lemma unary (l : c.Label) {m : Mor X Y} (hm : W.score.Strict m) :
    D.Ribbon r (fun i => W.score.tr (l.eval (r.pose i)) m) :=
  ⟨_, Background.unary l hm, fun _ => rfl⟩

lemma const {m : Mor X Y} (hm : W.score.Strict m) : D.Ribbon r (fun _ => m) :=
  let ⟨l,hl⟩ := r.normal
  (unary (r := r) l hm).congr (fun i => by rw [hl,W.score.tr_one hm.rat])


variable [D.Laws] [G.LambdaRules] [A.Top]

lemma strict (h : D.Ribbon r f) (i) : W.score.Strict (f i) := by
  obtain ⟨a,ha,e⟩ := h
  rw [← e]
  exact ha.covariant.strict _

lemma add (h : D.Ribbon r f) (k : D.Ribbon r g) : D.Ribbon r (f+g) :=
  let ⟨_,ha,e⟩ := h
  let ⟨_,hb,t⟩ := k
  ⟨_,ha.add hb, fun i => congrArg₂ _ (e i) (t i)⟩

lemma seq {g : ι → Mor Y Z} (h : D.Ribbon r f) (k : D.Ribbon r g) :
    D.Ribbon r (fun i => f i ≫ₐ g i) :=
  let ⟨_,ha,e⟩ := h
  let ⟨_,hb,t⟩ := k
  ⟨_,ha.seq hb, fun i => congrArg₂ _ (e i) (t i)⟩

lemma wr (h : D.Ribbon r f) (Z) : D.Ribbon r (fun i => f i ▷ₐ Z) :=
  let ⟨_,ha,e⟩ := h
  ⟨_,ha.wr Z, fun i => congrArg (· ▷ₐ Z) (e i)⟩

lemma wl (h : D.Ribbon r f) (Z) : D.Ribbon r (fun i => Z ◁ₐ f i) :=
  let ⟨_,ha,e⟩ := h
  ⟨_,ha.wl Z, fun i => congrArg (Z ◁ₐ ·) (e i)⟩


lemma inverse {g : ι → Mor Y X} (h : D.Ribbon r f)
    (hl : ∀ i, f i ≫ₐ g i = aid _) (hr : ∀ i, g i ≫ₐ f i = aid _)
    (hg : ∀ i, W.score.Strict (g i)) : D.Ribbon r g := by
  have hf := h.strict
  obtain ⟨a,ha,e⟩ := h
  have he (p) : ∃ j, a p ≫ₐ j = aid _ ∧ j ≫ₐ a p = aid _ ∧ W.score.Strict j := by
    obtain ⟨i,z,rfl⟩ := r.covers p
    rw [ha.covariant.equivariant,e]
    refine ⟨_, ?_, ?_, (hg i).tr z⟩
    · rw [← W.seq.tr z (hf i).rat (hg i).rat,hl,W.score.tr_clear _ (W.clear_aid _)]
    · rw [← W.seq.tr z (hg i).rat (hf i).rat,hr,W.score.tr_clear _ (W.clear_aid _)]
  choose b l t s using he
  refine ⟨b,ha.inverse l t s,fun i => ?_⟩
  rw [← Mor.aid_seq (g i), ← t (r.pose i), Mor.seq_assoc, e, hl, Mor.seq_aid]

end Ribbon
end Wires.Denoms

end
end OAI.NumberTheory.Langlands.FundamentalCurve
