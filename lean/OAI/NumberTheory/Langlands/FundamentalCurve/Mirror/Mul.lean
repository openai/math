module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Block
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Curve
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! Tensoring curve seeds. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space

namespace Tape

open CategoryTheory.Langlands

variable {C : Ac} [Tensor C] [Abel C] {X Y A B : C} {ι α β : Type*}

/-- Closure under multiplying words from two tapes. -/
def multiplies (S : Tape ι X) (T : Tape ι Y) (U : Tape ι (X ⊗ₒ Y)) : Prop :=
  U.has fun i => S.val i ⊗ₐ T.val i

variable {S : Tape ι X} {T : Tape ι Y} {U : Tape ι (X ⊗ₒ Y)}

lemma multiplies.has (h : S.multiplies T U)
    {f : ι → Mor A X} {g : ι → Mor B Y} (hf : S.has f) (hg : T.has g) :
    U.has (fun i => f i ⊗ₐ g i) := by
  obtain ⟨a, rfl⟩ := hf.lift
  obtain ⟨b, rfl⟩ := hg.lift
  simp_rw [tMap_seq]
  exact Tape.has.comp h _

lemma Weave.multiplies {v : α → ι → Mor A X} {w : β → ι → Mor B Y}
    (hs : S.Weave v) (ht : T.Weave w)
    (h : ∀ a b, U.has (fun i => v a i ⊗ₐ w b i)) :
    S.multiplies T U := by
  obtain ⟨_, _, _, _, hs⟩ := hs.all
  obtain ⟨_, _, _, _, ht⟩ := ht.all
  simp only [Tape.multiplies, hs, ht, sum_tMap, tMap_sum, tMap_seq]
  refine has_sum (fun _ _ => has_sum (fun _ _ => ?_))
  exact (h _ _).comp _

end Tape

variable [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws]
variable {L : Type} [AddCommGroup L]

namespace Badge

lemma scroll_mul {a b : Badge L} {p : a.d ⊕ b.d → P} {x : L} {d e : ℤ} {u v : P}
    {f g : P → K0} (hf : f ∈ a.scroll x d u (p ∘ Sum.inl))
    (hg : g ∈ b.scroll x e v (p ∘ Sum.inr)) :
    f * g ∈ (a.tensor b).scroll x (d+e) (u+v) p := by
  rw [mem_scroll, tensor_q, tensor_tw, add_add_add_comm d e, add_add_add_comm u v]
  convert code_add_mul ((a.mem_scroll).mp hf) ((b.mem_scroll).mp hg) using 1
  funext s
  exact mul_mul_mul_comm ..

lemma track_mul {a b : Badge L} {r : a.d ⊕ b.d → DeckMod} {x : L} {d e : ℤ} {u v : P}
    {f g : P → K0} (hf : f ∈ (a.track x d u).code (r ∘ Sum.inl))
    (hg : g ∈ (b.track x e v).code (r ∘ Sum.inr)) :
    f * g ∈ ((a.tensor b).track x (d+e) (u+v)).code r := by
  obtain ⟨p, rfl⟩ := redV_onto r
  change f ∈ (a.track x d u).code (redV (p ∘ Sum.inl)) at hf
  change g ∈ (b.track x e v).code (redV (p ∘ Sum.inr)) at hg
  rw [track_at] at hf hg ⊢
  exact scroll_mul hf hg

end Badge

namespace Tile

variable {C : Ac} [Space C] [Tensor C] {X Y : C}
variable {a : Tile L X} {b : Tile L Y} {c : Tile L (X ⊗ₒ Y)}
variable {x : L} {d e : ℤ} {u v : P}

lemma Pair.act (h : a.Pair b c)
    (f : (a.badge.track x d u).Seed) (g : (b.badge.track x e v).Seed) :
    ∃ w : (c.badge.track x (d+e) (u+v)).Seed,
      ∀ s, c.act w s = a.act f s ⊗ₐ b.act g s := by
  obtain ⟨_, h, rfl⟩ := h
  refine ⟨fun r => ⟨_, Badge.track_mul (f _).property (g _).property⟩, fun s => ?_⟩
  exact h _ (fun r => (f r).val s) (fun r => (g r).val s)

lemma Pair.roll_multiplies [Abel C] (h : a.Pair b c) (x d u e v) :
    (a.roll x d u).multiplies (b.roll x e v) (c.roll x (d+e) (u+v)) := by
  refine a.weave.multiplies b.weave (fun f g => ?_)
  obtain ⟨w, hw⟩ := h.act f g
  simp_rw [← hw]
  exact c.weave.ok w



end Tile

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
