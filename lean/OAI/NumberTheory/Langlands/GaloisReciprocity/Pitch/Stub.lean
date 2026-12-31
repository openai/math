module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Geo

/-!
# Cheap proxies for physical slot cuts

Normalized rank error in the slot. After choosing width, one adds a
standard linear term in width to pass from surface fee to arithmetic cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

def formatCost (b : Box) : ℝ :=
  b.mass * b.band.lower * b.age * Real.log (2/b.band.len)

lemma formatCost_pos (b : Box) : 0 < formatCost b :=
  mul_pos (mul_pos (mul_pos b.mass_pos b.band.lower_pos) b.pos)
    (Real.log_pos ((one_lt_div b.band.len_pos).mpr
      (b.band.len_le.trans_lt (by norm_num [bandwidth]))))

def Geo.Stub (g : Geo) (b : Box) {A : Alphabet}
    (x : (g.F.slot (g.box .low b)).Cut A) (err C : ℝ) : Prop :=
  ∃ y, rdist x y ≤ err ∧ (g.F.fee _).bill y ≤ ↑(C * formatCost b)


namespace Geo.Stub

variable {g : Geo} {b : Box} {A B : Alphabet}
    {x y : (g.F.slot (g.box .low b)).Cut A} {ε δ C D : ℝ}

lemma mono (h : g.Stub b x ε C) (he : ε ≤ δ) (hc : C ≤ D) : g.Stub b x δ D :=
  h.imp fun _ q => ⟨q.1.trans he, q.2.trans (EReal.coe_le_coe
    (mul_le_mul_of_nonneg_right hc (formatCost_pos b).le))⟩

lemma near (h : g.Stub b y ε C) (he : rdist x y ≤ δ) : g.Stub b x (δ+ε) C :=
  h.imp fun _ q => ⟨(rdist_triangle ..).trans (add_le_add he q.1), q.2⟩

lemma push (h : g.Stub b x ε C) (f : Port A B) :
    g.Stub b ((g.F.slot _).push f x) ε C := by
  obtain ⟨y,he,hc⟩ := h
  refine ⟨(g.F.slot _).push f y, ?_, ?_⟩
  · rwa [Rack.rdist_push]
  · rwa [Fee.bill_push]

lemma combine (h : g.Stub b x ε C) (k : g.Stub b y δ D) :
    g.Stub b (x ⊔ y) (ε+δ) (C+D) ∧ g.Stub b (x ⊓ y) (ε+δ) (C+D) := by
  obtain ⟨u,e,c⟩ := h
  obtain ⟨v,f,d⟩ := k
  have q := (rdist_sup_add_rdist_inf ..).trans (add_le_add e f)
  have r := ((g.F.fee _).bill_submod ..).trans (add_le_add c d)
  rw [← EReal.coe_add, ← add_mul] at r

  exact ⟨⟨u ⊔ v, (le_add_of_nonneg_right (rdist_nonneg ..)).trans q,
     (le_add_of_nonneg_right (Fee.bill_nonneg ..)).trans r⟩,
    ⟨u ⊓ v, (le_add_of_nonneg_left (rdist_nonneg ..)).trans q,
     (le_add_of_nonneg_left (Fee.bill_nonneg ..)).trans r⟩⟩

lemma sup (h : g.Stub b x ε C) (k : g.Stub b y δ D) :
    g.Stub b (x ⊔ y) (ε+δ) (C+D) :=
  (h.combine k).1

lemma inf (h : g.Stub b x ε C) (k : g.Stub b y δ D) :
    g.Stub b (x ⊓ y) (ε+δ) (C+D) :=
  (h.combine k).2

lemma bot (g : Geo) (b : Box) (A : Alphabet) : g.Stub b (A := A) ⊥ 0 0 :=
  ⟨⊥, by simp, by simp⟩

end Geo.Stub
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
