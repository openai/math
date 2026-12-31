module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Coupon

/-!
# Coupon trading
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
variable {X Y Z : L.Spool} {f : X.End →ₐ[B.k] Y.End}

@[expose] public section

namespace Later

lemma trans {g : Y.End →ₐ[B.k] Z.End} (hf : Later f) (hg : Later g) : Later (g.comp f) := by
  induction hg with
  | id => exact hf
  | wr _ hz ih => exact ih.wr hz
  | wl _ hz ih => exact ih.wl hz

lemma pos (hf : Later f) (hx : X.Pos) : Y.Pos := by
  induction hf with
  | id => exact hx
  | wr _ hz ih => exact ih.tensor hz
  | wl _ hz ih => exact hz.tensor ih

lemma wr1 (X : L.Spool) (hy : Y.Pos) : Later (X.wr Y) := (Later.id X).wr hy

lemma wl1 (Y : L.Spool) (hx : X.Pos) : Later (X.wl Y) := (Later.id Y).wl hx

end Later

lemma onOp_comp {R : Type} [Ring R] [Algebra B.k R] (g : Y.End →ₐ[B.k] R) (x : Op ι X) :
    onOp (g.comp f) x = onOp g (onOp f x) := rfl

namespace Market

variable {R P : Type} [Ring R] [Algebra B.k R] {m : Market L ι R P} {x : Op ι X} {p : P}

lemma Lower.trade (h : m.Lower x p) : m.Trade x p :=
  h (Later.id X)

lemma Lower.later (h : m.Lower x p) (hf : Later f) : m.Lower (onOp f x) p := by
  intro Z g hg
  rw [← onOp_comp]
  exact h (hf.trans hg)

variable [AddCommMonoid P] [LE P] (hm : m.Valid)

include hm


lemma Valid.cash (hf : Later f) (hx : x ∈ m.cash X) : onOp f x ∈ m.cash Y := by
  induction hf with
  | id => exact hx
  | wr _ _ ih => rw [onOp_comp]; exact hm.cashWr _ _ ih
  | wl _ _ ih => rw [onOp_comp]; exact hm.cashWl _ _ ih

lemma Valid.placed (hf : Later f) {g : Y.End →ₐ[B.k] R} (hg : g ∈ m.placed Y) :
    g.comp f ∈ m.placed X := by
  induction hf with
  | id => exact hg
  | wr _ hz ih => exact ih (hm.placedWr hz hg)
  | wl _ hz ih => exact ih (hm.placedWl hz hg)

lemma Lower.mono (h : m.Lower x p) {q} (hq : q ≤ p) : m.Lower x q := by
  intro Y f hf
  obtain ⟨Z,g,v,hg,⟨I,h₁,h₂,h₃,h₄,h₅⟩,he⟩ := h hf
  exact ⟨Z,g,v,hg,⟨I,h₁,h₂,h₃,h₄,fun _ hp hi => hm.mono (h₅ _ hp hi) hq⟩,he⟩

lemma Valid.trade_cash (hx : x ∈ m.cash X) : m.Trade x 0 := by
  refine ⟨X, _, 1, Later.id X, ⟨∅, Set.empty_subset _, by simp, by simp, ?_, ?_⟩, ?_⟩
  · exact fun _ _ => ⟨by simp, Commute.one_right _⟩
  · intro f _ _
    simpa using hm.one
  · rw [Units.val_one, mul_one]
    exact hx

lemma Valid.lower_cash (hx : x ∈ m.cash X) : m.Lower x 0 :=
  fun _ _ hf => hm.trade_cash (hm.cash hf hx)

lemma Voucher.join {s : Set (Op ι X)} {u : (Op ι X)ˣ} {v : (Op ι Y)ˣ} {q}
    (h : m.Voucher s u p) (hf : Later f)
    (k : m.Voucher (Set.range (onOp f)) v q) :
    m.Voucher (onOp f '' s) (Units.map (onOp f).toMonoidHom u * v) (p+q) := by
  obtain ⟨I, hI, hII, hIu, hs, hd⟩ := h
  obtain ⟨J, hJ, hJJ, hJv, hr, hd'⟩ := k
  have h₁ i := (hr (onOp f i) ⟨i,rfl⟩).1
  have h₂ i := (hr (onOp f i) ⟨i,rfl⟩).2
  refine ⟨onOp f '' I ∪ J, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨i,hi,rfl⟩|j)
    · exact hm.cash hf (hI hi)
    · exact hJ j
  · rintro _ (⟨i,hi,rfl⟩|hi) _ (⟨j,hj,rfl⟩|hj)
    · exact (hII _ hi _ hj).map _
    · exact h₁ _ _ hj
    · exact (h₁ _ _ hi).symm
    · exact hJJ _ hi _ hj
  · rintro _ (⟨i,hi,rfl⟩|hi)
    · exact ((hIu _ hi).map (onOp f)).mul_right (h₂ _)
    · exact (h₁ _ _ hi).symm.mul_right (hJv _ hi)
  · rintro _ ⟨i,hi,rfl⟩
    refine ⟨?_, ((hs _ hi).2.map (onOp f)).mul_right (h₂ _)⟩
    rintro _ (⟨j,hj,rfl⟩|hj)
    · exact ((hs _ hi).1 _ hj).map _
    · exact h₁ _ _ hj
  · intro g hg he
    rw [add_comm, mul_inv_rev, Units.val_mul, map_mul]
    exact hm.mul (hd' _ hg (fun _ hj => he (Or.inr hj))) (hd (g.comp f) (hm.placed hf hg)
      (fun _ hi => he (Or.inl ⟨_,hi,rfl⟩)))

omit hm [AddCommMonoid P] [LE P] in
lemma Voucher.comm {s : Set (Op ι X)} {u : (Op ι X)ˣ} (h : m.Voucher s u p) (hx : x ∈ s) :
    Commute x u.val := by
  obtain ⟨_,_,_,_,hs,_⟩ := h
  exact (hs _ hx).2

lemma Trade.mul (h : m.Trade x p) {y q} (k : m.Lower y q) : m.Trade (x*y) (p+q) := by
  obtain ⟨Y, f, u, hf, hu, hx⟩ := h
  obtain ⟨Z, g, v, hg, hv, hy⟩ := k hf
  refine ⟨Z, g.comp f, Units.map (onOp g).toMonoidHom u * v, hf.trans hg, ?_, ?_⟩
  · have : Set.range (onOp (ι := ι) (g.comp f)) = onOp g '' Set.range (onOp f) :=
      Set.range_comp (onOp g) (onOp f)
    rw [this]
    exact hu.join hm hg hv
  · have hc := (hu.comm (x := onOp f y) ⟨_,rfl⟩).map (onOp g)
    change onOp (g.comp f) (x*y) * (onOp g u.val * v.val) ∈ _
    rw [map_mul, onOp_comp, onOp_comp, ← mul_assoc, mul_assoc
      (onOp g (onOp f x)) _ (onOp g u.val), hc.eq, ← mul_assoc _ (onOp g u.val), mul_assoc,
      ← map_mul]
    exact (m.cash Z).mul_mem (hm.cash hg hx) hy

lemma Lower.mul (h : m.Lower x p) {y q} (k : m.Lower y q) : m.Lower (x*y) (p+q) := by
  intro Y f hf
  rw [map_mul]
  exact (h hf).mul hm (k.later hf)

end Market
end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
