module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Eligible
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tests

/-! Alternate induction on binary expressions, with no amplifier. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open CategoryTheory.Langlands

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}

/-- Expressions without amplification. -/
inductive Flat (D : W.Denoms) : {X Y : W.C} → (G.Z → G.Z → Mor X Y) → Prop
  | left {X Y : W.C} {a : Mor X Y} (ha : W.Strict a) :
      Flat D (fun x _ => W.tr x a)
  | right {X Y : W.C} {a : Mor X Y} (ha : W.Strict a) :
      Flat D (fun _ y => W.tr y a)
  | add {X Y : W.C} {f g : G.Z → G.Z → Mor X Y}
      (hf : Flat D f) (hg : Flat D g) : Flat D (f + g)
  | seq {X Y T : W.C} {f : G.Z → G.Z → Mor X Y} {g : G.Z → G.Z → Mor Y T}
      (hf : Flat D f) (hg : Flat D g) : Flat D (fun x y => f x y ≫ₐ g x y)
  | inverse {X Y : W.C} {f : G.Z → G.Z → Mor X Y} {g : G.Z → G.Z → Mor Y X}
      (hf : Flat D f) (hl : ∀ x y, f x y ≫ₐ g x y = aid _)
      (hr : ∀ x y, g x y ≫ₐ f x y = aid _) (hg : ∀ x y, W.Strict (g x y)) :
      Flat D g
  | limit {X Y : W.C} {g : G.Z → G.Z → Mor X Y} (f : ℕ → G.Z → G.Z → Mor X Y)
      (hf : ∀ n, Flat D (f n))
      (h : W.score.UnifRank (fun i => Function.uncurry (f i)) (Function.uncurry g))
      (hg : ∀ x y, W.Strict (g x y)) :
      Flat D g
  | divide {X Y T : W.C} {f : G.Z → G.Z → Mor X T} {d : G.Z → G.Z → Mor Y T}
      {U F : Pattern G.Z} {q : G.Z → G.Z → Mor X Y}
      (hf : Flat D f) (hd : Flat D d)
      (hU : D.Has U d)
      (hF : U.Envelope F)
      (ht : G.Tests W.score.nu F f)
      (hq : Quotient U d f q) :
      Flat D q

variable {D : W.Denoms} {X Y : W.C} {f g : G.Z → G.Z → Mor X Y}

theorem Flat.expr (h : D.Flat f) : D.Expr f := by
  induction h with
  | left h => exact .left h
  | right h => exact .right h
  | add _ _ a b => exact a.add b
  | seq _ _ a b => exact a.seq b
  | inverse _ l r h a => exact a.inverse l r h
  | limit _ _ h s a => exact .limit _ a h s
  | divide _ _ d f t q a b => exact a.divide b d f t q

theorem Flat.congr (h : D.Flat f) (e : ∀ x y, f x y = g x y) : D.Flat g :=
  funext (fun x => funext (e x)) ▸ h

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]

theorem Flat.eligible (h : D.Flat f) : W.score.Eligible f := h.expr.eligible

theorem Flat.amp (h : D.Flat f) (V) (p : 0 < W.size V) :
    D.Flat (fun x y => f x y ▷ₐ V) := by
  induction h with
  | left h =>
    exact (left ((W.whisker V p).strict h)).congr (fun _ _ => (W.whisker V p).tr _ h.rat)
  | right h =>
    exact (right ((W.whisker V p).strict h)).congr (fun _ _ => (W.whisker V p).tr _ h.rat)
  | add _ _ a b => exact (a.add b).congr (fun _ _ => (add_tMap ..).symm)
  | seq _ _ a b => exact (a.seq b).congr (fun _ _ => (wr_seq ..).symm)
  | inverse _ l r h a =>
    exact a.inverse (by simp [← wr_seq, l]) (by simp [← wr_seq, r])
      (fun _ _ => (W.whisker V p).strict (h _ _))
  | limit _ _ h s a =>
    exact .limit _ a ((W.embeds_wr _ p).unifRank.mpr h)
      (fun _ _ => (W.whisker _ p).strict (s _ _))
  | divide h _ d f t q a b =>
    exact a.divide b (D.amp d _ p) f
      (((W.embeds_wr V p).tests (fun _ _ => (h.eligible.strict _ _).rat)).mpr t)
      ⟨fun _ _ => by rw [← wr_seq, q.seq], fun _ _ k => by rw [q.zero _ _ k, zero_tMap]⟩

theorem Expr.flat (h : D.Expr f) : D.Flat f := by
  induction h with
  | left h => exact .left h
  | right h => exact .right h
  | add _ _ a b => exact a.add b
  | seq _ _ a b => exact a.seq b
  | amp _ V p a => exact a.amp V p
  | inverse _ l r h a => exact a.inverse l r h
  | limit _ _ h s a => exact .limit _ a h s
  | divide _ _ d f t q a b => exact a.divide b d f t q

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
