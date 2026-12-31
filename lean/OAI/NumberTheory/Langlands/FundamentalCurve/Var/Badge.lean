module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.BadgeMatrix
public import OAI.NumberTheory.Langlands.TensorInsert
public import OAI.NumberTheory.Langlands.TensorPP.OfCategory

/-!
# Badges

Pair calibration. The underlying scene can be marked by a badge at
any anchor position. Badges on **distinct** positions overlay by
meet-of-cylinders. They come with a passive crossover, an extra condition
on the two payouts. We want mixed-volume rank formulae when
crossovers constitute a partial matching of displayed badges.

* `Badge.overlay` is the formula itself.
* `Badge.Sound` the contract, also naturality of the solo mark under
  machine isomorphisms, split product and extra pins. There is an
  intersection law for extra pins not touching the marked anchor.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Tensor N] [Abel N]

structure Badge (P : Palette N) where
  coin : N
  solo : (m : Machine P) → m.A.pos → Sb (m.amb ⊗ₒ coin)
  stitch : Sb (coin ⊗ₒ coin)
  extra : ℝ
  /-- Multiplier (normalizes coin to length 1). -/
  scale : ℝ

/-- Reorder send B(U)⊗X⊗Y to B(V)⊗Y⊗X. -/
def leanRight {A X Y B : N} (e : IsoA (A ⊗ₒ Y) B) :
    IsoA ((A ⊗ₒ X) ⊗ₒ Y) (B ⊗ₒ X) :=
  (tAssoc ..).trans <| ((IsoA.refl A).tensor (tBraid X Y)).trans <|
    (tAssoc ..).symm.trans <| e.tensor (.refl _)

namespace Badge

open CategoryTheory.Langlands

variable {P : Palette N} (B : Badge P) (S : Scene P)

variable [TensorExact N]

/-- TensorPP insertion. -/
def place {α : Type} {x y : Ctx α} (e : x.Emb y) (F : α → N)
    (u : Sb (x.eval F)) : Sb (y.eval F) :=
  (TensorPP.ofCategory N).insert e F u

open Classical in
/-- Meet of marked conditions together with wiring equations, inside scene relation. -/
def overlay (m : Machine P) (w : Shape) (f : w.pos ↪ m.A.pos) (σ : Equiv.Perm w.pos) :
    Sb (m.amb ⊗ₒ w.pow B.coin) :=
  let cells : Ctx N := ⟨w, fun _ => B.coin⟩
  let single (i) := (Ctx.Emb.refl (.leaf m.amb)).pair (Ctx.Emb.leaf cells i)
  let join (i) (h : i ≠ σ i) :=
    ((Ctx.Emb.leaf cells i).join (Ctx.Emb.leaf cells (σ i)) (fun _ _ => h)).trans
      (.inr (.leaf m.amb) cells)
  (S.rel m).tensor ⊤ ⊓
    Finset.univ.inf fun i =>
      place (single i) (fun o => o) (B.solo m (f i)) ⊓
        if h : i ≠ σ i then place (join i h) (fun o => o) B.stitch else ⊤

variable [Measured N]

/-- Stripe. -/
def stripe (x y : Sb B.coin) : Sb (B.coin ⊗ₒ B.coin) :=
  x.tensor ⊤ ⊔ (⊤ : Sb B.coin).tensor y

variable {M : ModeAlg}

structure Sound (L : Meter M P) : Prop where
  one : len N B.coin = 1
  pos : 0 < B.scale
  sub (m : Machine P) (i) : B.solo m i ≤ (S.rel m).tensor ⊤
  iso {m n : Machine P} (e : m.Iso n) (i) :
    (e.coh.hom ▷ₐ B.coin).push (B.solo m i) = B.solo n (e.a i)
  pair (m n : Machine P) (i) :
    (leanRight (m.onPair n)).hom.push ((B.solo m i).tensor (S.rel n)) =
    B.solo (m.pair n) (Sum.inl i)
  le (m : Machine P) (c : Loom P m.A) (i) :
    B.solo (m.take c) i ≤
      (leanRight (m.onTake c)).hom.push ((B.solo m i).tensor ⊤)
  meet (m : Machine P) (c : Loom P m.A) (i) :
    (∀ j t, (c.lab j).hook t ≠ i) →
    B.solo (m.take c) i = (S.rel (m.take c)).tensor ⊤ ⊓
      (leanRight (m.onTake c)).hom.push ((B.solo m i).tensor ⊤)
  approx (ε : ℝ) (h : 0 < ε) :
    ∃ (n : ℕ) (x y : Fin n → Sb B.coin),
      dist B.stitch (Finset.univ.inf fun i => B.stripe (x i) (y i)) < ε
  rank (m : Machine P) (w : Shape) (f : w.pos ↪ m.A.pos) (σ : Equiv.Perm w.pos)
      (hσ : Function.Involutive σ) :
    rk (B.overlay S m w f σ) =
      L.bonuses m.pins * B.scale ^ Fintype.card w.pos *
        L.V.mix M.a (Sum.elim (L.flags m) (fun _ => false))
          (M.strip (L.badgeSheet m f σ B.extra))

end Badge
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

