module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Lag
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Merge
public import OAI.NumberTheory.EllipticRank.Low.Curtain

/-!
# Cooling mesh row prices

As OAI.NumberTheory.EllipticRank.Low.Cast for MM. We transfer the whole finite tuple
using portal products. Its high kernel is in compiling budget up to a
standard overrun by merging single-column relations, so pay with lag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Square Square.SaleRow

namespace Portal
variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y : C.Obj} {x y : D.Obj} {t : Tune G L}

def bank (a : Portal t X x) : ∀ n, Portal t (tuple n X) (tuple n x)
  | 0 => a
  | n+1 => a.prod (bank a n)

theorem bank_stripe {a : Portal t X x} {b : Portal t Y y} {n}
    {F : Fin (n+1) → (X ⟶ₕ Y)} {f : Fin (n+1) → (x ⟶ₕ y)}
    (h : ∀ i, a.Maps b (F i) (f i)) :
    (a.bank n).Maps b (stripe F) (stripe f) := by
  induction n with
  | zero => exact h 0
  | succ _ ih => exact (h 0).copair (ih (fun i => h i.succ))

end Portal

namespace Booth

/-- Portal between bands coming from the lamp. -/
inductive Shines (b : Booth) :
    {X : b.Q.C.Obj} → {x : b.C.Obj} → Portal b.tune X x → Prop
  | mk {w : b.W} {X : Band b.Q.C (Cable.core w)} {x : Band b.C w}
      (i : b.pale.Lit X x) : Shines b i.gate

variable {b : Booth} {X Y : b.Q.C.Obj} {x y : b.C.Obj}
  {p : Portal b.tune X x} {q : Portal b.tune Y y}

theorem Shines.prod (h : b.Shines p) (k : b.Shines q) : b.Shines (p.prod q) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := k
  exact (i.gate_prod j).symm ▸ Shines.mk (i.prod j)

theorem Shines.bank (h : b.Shines p) : (n : ℕ) → b.Shines (p.bank n)
  | 0 => h
  | n+1 => h.prod (h.bank n)

theorem Shines.beat (h : b.Shines p) {S : X.Sub} {s : x.Sub}
    (hs : p.Matches S s) {n} (k : b.soon n S.zone) :
    (b.gauge.ht s.zone).val ≤ₐ[b.L.v] (b.Q.ht S.zone / b.s.unit).val := by
  obtain ⟨i⟩ := h
  exact b.beat_soon k (i.test.mp hs)

end Booth

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)
variable {n : ℕ}

theorem shines (x) : a.b.Shines (a.performance.V x) :=
  .mk (a.pale x)

theorem mm_soon (s x y A) : a.b.soon 0 (z.MM s x y A) := by
  rw [Booth.soon,Nat.cast_zero,mul_zero,add_zero]
  exact a.funds.mm s x y A

theorem mmn_soon (s x y) (A : Fin (n+1) → z.branch) (hy : (z.ev s y).Surjective) :
    a.b.soon n (z.MMN s x y A) := by
  induction n with
  | zero =>
    rw [z.MMN_zero A]
    exact a.mm_soon ..
  | succ _ ih =>
    rw [z.MMN_succ hy A]
    exact a.b.soon_image_prod (a.mm_soon ..) (ih _) _

theorem ht_MMN (s x y) (A : Fin (n+1) → z.branch) (hy : (z.ev s y).Surjective) :
    (a.kit.out.height (a.kit.out.MMN s x y A)).val ≤ₐ[r.L.v]
      (z.height (z.MMN s x y A) / z.unit).val := by
  have p : (((a.performance.V x).bank n).prod (a.performance.V y)).Maps
      (a.performance.V s.mu) (z.rowN s x y A) (a.kit.out.rowN s x y A) := by
    unfold Plates.rowN
    refine (Portal.bank_stripe ?_).copair (a.performance.ev s y)
    exact fun i => ((a.performance.br s (A i)).comp (a.performance.ev s x)).neg
  exact (((a.shines x).bank n).prod (a.shines y)).beat p.ker (a.mmn_soon _ _ _ _ hy)

open ScaleSeq

theorem meshSaleN (q : QuoteSheet) (quoted : z.Quoted q) (h : MeshSaleN z n q)
    (e : r.L = SlackS 600000000) :
    MeshSaleN a.win.b.out n q := by
  let := a.pages
  intro j c hx hy A hA
  rw [a.win.render.one,div_one]
  change (a.kit.out.height (a.kit.out.MMN c.s c.x c.y A)).val ≤ₐ[Slack 600000000] z.limit c
  have H := h j hx hy A hA
  change z.Wide c.y at hy
  have hs : z.Live c.s := (quoted j).1
  have K := a.ht_MMN c.s c.x c.y A (z.ev_surj hs hy.width (by trop))
  rw [e] at K
  subst c
  trop only [K,H,SlackS_cmp 600000000]

end Ask
end OAI.NumberTheory.EllipticRank.Low
