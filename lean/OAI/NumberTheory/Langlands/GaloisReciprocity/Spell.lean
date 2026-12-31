module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Paint

/-!
# Station interpretation and warmup guarantee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet

variable {t : Terrain} {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- Interpretation of glyph names in a desk. -/
structure Spell (σ : Roster) (D : Desk t) where
  v {a} : σ.V a → D.F.pred a
  s {a} : σ.S a → D.S.pred a
  h {a} : σ.H a → D.H.pred a
  sv {a} (x : σ.S a) : v (σ.sv x) = D.sf (s x)
  hs {a} (x : σ.H a) : s (σ.hs x) = D.hs (h x)

namespace Spell

variable {σ : Roster} {D : Desk t} (d : Spell σ D)

def pitched (p : t.good) {a} (x : σ.Local a) : (D.wheel p).pred a :=
  D.read p x.1 (d.s x.2)

def gen {a} (e : PPTerm σ.V a) : D.F.pred a := e.eval d.v

def joint (p : t.good) {a} (e : PPTerm σ.Local a) : (D.wheel p).pred a :=
  e.eval (d.pitched p)

/-- Guarantee on the interpretation of warmup. In rank units normalized
by slot rank, or slot-window length respectively: affine inequalities in
term-rank diagrams at the base width pass to the station.
Thus in particular, term identities pass too.

Switches: a splitting identity gives a switch provided complementarity
holds in the output. -/
structure Records {T : ETape P L} (g : Paint σ t T) (z : Zone) : Prop where
  generic {I : Type} (s : Finset I) (f : I → ℝ) {a : I → Mat}
    (e : ∀ i, PPTerm σ.V (a i)) (c : ℝ)
    (h : ∀ B : t.Frame L, B.val.band.len = t.L →
      ∑ i ∈ s, f i * rk (g.gen B (z.atWidth B) (e i)) ≤ c * (T.mult * B.val.mass)) :
    ∑ i ∈ s, f i * rk (d.gen (e i)) ≤ c
  pitched (p : t.good) {I : Type} (s : Finset I) (f : I → ℝ) {a : I → Mat}
    (e : ∀ i, PPTerm σ.Local (a i)) (c : ℝ)
    (h : ∀ B : t.Frame L, B.val.band.len = t.L → ∀ l r, l < r →
      ∑ i ∈ s, f i * (P.place p).len (g.joint B (z.atWidth B) p l r (e i)).obj ≤
        c * ((r-l) * (T.mult * B.val.mass))) :
    ∑ i ∈ s, f i * rk (d.joint p (e i)) ≤ c
  split (p i u v x) : g.Split z p i u v x →
    IsCompl (d.s u) (d.s v) → D.Switch p i (d.s u) (d.s v) (d.v x)

end Spell

end OAI.NumberTheory.Langlands.GaloisReciprocity
