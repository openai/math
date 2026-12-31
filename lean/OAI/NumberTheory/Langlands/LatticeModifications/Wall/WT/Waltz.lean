module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Session
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
A waltz on a precise pair of years.
This is a minimal session predicate to derive Swings.
-/

namespace WT
open AG Mint Lamp Ordnance Filter

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [Crossing R.p R.k R.n R.E]
  [ReelBase R] [ReelLegend R]

structure Waltz
    {S : Shape R} {r : S.Rattle} (z : r.Hot)
    (A : Ordnance S) (B : Ordnance r.dst)
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    (dA : Dial S σ) (dB : Dial r.dst τ)
    (E : A.Edition ρ) (g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ)) (f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    {a q r'} (l : Eon.Valid q r.dst a) (h : Eon.Valid r' S a)
    {Y} (Q : Post A ρ Unit Y)
    (p : Y.Roof (l.node z.i Unit)) (u : Y.Roof (h.node z.i Unit)) : Prop where
  valid : Q.Valid E.chart
  left : Post.Door B (homePost (B.usingLabels A.D) dB l z.i Unit)
    Q (r.swingChord A B f) 0 p
  right : Post.Door A (homePost A dA h z.i Unit) Q (.plain A g) 0 u
  compare (j : ℕ) (e : (S.profile z.i).Aux → ℕ) x :
    Q.Tunes E.chart j (p.pull (l.legend z.i e x))
      (u.pull (h.legend z.i e (bounded.act z.swingCorr x))) .wall

variable (R)

def Ballroom (k : Kollege) :=
  ∀
    {S : Shape R} {r : S.Rattle} (z : r.Hot)
    (A : Ordnance S) (B : Ordnance r.dst)
    {h : r.Hdr A} (_ : k.accept r A h)
    (_ : A.WTReady) (_ : (B.usingLabels A.D).WTReady)
    (_ : r.Match A (B.usingLabels A.D)) (_ : r.Exact A.N)
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {dA : Dial S σ} {dB : Dial r.dst τ}
    (_ : dA.Valid) (_ : dB.Valid)
    {E : A.Edition ρ} {g f} (_ : h.Meets dA dB E g f)
    {a} (q : Years r.dst a B.floor),
    ∀ᶠ n in atTop, ∀ r' : Years S a A.floor,
    r'.val.t = q.val.t → r'.val.m = q.val.m → r'.val.l = n →
    ∃ Y, ∃ Q : Post.{1} A ρ Unit Y, ∃ p u,
      Waltz z A B dA dB E g f q.2.1 r'.2.1 Q p u

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
