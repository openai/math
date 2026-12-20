/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Swell

public import OAI.NumberTheory.RankCircuits.Por.Oath
public import OAI.NumberTheory.RankCircuits.NSA.Whisk

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

open Filter
open scoped Whisk

namespace Oath
variable (o : Oath F) {p : Nat.Primes}

@[trop_unfold] def stretch (q x y : ℝˢ) := 0 < x ∧ x ≼ₐ[q] y ∧ y ≼ₐ[q] x

def Eligible (z : Archive) (r : Grove) (q ξ : ℝˢ) (i : ℤ) (w h x : ℝˢ) (a : Slot) :=
  (stretch q r.a 1 ∧ r.a < r.b ∧ r.b ≤ 2*r.a) ∧ stretch q r.ell ξ ∧
    stretch q w 1 ∧ stretch q h 1 ∧ x ≼ₐ[q] 1 ∧
    (a.a = r.a*r.p.num^i ∧ a.b = r.b*r.p.num^i ∧ stretch q a.t 1) ∧
    (r.pane w h).Fits z.main a

/-- One of two readings crosses the threshold. -/
def Ask (F : Cab z) (p : Nat.Primes) (i : ℤ) (ω q : ℝˢ) :=
  ∀ α β w h x a c,
    let r : Grove := ⟨p,α,β⟩
    Eligible z r q 1 i w h x a →
      c ≼ₐ[q] 1 →
      (c ≤ₐ[q] (pointer F (r.pane w h) a x).val ∨
        ∃ j, let s := play r j; s.ell = r.ell ∧ ω⁻¹ ≤ s.a ∧ s.a ≤ ω ∧ s.t = s.a*s.ell ∧
          (probe F (r.pane w h) s x).val ≤ₐ[q] c)


lemma ask_whisk (i : ℤ) (ω : ℝˢ) (k : Ask F p i ω 2) :
    ∀ᶠ q in Swell, Ask F p i ω q := by
  have : ⊥ < z.main.G := by trop
  dsimp only [Ask,play,Eligible,stretch,Grove.ell,Grove.pane,Grove.p]
  iterate 6 apply swPair
  apply swIntro
  intro f
  whisk
  exact fun i => k _ _ _ _ _ _ _

include o in
lemma ask (hp : p ∉ z.E.bad) (i : ℤ) {ω : ℝˢ} (pω : 0 < ω) (hi : 1 ≺ ω) :
    ∀ᶠ q in Swell, Ask F p i ω q := by
  apply ask_whisk
  rintro α β w h x a c r₀ ⟨zone,ell,W,H,l,ha,f⟩ k
  have S : Stage F 1 1 ⟨p,α,β⟩ := ⟨⟨by trop only,by trop only⟩,o.bright,hp,zone,ell⟩
  exact o.large S W H l k pω hi ha f


def lower (x : ℝˢ) := 2*x^2 - 4*|x|^3

/-- Pointer lower bound. -/
def Reads (F : Cab z) (p : Nat.Primes) (i : ℤ) (ξ q : ℝˢ) :=
  ∀ α β w h x a,
    let r : Grove := ⟨p,α,β⟩
    Eligible z r q ξ i w h x a →
      lower x ≤ₐ[q] (pointer F (r.pane w h) a x).val

lemma reads_whisk {i} (k : Reads F p i ξ 2) :
    ∀ᶠ ε in Slow, Reads F p i ξ ε⁻¹ := by
  apply via_swell
  simp only [inv_inv]
  have : ⊥ < z.main.G := by trop
  dsimp only [Reads,lower,Eligible,stretch,Grove.ell,Grove.pane,Grove.p]
  iterate 5 apply swPair
  apply swIntro
  intro f
  whisk
  exact fun i => k _ _ _ _ _ _

omit [PlaceAPI] in
lemma Eligible.stretch {i w h x a} (e : Eligible z r 2 ξ i w h x a) (tiny : ξ ≺ 1) :
    Eligible z r ξ⁻¹ 1 i w h x a := by
  rcases e with ⟨⟨A,b,d⟩,L,W,H,l,⟨m,n,T⟩,f⟩
  exact ⟨⟨by trop only [A],b,d⟩,by trop only [L,tiny],by trop only [W],by trop only [H],
    by trop only [l],⟨m,n,by trop only [T]⟩,f⟩
