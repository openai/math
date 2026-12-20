/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Stencil
public import OAI.NumberTheory.RankCircuits.Echo.Exposure
public import OAI.NumberTheory.RankCircuits.SQ.ND
public import OAI.NumberTheory.RankCircuits.Weave.Arcs

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Prism

open HX.Obj
open Aperture

variable {z : Station}

/-! Pair geometry. -/

@[internal] def Dilates (u v : Slot) (P : ℝˢ) :=
  v.a = P*u.a ∧ v.b = P*u.b ∧ v.t = P*u.t

/-- L,H slot sides are related by a nonnegative-exponent prime power. -/
def Bond (p : HPrime) (L H : Slot) :=
  ∃ k : ℤˢ, let P := p.num ^ k; 1 ≤ P ∧ Dilates L H P

/-- r is the target arc mesh (log units). -/
def Cell (r : ℝˢ) (L H u v : Slot) :=
  u.RadSub L ∧ v.RadSub H ∧ r ≤ u.ell ∧ u.ell ≤ 2*r ∧ Dilates u v (H.a / L.a)

/-- Cell aperture: low side sector, width w, depth just fitting. -/
def aperture (p : HPrime) (w : ℝˢ) (u : Slot) : Aperture :=
  ⟨p,u.a,u.b,w,(u.t*p.log - w)/u.b⟩

@[legal] theorem legal_cell : Legal Cell := by unfold Cell; legal
@[legal] theorem legal_aperture : Legal aperture := by unfold aperture; legal


/-- Slot data for diagnostics. -/
structure Side (z : Station) where
  s : Slot
  d : ℝˢ
  y : (z.X s).Flag
  L : (z.X s).Flag


abbrev Side.ρ (e : Side z) := z.G.res e.d


abbrev Side.base (e : Side z) (u : Slot) := z.arcFlags e.s u e.y
abbrev Side.vote (e : Side z) (u : Slot) := z.arcFlags e.s u e.L
abbrev Side.shot (e : Side z) (r : Aperture) (u : Slot) :=
  r.φ z u (e.base u)
abbrev Side.castVote (e : Side z) (r : Aperture) (u : Slot) :=
  r.φ z u (e.vote u)

@[legal] theorem Side.legal_base (e : Side z) : Legal e.base := by unfold base; legal
@[legal] theorem Side.legal_vote (e : Side z) : Legal e.vote := by unfold vote; legal
@[legal] theorem Side.legal_shot (e : Side z) : Legal e.shot := by unfold shot; legal
@[legal] theorem Side.legal_castVote (e : Side z) : Legal e.castVote := by unfold castVote; legal

/-! ## One-cell tests

`q` is through-scale. Initially 2; whisked later. Normalizations use `ε`, a hyperreal positive infinitesimal.
Side `e` is centered at y with radius d and literal vote L. Votes and
bases in tests refer to slot restrictions via canonical `arcFlags`.

Chamber-level flag C is a comparator. Y is the common aperture base (by
default the low-side shot). -/


/-- Side test: trace on cell, trace on chamber, width-radius
overrun of projected vote, comparator tails (both), comparator power. -/
def Side.Test (e : Side z) (q ε : ℝˢ) (r : Aperture) (u : Slot) (Y C : (r.chamber z).Flag) :=
  (((e.vote u).ntr - (e.base u).ntr) / z.G.res ε).val =ₐ[q] 0 ∧
  ((C.ntr - Y.ntr) / z.G.res ε).val =ₐ[q] 0 ∧
  ((e.castVote r u).nowe C 0 / z.G.res ε).val ≤ₐ[q] (e.d/ε) * (r.w / (u.t*r.p.log)) ∧
  (Y.ntail C (-e.ρ) / z.G.res ε).val =ₐ[q] 0 ∧
  (C.ntail Y (-e.ρ) / z.G.res ε).val =ₐ[q] 0 ∧
  (((e.base u).nd (e.vote u) ^ 2 - Y.nd C ^ 2) / (z.G.res ε)^2).val ≤ₐ[q] 0

/-- Segment ratio for barycenter, inverse radii weights. -/
def mix (l h : Side z) := l.d / (l.d + h.d)

/-- Gap in CAT(0), using normalized squared distances. -/
def gap {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
    (Y A B : V.Flag) (t : ℝˢ) : G.R :=
  (1-G.res t) * Y.nd A ^ 2 + G.res t * Y.nd B ^ 2 -
    G.res t * (1-G.res t) * A.nd B ^ 2 - Y.nd (A.seg B t) ^ 2


/-- Duo tests, at common center Y. P=depth-direction mark; A,B=
comparators on sides. -/
def Tests (l h : Side z) (q ε η : ℝˢ) (r : Aperture) (u v : Slot)
    (Y A B P : (r.chamber z).Flag) :=
  l.Test q ε r u Y A ∧ h.Test q ε r v Y B ∧
  (gap Y A B (mix l h) / (z.G.res ε)^2).val =ₐ[q] 0 ∧
  ((A.seg B (mix l h)).nd (Y + P) / z.G.res ε).val ≤ₐ[q] η * min l.d h.d / ε

/-- P a suffix flag, raw cuts given by vertical plays, trace zero through m. -/
def Suffix (m : Scale) (r : Aperture) (P : (r.chamber z).Flag) :=
  P.Fits m ∧ m.Tiny P.ntr.val ∧ ∀ t, ∃ a, P.cut t = (r.chamber z).rollIm a

/-- Legal families across cells. A=low comparator, B=high comparator,
P=suffix flag with ntr zero through m. Y fixed as low-side shot. -/
structure Reel (z : Station) (p : HPrime) where
  A : ∀ w (u _v : Slot), ((aperture p w u).chamber z).Flag
  B : ∀ w (u _v : Slot), ((aperture p w u).chamber z).Flag
  P : ∀ w (u _v : Slot), ((aperture p w u).chamber z).Flag
  legalA : Legal A
  legalB : Legal B
  legalP : Legal P

attribute [legal] Reel.legalA Reel.legalB Reel.legalP


variable {p : HPrime}

def Reel.Diagnostic (s : Reel z p) (l h : Side z) (q ε ξ η w : ℝˢ) :=
  ∀ u v, Cell ξ l.s h.s u v →
    Tests l h q ε η (aperture p w u) u v (l.shot (aperture p w u) u)
      (s.A w u v) (s.B w u v) (s.P w u v)

def Reel.Safe (s : Reel z p) (m : Scale) (l h : Side z) (ξ w : ℝˢ) :=
  ∀ u v, Cell ξ l.s h.s u v →
    Suffix m (aperture p w u) (s.P w u v)

/-- Tested at a range of widths `w`, cutoff `c`. `p` is the prime;
`ε` infinitesimal tangency scale, `ξ` cell mesh,
`η` relative barycenter-error multiplier. -/
def Demonstrated (p : HPrime) (m : Scale) (l h : Side z) (ε ξ η : ℝˢ) :=
  ∃ (s : Reel z p) (c : ℝˢ), 0 < c ∧ ε ≼ c ∧
    (∀ w, 0 < w → w ≤ c → ε ≼ w → s.Diagnostic l h 2 ε ξ η w) ∧
    (∀ w, 0 < w → w ≤ c → m.Mod w⁻¹ → s.Safe m l h ξ w)

end Prism
end OAI.NumberTheory.RankCircuits.Square
