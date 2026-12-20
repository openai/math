module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heat
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Cold
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Match
public import OAI.NumberTheory.ShaFiniteness.Initial.Venue
public import OAI.NumberTheory.RankCircuits.Square.WC.Grade
public import OAI.NumberTheory.RankCircuits.Square.WC.Free

/-!
# Realification portal from HX

See `OAI.NumberTheory.ShaFiniteness.Bundle.RC` for guide.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace Venue

abbrev panel (V : Venue K R) (v : FinPlace K) (X : H.Obj) :=
  (V.panels v.1).proj v.2 X

/-- Horizontal leak at one branch, rescaled to the full normalisation. -/
def leak (V : Venue K R) (v : FinPlace K) (X : H.Obj) (S T : X.Sub) : G.R :=
  Module.finrank ℚ K * ((V.panel v X).image S).leak ((V.panel v X).image T)

end Venue

/-- Acceptance for HX bundles. -/
structure RC.Fits {X X'} (a : R.Bundle X X') : Prop where
  dim : X.dim ≼ 1
  vol : a.vol ≼ 1
  upper : ∃ c : G.R, c ≼ 1 ∧ ∀ U, a.d U ≤ₐ[2] c


variable [H.Rolls]

namespace RCPortal

structure Deck (V : Venue K R) (D : Stage) {hotStage : FinPlace K → Stage}
    (M : ∀ v, (hotStage v).Motion) where
  cold : RC.Cold C D
  hot (v : FinPlace K) : Heat H (G.res t.bar) (V.leak v) (M v)
  panel (v) {X x} (l : (hot v).Link X x) : l.map l (V.panel v X) = x.id
  deep : 1 ≺ G.res t.bar
  deep_pos : 0 < G.res t.bar
  pays (p : Nat.Primes) : ★(p) ∈ t.pays

section
variable {V : Venue K R} {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}

/-- A seed for linking a label at a given face. -/
structure Deck.Seed (P : Deck V D M) {X X'} (a : R.Bundle X X') (F : Contour D M) where
  cold : P.cold.Link X F.obj
  hot (v) : (P.hot v).Link (X' (std v.1)) (F.loc v)
  fits : RC.Fits a
  base (v) : (hot v).base = F.base v
  red (v U) : (hot v).Models (a.red (std v.1) U) (F.red v (cold.cut U))
end


section
variable {V : Venue K R} {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}

/-- Existence of the reduction operation on a specified footprint. -/
structure Deck.ContourLaw (P : Deck V D M) : Prop where
  exists_red {X X'} (a : R.Bundle X X') (h : RC.Fits a)
    {obj : D.Obj} {loc : ∀ v, Tower (M v)}
    (l : P.cold.Link X obj)
    (k : ∀ v, (P.hot v).Link (X' (std v.1)) (loc v)) :
    ∃ red : ∀ v, obj.Cut → (loc v).Sub, (∀ v, Monotone (red v)) ∧
      ∀ v U, (k v).Models (a.red (std v.1) U) (red v (l.cut U))
end

end RCPortal

open RCPortal in
structure RCPortal (V : Venue K R) (W : WC wt) extends Deck V W.C W.motion where
  weight (v) : wt v = (Module.finrank ℚ K : ℝ)⁻¹
  contourLaw : toDeck.ContourLaw
  coat {X X'} {a : R.Bundle X X'} {F} : toDeck.Seed a F → W.Coat F
  bias₀ {X X'} {a : R.Bundle X X'} {F} : toDeck.Seed a F → ℝ


  lower₀ {X X'} {a : R.Bundle X X'} {F} (s : toDeck.Seed a F)
    (U) {r : ℝ} (h : G.ofReal r ≤ₐ[2] a.d U) :
    ↑(r - bias₀ s) ≤ (coat s).bundle.deg (s.cold.cut U)
  attain₀ {X X'} {a : R.Bundle X X'} {F} (s : toDeck.Seed a F)
    {U : F.obj.Cut} {r : ℝ} (h : (coat s).bundle.deg U = ↑r) :
    ∃ S, s.cold.cut S = U ∧ HasSt (a.d S) (r + bias₀ s)

  fee₀ {X X' Y Y' F J} {a : R.Bundle X X'} {b : R.Bundle Y Y'}
    (s : toDeck.Seed a F) (z : toDeck.Seed b J)
    (f : X ⟶ₕ Y) {k : ℝ} (h : a.pole b f ≤ₐ[2] G.ofReal k) :
    (coat s).bundle.Fee (coat z).bundle (s.cold.map z.cold f) k
  sync₀ {X X' Y Y' F J} {a : R.Bundle X X'} {b : R.Bundle Y Y'}
    (s : toDeck.Seed a F) (z : toDeck.Seed b J)
    (v : FinPlace K) {f g} (h : a.Spec b (std v.1) f g) :
    (coat s).bundle.Sync (coat z).bundle (s.cold.map z.cold f) v
      ((s.hot v).map (z.hot v) g)


namespace RCPortal

variable {V : Venue K R} {W : WC wt} (P : RCPortal V W)


/-- A bundle link. Coat compatibility is by isomorphism on the common face
(not by label equality) to allow e.g. modified bundles to be linked too. -/
structure Link {X X'} (a : R.Bundle X X') (A : W.Bundle)
    extends Deck.Seed P.toDeck a A.face where
  matchCoat : A.coat.Matches (P.coat toSeed)

end RCPortal


/-- Realification. The last hypothesis (some accepted label) just ensures
data exists for the empty diagram in the bundle building process. -/
class RCPortalTheory : Prop where
  create {G : Scale} {κ : HX.Sig G} {C : HX G κ} {κH : HX.Sig G} {H : HX G κH}
    [H.Rolls] {t : Roof G} {R : Curve C H t} [C.Compact] [R.Graded] [R.IsFree]
    {K : Type} [Field K] [NumberField K]
    (V : Venue K R) (wt : FinPlace K → ℝ)
    (weight : ∀ v, wt v = (Module.finrank ℚ K : ℝ)⁻¹)
    (deep : 1 ≺ t.bar) (pays : ∀ p : Nat.Primes, ★(p) ∈ t.pays)
    (any : ∃ X X', ∃ a : R.Bundle X X', RC.Fits a) :
    ∃ W : WC wt, W.Sound ∧ Nonempty (RCPortal V W)

end OAI.NumberTheory.ShaFiniteness
