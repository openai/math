module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Spires

/-!
# Joint assay scores.

`Earned` applies verbatim at the joint rate. The score also
specifies a literal set of pages, by stacking its scripts.
`Hits`: those pages really are wages, not merely stacking
after reduction or in the limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

variable {y : ℕ → S.QuakeShape}

namespace Theatre

variable {T : Theatre h U y} {e : T.Exposure} {G : Legend.Patch l}

/-- Vigil context through which to play the joint rates.
This gives pages etc. a context even at an empty score.
(The joint prices themselves needn't be read from its Legend!) -/
structure Booth (e : T.Exposure) (G : Legend.Patch l) where
  P : Province l
  site : G.OpenAt (e.vigil P).G T.t.venue
  palette : e.shot.Paletted G T.F' T.f (e.vigil P).G T.t
  pay : (e.vigil P).Authorized
  aligns {x A n d} : OrdMark T.sta x A n → d ∈ Set.Ioc 0 T.W →
    ∀ᶠ i in U.f, Aligns (e.vigil P) d i (A i)

lemma Booth.painted (q : Booth e G) (s : T.Seasoned G) : (e.vigil q.P).Painted :=
  let ⟨_,pay⟩ := s.payroll e
  ⟨_,_,_,pay,q.palette⟩

variable {g : Rise l Unit}

def Agrees.booth {a : District g} {s : Show G a} (ok : Agrees e s) :
    Booth e G := ⟨s.P,ok.site,ok.palette,ok.pay,ok.aligns⟩

variable {α : Type}

/-- A choice of gallery scripts and booth for the joint assay. -/
structure Score (e : T.Exposure) (G : Legend.Patch l) (a : α → District g) (z : ℚ)
    extends Booth e G where
  piece (k : α) : Script e G (a k) z

/-- Wage supply at bounded prices (cf. ZPay's Print).
Earning each year in exactly the wage context. -/
structure Hit (e : T.Exposure) (P : Province l) (M : ℝ)
    (r : Rate T) (c : (e.vigil P).Copy) : Prop where
  nonneg : 0 ≤ M
  bounds A i x : r A i x ∈ Set.Icc 0 M
  prints : let v := e.vigil P
    ∀ᶠ i in U.f, ∀ A, v.ok i A →
      let V := v.year i
      (Emolument.field V v.k v.a.T v.fuel A (r A)).Envelope (c V A) ∧
      c V A ≤ native v.k A ∧ ∀ j, c V A j ≤ Depths.K M _

lemma Hit.earned {P M r c} (h : Hit e P M r c) : Earned e P r c :=
  h.prints.mono fun _ i A ok _ => (i A ok).1

namespace Score

variable {a : α → District g} {z : ℚ} (s : Score e G a z)

abbrev vigil := e.vigil s.P

/-- Joint rate (max prices; zero if empty). -/
def prices (n : ℕ+) : Rate T :=
  fun A i x => ⨆ k, (s.piece k).prices n A i x

def Earns (c : ℕ+ → s.vigil.Copy) : Prop :=
  ∀ n, Earned e s.P (s.prices n) (c n)

variable [Fintype α]

def stack (n : ℕ+) : s.vigil.Copy :=
  fun V A i => Finset.univ.sup fun k => (s.piece k).pages n V A i

def Hits : Prop :=
  ∀ n, ∃ M, Hit e s.P M (s.prices n) (s.stack n)

variable {s}
lemma Hits.earns (h : s.Hits) : s.Earns s.stack :=
  fun n => (h n).choose_spec.earned

end Score
end Theatre

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
