module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Supply
public import OAI.NumberTheory.RankCircuits.LT.Outer.Climb
public import OAI.NumberTheory.RankCircuits.LT.Match.Descent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

def Stable (S : Set Primes) (a : Tones L) : Prop :=
  ∀ p ∈ S, ∀ w (σ : L →+* L), a p (w.under σ) = a p w

/-- A tune ready for descent. -/
structure Tune (S : Set Primes) (a : Tones L) : Prop where
  ac : AllComplex L
  cofin : S ∈ cofinite
  good : ∀ p ∈ S, Good L p
  occurs : Occurs S 1 a
  stable : Stable S a
  fan : Fan 1 (fun p w => a p w = -2)

namespace Tune

variable {S : Set Primes} {a : Tones L} {t : Flight K L}

lemma summit [CFT.Global] (ta : Tune S a) (guide : t.Guided) :
    t.Summit S a where
  guided := guide
  ac := ta.ac
  cofin := ta.cofin
  good := ta.good
  escape := escape t ta.cofin
  occurs := ta.occurs
  stable p hp w := ta.stable p hp w _
  aux := ta.fan.aux t ta.cofin

lemma down (ta : Tune S a) {b} (d : t.Down S a 1 b)
    (ac : AllComplex K) (st : Stable S b) : Tune S b where
  ac := ac
  cofin := ta.cofin
  good p hp := (ta.good p hp).under t.i
  occurs := d.occurs
  stable := st
  fan := ta.fan.down t (map_one _) (by
    filter_upwards [ta.cofin] with p hp w hw s
    rw [d.tone p hp,s,adams_one] at hw
    exact hw)

end Tune

/-- On the quaternion field, full match. -/
def High (o : Oct) (S : Set Primes) (a : Tones L) : Prop :=
  ∀ p ∈ S, ∀ w, a p w = o.tr (fr p ^ w.deg)

/-- At the intermediate quadratic stage, after possible cubic descent. -/
structure Oct.Guest (o : Oct) (g : GQ) (x : ℂ) : Prop where
  raw : g ∈ o.quats → x = o.tr g
  cube : g ∈ inside → g ∉ o.quats → x ^ 3 - 3*x = o.tr (g^3)
  out : g ∉ inside → x = o.tr (g^2)

def Mid (o : Oct) (S : Set Primes) (a : Tones K) : Prop :=
  ∀ p ∈ S, ∀ v, o.Guest (fr p) (a p v)

/-- First stage: high system by dihedral construction. -/
def Peak : Prop :=
  ∀ (o : Oct) (L : Type) [Field L] [NumberField L],
    Land L o.quats → ∃ (S : Set Primes) (a : Tones L), Tune S a ∧ High o S a

/-- Second stage: middle system. -/
def Plateau : Prop :=
  ∀ (o : Oct) (K : Type) [Field K] [NumberField K],
    Land K inside → ∃ (S : Set Primes) (a : Tones K), Tune S a ∧ Mid o S a

end OAI.NumberTheory.RankCircuits.LT.Outer
