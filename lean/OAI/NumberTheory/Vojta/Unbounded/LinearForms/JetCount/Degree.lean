module

public import OAI.NumberTheory.ABC.Zero.Statement
public import Mathlib.Computability.Partrec

/-!
# The degree bound in JetCount

See `JetCount.WittPolynomial` for explanation.
This grows extremely fast; not intended for actual evaluation.
-/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Zero

def coarse (n : ℕ) := (2 * 3 ^ 5) ^ n * 2 + 1

/-- Number of positive slots, for `n` rows, target center `k * B`,
and desired ratio `Q`. -/
def slots (n k Q : ℕ) : ℕ :=
  3 ^ (20 + 4 * k * ((2*Q+1) * coarse n))

def tests (n b E : ℕ) := b * (n * (E + 1) ^ n + 1)

def dilation (n E : ℕ) := (E + 1) * (n * (10*E + 2)) + 1

def number (n b E : ℕ) :=
  slots n (10*E) (tests n b E * dilation n E ^ n)

def buffer (E m : ℕ) := 2*(E + (m+1)) + m^3

def unitScale (n E m : ℕ) := n * (10*E + 2) * buffer E m

/-- The exceptional degree bound. -/
def exceptionalDegree (n b E : ℕ) :=
  (rise n)^[number n b E] (unitScale n E (number n b E))

open Primrec in
lemma primrec_exceptionalDegree {X : Type} [Primcodable X] {n b e : X → ℕ}
    (hn : Primrec n) (hb : Primrec b) (he : Primrec e) :
    Primrec (fun x => exceptionalDegree (n x) (b x) (e x)) := by
  have pow := Primrec₂.unpaired'.mp Nat.Primrec.pow
  let m x := number (n x) (b x) (e x)
  have k := nat_mul.comp (.const 10) he
  have g := nat_mul.comp hn (nat_add.comp k (.const 2))
  have L := nat_add.comp (nat_mul.comp (nat_add.comp he (.const 1)) g) (.const 1)
  have H := nat_mul.comp hb (nat_add.comp
    (nat_mul.comp hn (pow.comp (nat_add.comp he (.const 1)) hn)) (.const 1))
  have q := nat_mul.comp H (pow.comp L hn)
  have c := nat_add.comp (nat_mul.comp (pow.comp (.const (2 * 3^5)) hn) (.const 2)) (.const 1)
  have hm : Primrec m :=
    pow.comp (.const 3) (nat_add.comp (.const 20) (nat_mul.comp (nat_mul.comp (.const 4) k)
      (nat_mul.comp (nat_add.comp (nat_mul.comp (.const 2) q) (.const 1)) c)))
  have hT : Primrec (fun x => unitScale (n x) (e x) (m x)) :=
    nat_mul.comp g (nat_add.comp
      (nat_mul.comp (.const 2) (nat_add.comp he (nat_add.comp hm (.const 1))))
      (pow.comp hm (.const 3)))
  have hr : Primrec (fun y : X × ℕ => rise (n y.1) y.2) := by
    have j : Primrec jump := nat_mul.comp (nat_add.comp .id (.const 1)) .id
    exact nat_mul.comp (nat_mul.comp (.const 2) (nat_add.comp (hn.comp .fst) (.const 1)))
      ((hn.comp .fst).nat_iterate .snd (j.comp .snd).to₂)
  exact hm.nat_iterate hT hr.to₂

attribute [irreducible] exceptionalDegree

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
