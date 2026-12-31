module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ClockDial
public import OAI.ArithmeticGeometry.Langlands.Adic.Drift
public import OAI.NumberTheory.Langlands.Tower.TiltFn
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-!
# Annulus-motion API for the period argument

Used on the way to portals. Finite collection of Jensen motions of
different source shifts but same target shift. Important here that we
can arrange *exactly the same* center tilt map in each.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

open Adic

variable (P : Spread)

local notation "C♭" => Tilt P.p (Cp P.p)

/-- A trial together with lifted local Galois elements. -/
structure Arena where
  d : Drift P.p
  tr : d.Trial
  terminal : tr.U → AbsGal P.L
  center : AbsGal P.L

variable {P} in
/-- Trial requirements. -/
structure Arena.Valid (a : Arena P) (z : C♭) (K H j k n : ℕ) : Prop where
  analytic (b) : a.d.T.TiltFn (fun x => a.d.y x b)
  dt : a.tr.dt = P.f * j
  dc : a.tr.dc = P.f * k
  gt (x) : a.tr.gt x = P.base.galMap (a.terminal x)
  gc : a.tr.gc = P.base.galMap a.center
  contact : a.tr.contact = H
  denom : a.tr.denom = n
  degree_t (x) : AbsGal.degree P.L (a.terminal x) = Multiplicative.ofAdd (j : ZHat)
  degree_c : AbsGal.degree P.L a.center = Multiplicative.ofAdd (k : ZHat)
  tilt (x : a.tr.U) {l : ℕ} (hl : l + K ≤ H) :
    Deep P.p (a.d.twist x.val (P.f * j) z - P.base.galMap (a.terminal x) • z)
      (P.p ^ l)

/-- A choice of uniformizer system permitting all required trials. -/
structure Beacon (z : C♭) (K : ℕ) : Prop where
  depth : Depth P.p z (1 / P.ram)
  fixed (i) : P.base.galMap i • z.sharp = z.sharp
  arena (H k : ℕ) (hH : K < H) :
    ∃ (y : C♭ →+* C♭) (g : AbsGal P.L),
      ∀ (j n : ℕ), j ≤ k → P.ram * (H + 1) * P.Q ^ (k - j) < n →
        ∃ a : Arena P, a.Valid z K H j k n ∧ a.d.y a.tr.c = y ∧ a.center = g

def ArenaAPI : Prop := ∀ P : Spread, ∃ z K, Beacon P z K

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
