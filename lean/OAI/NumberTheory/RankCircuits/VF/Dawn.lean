/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Archive.Lift
public import OAI.NumberTheory.RankCircuits.VF.Config
public import OAI.NumberTheory.RankCircuits.VF.Setups
public import OAI.NumberTheory.RankCircuits.SQ.Passage
public import OAI.NumberTheory.RankCircuits.WFlags.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

/-- Also register lightness at the top HX precision for both camps. -/
instance campLight (c : Camp) : c.G.Light c.primes := by
  constructor; have := c.u.light_mod c.primes; cases c; trop

variable {z : Archive}

/-- Cost allowance shared across cuts and all potential crossings.
Painted lengths in the same lens: low→high leakage paid by the low
slot's budget for this prime; conversely high→low by high slot.
`loOn` etc. allow restricting to subslots on each side. -/
structure Junction (o : Output z) (b : Slot → HPrime → z.main.G.R) : Prop where
  legal : Legal b
  nonneg {s : Slot} : s.Good pin → ∀ p, z.main.Has p → 0 ≤ b s p
  sum {s : Slot} : s.Good pin →
    Scale.sumOn z.main.primes (b s) ≤ z.main.G.res (allowance s)
  lowHigh {L H s t : Slot} {p : HPrime} {k : ℕˢ} :
    L.Good pin → H.Good pin → s ≤ L → t ≤ H →
    1 ≺ p.num → pin.Mod p.num → z.main.Pairing s t p k → ∀ u,
    let lo := (z.main.loOn s t L p).image (z.main.paint L p .canon ((o.Y L).cut u))
    let hi := (z.main.hiOn s t H p).image (z.main.paint H p .canon ((o.Y H).cut u))
    lo.leak hi ≤ b L p ∧ hi.leak lo ≤ b H p

variable [PlaceAPI]

/-- VF output properties. Slot scope `s.Good pin`. Sections: `Sized` for
map landings, `Wide` for full precision laws. -/
structure Dawn (o : Output z) : Prop where
  onY (s) : (o.Y s).On dial
  onK (x) : (o.K x).On dial
  stable31 {s : Slot} : s.Good pin → ∀ u,
    z.main.Stable s (QS 31000000) ((o.Y s).cut u)
  spectator {s : Slot} : s.Good pin →
    ∀ (P : z.k.mat z.Spect z.Spect), pin.Mod (NF.price P / z.main.n) → ∀ u,
      (z.main.ver s (z.k.strand _ P)).image ((o.Y s).cut u) ⊆ₐ[pin] (o.Y s).cut u
  res {s t : Slot} : s.Good pin → t.Good pin → t ≤ s → ∀ u,
    (z.main.res s t).image ((o.Y s).cut u) = (o.Y t).cut u
  length {s t : Slot} : s.Good pin → t.Good pin → ∀ u,
    ((o.Y s).cut u).dim / z.main.G.res s.mu =ₐ[z.main.G.res pin.v]
      ((o.Y t).cut u).dim / z.main.G.res t.mu
  budget {s : Slot} : s.Good pin → ∀ u,
    - (z.vf.body s 0).d ((o.Y s).cut u) ≤ z.main.G.res (allowance s)
  junction : ∃ b, Junction o b
  vx {x y} : Sized x → Sized y → ∀ c, z.main.Pass x y (z.main.scalar c) → ∀ u,
    (z.main.vx x y (z.main.scalar c)).image ((o.K x).cut u) ⊆ₐ[pin] (o.K y).cut u
  ev {s : Slot} {x} : s.Good pin → Sized x → ∀ u,
    (z.main.ev s x).image ((o.K x).cut u) ⊆ₐ[pin] (o.Y s).cut u
  lengthK {s : Slot} {x} : s.Good pin → Wide x → ∀ u,
    ((o.K x).cut u).dim / z.main.G.res x =ₐ[z.main.G.res gS.v]
      ((o.Y s).cut u).dim / z.main.G.res s.mu
  budgetK {x} : Wide x → ∀ u,
    - (z.main.sec x).d ((o.K x).cut u) / z.main.G.res x ≤ z.main.G.res (Q 4200)

namespace Dawn
variable {o : Output z}

theorem stable (d : Dawn o) {s : Slot} (hs : s.Good pin) (u) :
    z.main.Stable s pin ((o.Y s).cut u) :=
  (d.stable31 hs u).weaken (by trop)

theorem boxY (d : Dawn o) (s) : (o.Y s).box amplitude := dial_box (d.onY s)
theorem boxK (d : Dawn o) (x) : (o.K x).box amplitude := dial_box (d.onK x)

end Dawn
end OAI.NumberTheory.RankCircuits.VF
