module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Earned
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Yield
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.United.LightUp
public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Legacy

/-!
# Presentation certificate

A convenience checkpoint collecting results at an Age. In
particular this brings together the credentials of several
presentations of the same priced category as sealings (note the use
of arbitrary choices in the certificate).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open Supply FullTest Licence Emission PIT Markhouse

-- Control cost of defeq on projections
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

structure VenueCertificate (P : Port K T) (s : ℕ → ℕ) (d : Deck P.U) : Prop where
  -- Base and prices. Earned includes, in particular:
  -- * domestic: Canonical (domestic);
  -- * official: existence of a Certified Full Extension (hence a sibling in any mode).
  earned : P.x.Earned P.U s P.F P.m
  full {e : P.Extension} : e.Certified → Extension.Full P e s
  bench (m) : (P.A.sec m).P.Bench (P.F.light s)
  -- Identification of the domestic evaluation, see `domesticWatch`.
  sightline (m) {Y : Mint P.heart} : Y.Good 1 →
    Nonempty (P.bill.studio.Sightline P.F.cone m Y)
  display (m) {Y : Mint P.heart} : Y.Good 1 →
    ∀ {Q}, Charter (P.F.degrees s) P.bill.test Y.metal Q →
      ∀ z ∈ Probe.upper, ((P.A.sec m).P.price z).Display
        (Q z) (P.bill.studio.look Y P.F.cone m).h
  -- Economic credentials and trims
  production : P.bill.Production P.F.cone (P.F.light s)
  epoch : Epoch P s
  last : Regalia P s (Touchdown.Last d)
  tester {π} : (stock P π).Arsenal s → Surface P s π ∧ PairLL P s π
  -- Stack of sealings with official presentations. See also strict/wide methods below.
  run {π} : (stock P π).Arsenal s →
    ∀ {m} {e : P.Extension}, e.Certified →
      ∀ z : P.Sibling m e, P.Yield s π z
  -- Compare evaluations on common rank-one packets (domestic and strict)
  united : P.United s

namespace VenueCertificate

variable {P : Port K T} {s : ℕ → ℕ} {d : Deck P.U} (c : VenueCertificate P s d)
    {Y : Mint P.heart} {m : Seal.Mode}

include c in
theorem free_arsenal : (stock P free).Arsenal s := by
  obtain ⟨_, _, h⟩ := c.earned.official
  exact h.free_policy

include c in
theorem last_trim : Nonempty (P.H.PatchL (fun a => Touchdown.Last d a.w)) :=
  patchL P c.last.armed.toIdeal c.last.patch

variable (y : Y.Good 1)
include c y

/-- The built-in Look with any Sightline. -/
def domesticWatch (x : P.bill.studio.Sightline P.F.cone m Y) :
    Watch (S := P.bill.test) (P.F.degrees s) Y.metal (P.bill.roll.post Y.up)
      (P.A.sec m).P.price (P.A.gen m) :=
  ⟨_, fun h z hz => c.display m y h z hz, x⟩

variable {π : (I → Tokens) → Prop} (a : (stock P π).Arsenal s) {e : P.Extension} (b : e.Certified)
         (z : P.Sibling m e)
include a b

/-- Canonical sealing over strict tester and strict bonus seeds, including trims.
See also `Canonical.watch` (and `Watch.pre` for restrictions). -/
theorem strict :
    let V := P.A.sec m
    let S := (stock P π).test
    let R := (FullTest.roll P π).post Y.up
    Canonical (P.F.degrees s) S P.seed Y.metal R m V.C V.P.price z.seeds ∧
    ∀ q, P.H.Patch q →
      Canonical (P.F.degrees s) S (P.trim q) Y.metal (R.pre (P.trimMap q))
        m V.C V.P.price (z.seeds.pre (P.trimMap q)) := by
  have t := c.run a b z
  have g := t.strict.stretches _ y
  exact ⟨g.canonical, fun q h => g.pre _ (t.trim q h)⟩

/-- Canonical sealing over loose tester and loose bonus seeds, including trims.
Such rider exists (`Yield.rider`). -/
theorem wide (r : P.Rider s π z) :
    let V := P.A.sec m
    let S := (stock P π).testL
    let R := (FullTest.rollLL P π).post Y.up
    Canonical (P.F.degrees s) S P.seedL Y.metal R m V.C V.P.price r.seeds ∧
    ∀ q, P.H.PatchL q →
      Canonical (P.F.degrees s) S (P.trimL q) Y.metal (R.pre (P.trimMapL q))
        m V.C V.P.price (r.seeds.pre (P.trimMapL q)) := by
  have g := ((c.run a b z).wide r).stretches _ y
  exact ⟨g.canonical, fun q h => g.pre _ (r.trim q h)⟩

end VenueCertificate

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
