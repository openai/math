module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Profit
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Trim
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.PairL.PairRail
import OAI.NumberTheory.Langlands.LatticeModifications.RiderProof
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Extension.Full
import OAI.NumberTheory.Langlands.TrimProof
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # A stack of licences -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open Licence FullTest Emission PIT Supply _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
    {m : Seal.Mode} {e : P.Extension}

/-- Profit with strict tester; profit with loose tester; riders (loose seeds)
and their profit. -/
structure Yield (P : Port K T) (s : ℕ → ℕ) (π : (I → Tokens) → Prop)
    {m : Seal.Mode} {e : P.Extension} (z : P.Sibling m e) : Prop where
  strict : Profit (P.F.degrees s) (studio P π) (P.F.light s) m (P.A.sec m) z.seeds
  loose : Profit (P.F.degrees s) (studioL P π) (P.F.light s) m (P.A.sec m) z.seeds
  trim (q) : P.H.Patch q → z.seeds.Resolves (P.trimMap q)
  rider : Nonempty (P.Rider s π z)
  wide (r : P.Rider s π z) :
    Profit (P.F.degrees s) (studioLL P π) (P.F.light s) m (P.A.sec m) r.seeds

theorem harvest [CanvasLaw]
    (v : P.bill.studio.Valid P.F.cone (P.F.light s))
    (green : ∀ c, P.H.grove.Green (P.A.gen c))
    (h : FullTest.Pair P s π) (chords : Chords P) (w : PairLL P s π)
    (c : e.Certified) (z : P.Sibling m e) :
    P.Yield s π z := by
  have fam : P.Family m :=
    ⟨v.ready,v.tiny m,⟨fun _ => Complex.I,fun _ => by simp⟩⟩
  obtain ⟨l,d⟩ := Extension.intoLease v green c h z
  have p := w.pair
  have ax := p.rail.axis d
  have k := l.rail d rfl p.rail p.restrict p.valid
  have t q := trim_resolves q c.toAccounted z fam (green m)
  exact ⟨l.profit d rfl,k.profit ax rfl,t,Rider.extend k t chords w,fun r => r.lease.profit ax rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
