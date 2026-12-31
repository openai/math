module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Flat
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.WireFits.Wire
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Thread.Casing
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
import OAI.NumberTheory.Langlands.LatticeModifications.Mat.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Whisker
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.WireSupply

/-!
# Raw thread coupling rolls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Regular

open Probe
open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}
    [Serre.Available.{0}]
    (h : P.Regular U r s)

local notation "B" => Theme.Show.bill (P.yr.stage U) F m
local notation "W" => Theme.Show.bill (P.wide.stage U) F m

section
variable {T : Type} [SmallCategory T]
variable (a : Abacus (P.yr.machine m) Idle T)

abbrev coupling :
    (a.roll W).Thread ((a.roll B).post h.incl.inRoll) where
  app x t := h.raw (m := m) (a.plate B x t)

lemma valid (c : P.Both U bt n F m) : (h.coupling (F := F) a).Valid where
  nat x _ _ f _ _ _ _ := h.natural c _ _ (a.nav B x f)
  stroke p t _ _ _ _ := h.natural c _ _ (a.stroke B p t)

private lemma shank {x : (B).seeds.Obj} {i : I}
    {p : (B).seeds.edge x x} {f}
    (e : ((B).grove.shoot _ p).val i = Ent.ofEq _ _ rfl f) :
    (((B).grove.mx _ p).val i ()).Shank (fun _ => f) where
  diag _ := e
  off j k n := False.elim (n (by cases j; cases k; rfl))


lemma stroke (c : P.Both U bt n F m)
    {x : (B).seeds.Obj} {p d : (B).seeds.edge x x}
    (v : P.WireFits U F m s p d) (t) :
    Ac.CuffPair ((a.roll W).stroke p t) ((h.coupling (F := F) a).app x t)
      ((a.roll W).stroke d t) := by
  refine h.cuff c (a.plate B x t) (a.stroke B p t) (a.stroke B d t) ?_
  filter_upwards [v, h.usable] with i e z
  obtain ⟨f,g,ep,ed,fit⟩ := e
  obtain ⟨_,vi⟩ := z
  let l := a.stamp.batch i
  let r := (a.ruler.sheet t).box i
  exact Mat.Shank.fits (M := P.yr.machine m) (i := i) vi
    (((shank (P := P) (p := p) ep).wl l).wr r)
    (((shank (P := P) (p := d) ed).wl l).wr r)
    (fun _ => vi.wr (vi.wl fit _) _)

end

variable {σ : Type} {d : σ → ℕ} (a : Abacus (P.yr.machine m) Idle (Line ℚ d))

lemma wrapped (c : P.Both U bt n F m)
    {x : (B).seeds.Obj} {p q : (B).seeds.edge x x} (v : P.WireFits U F m s p q) :
    (h.coupling (F := F) a).Wrapped p q :=
  .of_forall (h.stroke a c v)

lemma casing (c : P.Both U bt n F m)
    (high : ∀ x, ∀ᶠ t in probeHigh d, (a.roll W).live x t) :
    (h.coupling (F := F) a).Casing where
  valid := h.valid a c
  high := high
  high' := high
  wrapped x := let ⟨p,q,v⟩ := h.wires c x; ⟨p,q,h.wrapped a c v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Regular
