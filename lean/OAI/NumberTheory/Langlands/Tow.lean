module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wider
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hitch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastSolution
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost

/-! Spectator scaling and normalization. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film
open PIT
open scoped Ac

variable {b : Bench} {C D : Heart} {e : b.Eye C} {d : Medium b.A}

/-- Spectator stretches projection costs. Formulated on raw columns. -/
def pmWeighs (z : Film e d D) (Z : b.N) :=
  ∀ {X Y : b.N} (f : Mor X Y), d.ok (b.F.map f) →
    ∀ (a : b.Arr X X) (c : b.Arr Y Y),
      z.pmMiss (f ▷ₐ Z) (e.map (b.A.wr a Z)).range (e.map (b.A.wr c Z)).range =
        b.rank Z * z.pmMiss f (e.map a).range (e.map c).range

variable {p : Lamp b} {z : Film p.eye d D}
variable {X Y Z X' Y' : b.N}

lemma pmWeighs_hitch (h : z.pmWeighs Z) (br : p.Bright)
    {f : Mor X Y} {g : Mor X' Y'} (ok : d.ok (b.F.map f)) (ok' : d.ok (b.F.map g))
    {u v u' v'} (w : Hitch p d Z f u v g u' v') :
    z.pmMiss g u' v' = b.rank Z * z.pmMiss f u v := by
  have wr : d.ok (b.F.map (f ▷ₐ Z)) := by rw [← b.A.wr_passive]; exact d.wr ok Z
  refine (z.pmMiss_congr w.src w.tgt w.src_ink w.tgt_ink
    _ _ wr ok' w.comm w.left w.right).trans ?_
  obtain ⟨a,rfl⟩ := br.rich.range u
  obtain ⟨c,rfl⟩ := br.rich.range v
  rw [br.wr_range_map, br.wr_range_map]
  exact h f ok a c

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe

open LatticeModifications Place Cloud Display Yard
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes} [QLinear B.N]
variable {m : Actual B p} {t : Timbral m} {v : t.Valid}
variable {a : Band (chart p)} {c : Cabin} {L : Lens}
variable (s : t.Probe v a c L)

attribute [local irreducible] Display.Rig.actor

variable {l g : {x : ℝ // 0 < x}} (w : l ≤ g)
variable {X Y : (t.root a c).armor.B.N}

lemma pm_weighs (Z : (t.root a c).armor.B.N)
    (r : s.readout.PMStretch Z) (g) : (s.film g).pmWeighs Z := by
  intro X Y f ok p q
  let := (t.root a c).minusQ
  have cy {X} (p : (t.root a c).armor.B.Arr X X) :
      pmCylCut Z (((t.root a c).armor.eye g).map p).range =
        (((t.root a c).armor.eye g).map ((t.root a c).armor.B.A.wr p Z)).range :=
    (t.actor a c).op.pmCyl_range p Z
  rw [← cy, ← cy]
  exact s.pmMiss_cyl Z r f ok _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Coat
open scoped Ac

variable {I D : Type} {M : Machine I}
variable {d : Term I D}
variable [AddCommGroup D] {c : Challenge M d}

namespace KSkiff


lemma pr_ok (s : KSkiff c) (i) :
    (s.paper.ink i).ok ((M.bench i).F.map (s.pr i)) :=
  (s.adder i).proj c.crewIndex _ c.captain

variable (c) (o : Office M D) {p : Paper M.R} (v : p.Storage)
variable (b : TestCase M D) (r : Region M) (n : ℕ)

lemma miss_tow (i : I) {D'} (z : (short c o v b r n).View i D')
    (h : z.pmWeighs (b.stamp.aux i)) (br : (o.lamp i).Bright)
    (w : HitchYear c o v b r n i) :
    (long c o v b r n).miss i z =
      (M.bench i).rank (b.stamp.aux i) * (short c o v b r n).miss i z :=
  Film.pmWeighs_hitch h br (pr_ok (short c o v b r n) i) (pr_ok (long c o v b r n) i) w

end KSkiff
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

attribute [local irreducible] Display.Rig.actor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)

namespace Regatta

variable {a} (z : a.Regatta) {G : I → ℝ} (w : a.Wider G)

abbrev HitchYear (i) :=
  KSkiff.HitchYear z.c a.office (a.pmStore a.j.L) z.b z.r z.n i

def Hitched := ∀ᶠ i in U.f, Nonempty (z.HitchYear i)

/-- Long skiff: loss tends to zero in air units. -/
def Prevails :=
  ∀ e spin,
    Tendsto (fun i => a.j.factor i * z.long.miss i (a.pmView e spin i (a.j.level i)))
      U.f (𝓝 0)

lemma misses (k : Keystone a.old a.office) (h : z.Alert)
    (p : z.Prevails) (q : z.Hitched) : z.Misses := by
  intro e spin
  refine (h.stamp.normalize ?_).mpr (p e spin)
  filter_upwards [q] with i hi
  obtain ⟨t⟩ := hi
  rw [mul_assoc, mul_comm (z.miss ..)]
  congr 1
  exact KSkiff.miss_tow _ _ _ _ _ _ _ _
    ((a.pmProbe e spin i).pm_weighs _ (a.pmStretch ..) _) (k.aboard.full i).toGood.bright t

end Regatta
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
