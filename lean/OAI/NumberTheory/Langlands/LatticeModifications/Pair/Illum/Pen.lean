module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lens.Iris
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FireSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Annual representatives of Beamlet edges

At a StarFinder, in the setting for Lens.prints. We get actual
annual passive representatives of all the edges, without batteries.
They even realize to the displayed arrow years (whisker the pencil
matrix and read at that year's mask), up to negligible years.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT DG Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


variable [Serre.Available.{0}]

/-- Passive representative of `a` which realizes to `g` yearwise (almost everywhere). -/
def Penned {X Y : f.A U} (a : Mor X Y)
    (g : ∀ i, Mor (f.W.F (X.rep i)) (f.W.F (Y.rep i))) : Prop :=
  ∃ φ, (U.ranked _).map X Y φ = a ∧ ∀ᶠ i in U.f, f.W.F.map (φ i) = g i

lemma penned (inert : f.W.Inert) {X Y : f.A U} (a : Mor X Y)
    (g : ∀ i, Mor (f.W.F (X.rep i)) (f.W.F (Y.rep i)))
    (read : (f.see U).map a = (U.ranked _).map (f.see U X) (f.see U Y) g)
    (supp : ∀ᶠ i in U.f, f.W.stored.Supports ⊥ (g i)) : Penned a g := by
  let φ i := Classical.epsilon fun g' => f.W.F.map g' = g i
  have yr : ∀ᶠ i in U.f, f.W.F.map (φ i) = g i :=
    supp.mono fun i hi => Classical.epsilon_spec (inert.arrow hi)
  refine ⟨φ, ?_, yr⟩
  have faithful : (f.see U).Faithful :=
    (Stock.Step.functor_scales U _ (fun _ => f.scale)).faithful_one
  apply faithful
  rw [read]
  unfold Starlight.see Stock.Step.functor
  rw [(U.ranked _).sendFamily_map]
  exact (U.ranked _).map_congr_ae _ _ yr

variable [Db.Law] [Stock.StepLaw]
variable {F : Face} {c : Seal.Mode}
  (b : StarFinder f U F m c) {a : (f.bare U F m c).Scope}

local notation "O" => f.bare U F m c

set_option backward.isDefEq.respectTransparency.types false in
lemma lay_penned (inert : f.W.Inert) (h : b.focus.Films)
    (i j : a.Eye) {d} (go : (O).edict.program.Go false i.p.val j.p.val d)
    (quiet : MX.Uses U (fun _ => ⊥) d) :
    Penned (Beamlet.lay b.lens i j ((O).edict.program.arrow _ _ d))
      (fun n => (d.wl _).fire n (b.focus.l.mask n)) := by
  apply penned inert
  · change _ = b.focus.l.read i.live j.live (d.wl _)
    have e := b.lens.passive i j h inert go quiet
    have u := h (O).root go i.live j.live
    change _ ≫ₐ (b.lens.read j).inv =
      (b.lens.read i).inv ≫ₐ _ at u
    have w := congrArg (fun f' => f' ≫ₐ (b.lens.read j).inv) e
    dsimp only at w
    rwa [Mor.seq_assoc, u, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq,
      Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, eq_comm] at w
  · exact Eventually.mono (quiet.wl _) fun n sn => f.support
      (((f.years I).machine m).supports_fire n _ (sn (b.focus.l.mask n)))

open Probe _root_.CategoryTheory in
theorem band_penned (inert : f.W.Inert) (h : b.focus.Films)
    {d pad} {p : Plate d pad} (t : Beamlet (O) d) (v : t.SafeOn a p)
    (q k j i) :
    Penned ((t.band b.lens v).printArrow q k j i)
      (fun n => ((t.ruler.reel.map (p.cross q k j i)).wl _).fire n (b.focus.l.mask n)) :=
  lay_penned b inert h _ _ (t.calibr.go (p.cross q k j i)) (t.quiet _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
