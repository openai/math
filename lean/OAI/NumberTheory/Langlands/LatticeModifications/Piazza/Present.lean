module

public import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.Gather
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Ignition
import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.Cell
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Glue

/-!
# Splitting via a common pantry

As in `../Union/Foyer/Brace/Ignite`, at the larger set of widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Piazza

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}
  {s : Foyer P I} {D : Daylight S} {r : Reservoir} {c : Census}
  {K : Set S.clock.Color} {j : ℕ}
  {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g}
  {v : ι → S.FanMap} {o : ι → Ribbon P.out S}
  (h : s.Brace D r K j bare M v o)
include h

private lemma watch : Watch s.wa P.t s.G P.face s.deck s.m s.width :=
  ⟨⟨h.act.sub, h.viable.fits, h.act.under, h.act.covers⟩, h.act.wide, h.act.ok⟩

variable [Serre.Available.{0}] (ig : Ignition D r c s.wa)
include ig

variable {y : ℚ} (hy : 0 ≤ y)
include hy

private lemma one (i : ι) (man : Manacle D s.wa) :
    ∀ᶠ x in XP.highSum s.G, View s (o i) y x := by
  have paid := h.clear i
  obtain ⟨a,ha⟩ := Set.nonempty_Ioo.mpr ((M i).rate_pos D K)
  obtain ⟨_, -, cut, _, ok⟩ := ig.fuel.issuer paid.valid.ordinary 0
  obtain ⟨_,az⟩ := paid.valid.ready (v i)
  have vest := paid.vested ig.fuel (watch h).toBerth cut ok az 1 ha
  have pledge := paid.brilliance ig (watch h) ha
  exact (XP.highSum_live s.G ha.1 hy).mono fun x hx =>
    ⟨man.shown ((watch h).held paid.toCove) vest hx,
     (pledge.lit.stretch _ _ hx x hx.white le_rfl).2 false⟩

variable {u : S.FanMap} {b : Ribbon P.out S}

private lemma compare (paid : bare.Clear D r K P.t s.G j u b)
    {i} (sub : (v i).Sub u) :
    ∀ᶠ x in XP.highSum s.G, OrdLE s.station x (s.badge b y) (s.badge (o i) y) := by
  filter_upwards [XP.highSum_live s.G ((M i).rate_pos D K) hy,
    XP.highSum_live s.G (bare.rate_pos D K) hy] with x hx hx'
  exact (h.clear i).quoin paid ig (watch h)
    (fun z hz => (h.toll i z hz).trans (bare.L.toll_sub sub z)) hx hx'

variable [HaveLocale]

private lemma split (paid : bare.Clear D r K P.t s.G j u b)
    {u' b'} (paid' : bare.Clear D r K P.t s.G j u' b')
    (dj : Disjoint (u.coin P.l) (u'.coin P.l)) :
    ∀ᶠ x in XP.highSum s.G, OrdLE s.station x ⊤ (s.badge b y ⊔ s.badge b' y) := by
  obtain ⟨uv,left,right,eqn,-⟩ := FieldSetup.FanMap.glue_coin_pair P.l u u' dj
  obtain ⟨_,both⟩ := h.gate.serve ig.fuel uv
  obtain ⟨_,ha⟩ := Set.nonempty_Ioo.mpr (bare.rate_pos D K)
  filter_upwards [XP.highSum_live s.G ha.1 hy] with x hx
  exact (both.cloven paid paid' ig (watch h) ⟨left,right,dj,eqn.symm⟩ ha hx).sup

private lemma pair (i : ι) (a : Finset ι) :
    ∀ᶠ x in XP.highSum s.G, i ∉ a →
      OrdLE s.station x ⊤ ((s.badge (o i) y) ⊔ (Union.meet a (fun i => s.badge (o i) y))) := by
  by_cases hi : i ∈ a
  · exact .of_forall fun _ h => (h hi).elim
  obtain ⟨u,sub,eqn,-⟩ := FieldSetup.FanMap.glue_coin P.l (fun j : a => v j)
    (fun _ _ n => h.disjoint (Subtype.val_injective.ne n))
  have dj : Disjoint ((v i).coin P.l) (u.coin P.l) := by
    rw [eqn, Set.disjoint_iUnion_right]
    exact fun j => h.disjoint (fun eq => hi (eq.symm ▸ j.property))
  obtain ⟨_,ci⟩ := h.gate.serve ig.fuel (v i)
  obtain ⟨_,ca⟩ := h.gate.serve ig.fuel u
  filter_upwards [split h ig hy ci ca dj, compare h ig hy ci (Set.Subset.refl _),
    eventually_all.mpr fun j : a => compare h ig hy ca (sub j)] with x s l r _
  exact Cell.trans s (Cell.sup_mono l (Cell.le_meet fun j hj => r ⟨j,hj⟩))

theorem present [Fintype ι] (man : Manacle D s.wa) :
    ∀ᶠ x in XP.highSum s.G, View s (Finset.univ.sup o) y x ∧ Junction s o y x := by
  classical
  have c := man.cuff ((watch h).held h.gate.toCove)
  filter_upwards [eventually_all.mpr fun i => one h ig hy i man,
    eventually_all.mpr fun i => eventually_all.mpr (pair h ig hy i)] with x v b
  exact gather c b v

end Piazza
end OAI.NumberTheory.Langlands.LatticeModifications
