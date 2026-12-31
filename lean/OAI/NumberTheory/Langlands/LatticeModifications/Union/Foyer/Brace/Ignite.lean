module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Ignition
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Glue
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Active
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Funds

/-!
# Simultaneous pinning from positional toll dominance

At one yaw and a sufficiently high total positive width, approved actual
ribbons in a compatible family satisfy a splitting condition obtainable by
comparison:

* approve new ribbons at the **bare** pantry (one piece / several others);
* below the original plates there, by comparing toll;
* the two bare plates span, by splitting their common plaque.

Activation: original ribbons visible and backed, bare pantry supports at
least one backed ribbon, hence a `Pin`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT Oriel

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

namespace Foyer.Brace

variable {s : Foyer P I} {D : Daylight S} {r : Reservoir} {c : Census}
  {K : Set S.clock.Color} {j : ℕ}
  {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g}
  {v : ι → S.FanMap} {o : ι → Ribbon P.out S}
  (h : s.Brace D r K j bare M v o)
include h

private lemma watch : Watch s.wa P.t s.G P.face s.deck s.m s.width :=
  ⟨⟨h.act.sub, h.viable.fits, h.act.under, h.act.covers⟩, h.act.wide, h.act.ok⟩

variable [Serre.Available.{0}] (ig : Ignition D r c s.wa)
include ig

private lemma approvable (u : S.FanMap) :
    ∃ b : Ribbon P.out S, bare.Clear D r K P.t s.G j u b :=
  h.gate.serve ig.fuel u

variable {u : S.FanMap} {b : Ribbon P.out S}

private lemma backed (warm : s.wa.plate.Warm (W.bg.fuel S)) {m : Pantry g}
    (clear : m.Clear D r K P.t s.G j u b) : s.Beacon b := by
  obtain ⟨a,ha⟩ := Set.nonempty_Ioo.mpr (m.rate_pos D K)
  exact ⟨a, s.deck, P.funds s.wa.polished b
    (h.act.age h.viable.toFits warm) (clear.brilliance ig h.watch ha).lit⟩

private lemma visible (man : Manacle D s.wa) (i : ι) {y} (hy : 0 ≤ y) :
    s.Visible (o i) y := by
  have clear := h.clear i
  obtain ⟨a,ha⟩ := Set.nonempty_Ioo.mpr ((M i).rate_pos D K)
  obtain ⟨_, -, cut, _, ok⟩ := ig.fuel.issuer clear.valid.ordinary 0
  obtain ⟨_,az⟩ := clear.valid.ready (v i)
  have vest := clear.vested ig.fuel h.watch.toBerth cut ok az 1 ha
  exact (upper_live h.act.ne ha.1 hy).mono fun _ hx =>
    man.shown (h.watch.held clear.toCove) vest hx

private lemma compare (clear : bare.Clear D r K P.t s.G j u b)
    {y} (hy : 0 ≤ y) {i} (sub : (v i).Sub u) :
    Below s.station (s.badge b y) (s.badge (o i) y) := by
  filter_upwards [upper_live h.act.ne ((M i).rate_pos D K) hy,
    upper_live h.act.ne (bare.rate_pos D K) hy] with x hx hx'
  exact (h.clear i).quoin clear ig h.watch
    (fun z hz => (h.toll i z hz).trans (bare.L.toll_sub sub z)) hx hx'

variable [HaveLocale]

private lemma split (clear : bare.Clear D r K P.t s.G j u b) {u' b'}
    (clear' : bare.Clear D r K P.t s.G j u' b') (dj : Disjoint (u.coin P.l) (u'.coin P.l))
    {y} (hy : 0 ≤ y) :
    Below s.station ⊤ (s.badge b y ⊔ s.badge b' y) := by
  obtain ⟨uv, left, right, eqn, -⟩ := FieldSetup.FanMap.glue_coin_pair P.l u u' dj
  obtain ⟨_,both⟩ := h.approvable ig uv
  obtain ⟨_,ha⟩ := Set.nonempty_Ioo.mpr (bare.rate_pos D K)
  filter_upwards [upper_live h.act.ne ha.1 hy] with x hx
  exact (both.cloven clear clear' ig h.watch ⟨left, right, dj, eqn.symm⟩ ha hx).sup

private lemma span {y} (hy : 0 ≤ y) {a : Finset ι} {i} (hi : i ∉ a) :
    Below s.station ⊤ (s.badge (o i) y ⊔ meet a (fun j => s.badge (o j) y)) := by
  obtain ⟨u,sub,eqn,-⟩ := FieldSetup.FanMap.glue_coin P.l (fun j : a => v j)
    (fun _ _ n => h.disjoint (Subtype.val_injective.ne n))
  have dj : Disjoint ((v i).coin P.l) (u.coin P.l) := by
    rw [eqn, Set.disjoint_iUnion_right]
    exact fun j => h.disjoint (fun eq => hi (eq.symm ▸ j.property))
  obtain ⟨_,ci⟩ := h.approvable ig (v i)
  obtain ⟨_,ca⟩ := h.approvable ig u
  apply (h.split ig ci ca dj hy).trans
  refine Blo.sup_mono (h.compare ig ci hy (Set.Subset.refl _)) (Blo.le_meet fun j hj => ?_)
  exact h.compare ig ca hy (sub ⟨j,hj⟩)

/-- Joint actual session is pinned. -/
theorem pin (man : Manacle D s.wa) (warm : s.wa.plate.Warm (W.bg.fuel S)) :
    s.Pin o where
  wide := h.wide
  cuff := man.cuff (h.watch.held h.gate.toCove)
  lit := by
    obtain ⟨e, -⟩ := FieldSetup.FanMap.glue_coin P.l (fun j : Empty => j.elim)
      (fun i => i.elim)
    obtain ⟨_,clear⟩ := h.approvable ig e
    exact ⟨_, h.backed ig warm clear⟩
  beacon i := h.backed ig warm (h.clear i)
  visible i := h.visible ig man i
  bu hy _ _ hi := h.span ig hy hi

end Foyer.Brace
end OAI.NumberTheory.Langlands.LatticeModifications.Union
