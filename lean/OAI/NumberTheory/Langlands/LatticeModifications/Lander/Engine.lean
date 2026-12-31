module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Toolbelt
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Thermostat
import OAI.NumberTheory.Langlands.LatticeModifications.Views

/-!
# A family of stoves from the harbor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Vacuum Filter Emission Costume Kiln
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {P : Plate l E s} {q : Fuel}
  {I : Type} {U : UFrame I}
variable {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
  {m : T.Records} {f h g : Face} {r : I → Schedule S.clock}
  {c : Cruise P x v m y} {t : Terrain l y} {B : ℝ} {R : Tray} {tray : I → Tray}

namespace Cruise

variable (c : Cruise P x v m y)

open Classical in
def depot (i) : Mirror.Depot ((x i).socket (v i)).palet :=
  if h : c.Docked i then h.choose else bazaar _

@[instance_reducible]
def stove (i : I) : Stove where
  K := K
  N := (x i).B.N
  C := ((x i).socket (v i)).H.C
  G := ((x i).socket (v i)).palet
  D := c.depot i
  F := (x i).wire
  ι := c.J i
  V := c.W i
  A j := (P.win.locker (c.width ⟨i,j⟩)).gear
  J _ := P.actor.wire
  m := E.mill (m.tray i)
  g := (x i).chart (m i)
  h j := P.actor.chart (c.record ⟨i,j⟩)
  view A := if A = ∅ then fun _ => ⊥ else c.view i A

end Cruise

/-- Press tracks the whole inventory. -/
def SeeAll (s : Stove) (R : Tray) : Prop :=
  ∃ M : s.Press, ∀ A, A ⊆ R.badges → M.View _ (s.ker A) (s.view A)

namespace Cruise

private lemma kernel_empty {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
    {G : Palet N C} {X Y : N} {f : Mor X Y} (z : f.IsIso) :
    G.comap f ⊥ = ⊥ := by
  rw [Palet.comap,Mor.pull_bot]
  exact (G.ev.map_isIso z).monic.ker

private lemma gazes {i} (h : c.Docked i) (mask : (m.tray i).badges = R.badges)
    (bot : (c.stove i).ker ∅ = ⊥) :
    (c.stove i).D.Ready ∧ SeeAll (c.stove i) R := by
  have p : ∃ _ : (c.depot i).Ready, ∃ M : (c.stove i).Press,
      ∀ A, A ⊆ (m.tray i).badges → M.View _ ((c.stove i).ker A) (c.view i A) := by
    unfold stove
    rw [depot,dite_eq_left h]
    exact h.choose_spec
  obtain ⟨r,M,q⟩ := p
  refine ⟨r,M,fun A s => ?_⟩
  change M.View _ _ (if _ then _ else _)
  split
  · subst A
    rw [bot]
    exact M.view_bot _
  · exact q A (mask.symm ▸ s)

namespace Excursion

variable (z : LaneRace U m h R tray)
  (j : c.Excursion q U R.badges f h r B t)
  (o : Hotel P q)
  (src : ∀ i, (x i).Ready)
  (market : ∀ i, ((x i).socket (v i)).palet.Market)

include z j o src market in
lemma burns (g : Face) :
    ∀ᶠ i in U.f, (c.stove i).Burns (R.shelf g) ∧ SeeAll (c.stove i) R := by
  filter_upwards [z.sound,z.mask,j.docked,U.eventually_bind.mp j.sound]
    with i ok mask d ae
  have valid := (src i).valid _ ok
  have lit := o.costumer.mill ok.names
  obtain ⟨ready,see⟩ := gazes d mask (kernel_empty valid.quotient.empty)
  refine ⟨?_,see⟩
  have e : (R.shelf g).inventory = (m.tray i).badges := mask.symm
  constructor
  · exact market _
  · exact ready
  · exact fun _ => (o.general.ready _).on
  · rw [e]
    exact lit.valid
  · rw [e]
    exact lit.heated
  · rw [e]
    exact valid.quotient
  · rw [e]
    exact chart_light o.costumer (src i).toStaffed ok.names
  · rw [e]
    exact valid.signed
  · rw [e]
    change Dust.Weave.Firm _ _ ((x i).socket (v i)).palet.counter
    rw [counter_socket]
    exact (src i).firm _ ok (v i)
  · rw [e]
    exact ae.mono fun _ b => (o.ready.valid _ b).quotient
  · intro k
    rw [e]
    intro H s
    exact ((o.general.ready _).rank _).trans
      (chart_light (a:=c.record ⟨i,k⟩) o.costumer o.ready.toStaffed ok.names H s)
  · obtain ⟨M,p⟩ := see
    refine ⟨M,fun {A} h => p A ?_⟩
    rcases h with ⟨_,u⟩|u <;> exact u.sub

variable {d : ℕ} {s' : I → RateCard} {D : Dial} {u : Volume}
    (rtn : Return c U R g d s' D u)

include j o rtn in
lemma gap {A} (a : A ⊆ R.badges) :
    AtMost (era U c.stove) (fun w => (c.stove w.1).error A w.2 / (s' w.1).unit A) 0 := by
  intro ε p
  rcases A.eq_empty_or_nonempty with eq | ne
  · subst A
    filter_upwards [j.sound] with w ok
    have e : (c.stove w.1).actual w.2 ∅ = ⊥ := kernel_empty (o.ready.valid _ ok).quotient.empty
    have b : (c.stove w.1).view ∅ w.2 = ⊥ := by simp [stove]
    rw [Stove.error,e,b,dist_self,zero_div,zero_div,zero_add]
    exact p.le
  have l := (rtn.small A a ne).eventually (gt_mem_nhds p)
  filter_upwards [l,j.wide] with w k wide
  have b : (c.stove w.1).view A w.2 = c.view _ A w.2 := by simp [stove,ne.ne_empty]
  have e : ((c.stove w.1).A w.2).c.W = c.width w := o.general.width (one_pos.trans_le wide)
  rw [Stove.error,b,e,zero_add]
  exact k.le

include z j o src market rtn in
lemma baked : Baked U (R.shelf g) D s' c.stove u :=
  ⟨(burns z j o src market _).mono (fun _ => And.left),
    fun h => gap j o rtn (by rcases h with ⟨_,q⟩|q <;> exact q.sub),
    rtn.toast.steam⟩

end Excursion
end Cruise
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
