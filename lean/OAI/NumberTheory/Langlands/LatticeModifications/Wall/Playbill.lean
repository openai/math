module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleRedeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Captain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Feature

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Film _root_.Filter _root_.Topology Euler Wall Wall.Ordnance
open scoped CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}
    {X : A.Rig} {Y : B.Rig}
    {x : b.shelf.Active X} {y : d.shelf.Active Y}

namespace Wall.Ordnance.Offer

variable {w : A.Offer σ} {P K v} (a : w.Serve P K v f d y)

def tickets (c) := plate a c chip

lemma tickets_mem (c) : tickets a c ∈ boxOffice (d.q Y) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (chip_mem (a _).eligible)

lemma kiosk_tickets {F : Matinee d} (g : F.Valid) (c) :
    g.kiosk y (tickets a c) = plate a c (F.showAt Y) := by
  simp [tickets,plate,Matinee.Valid.chip_kiosk]

lemma tickets_apply (c) (m) : tickets a c m = plate a c m.eval := by
  simp [tickets,plate,Finset.sum_apply,chip]

end Wall.Ordnance.Offer

namespace Wall.WT
open AG Space ChartBook

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    {D : Dial S σ} {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}

namespace Compact
variable (h : Compact A D i j e)
include h

lemma tickets {a} {x : Input S i a} (u : Plan A D i j e x)
    {P K v} (m : u.offer.Menu P K v)
    (c) {s : (A.alcove D).Spot → ℂ}
    (rep : measure A D i j e (MarkCH.inject A.D.stepRep x (P.step c)) = s) :
    ∀ᶠ X : A.Rig in atTop, ∀ {x : (A.alcove D).shelf.Active X}
      (l : u.offer.House P K v (A.alcove D) x), snapshot s x = Offer.tickets l c := by
  filter_upwards [h.reads u m c rep] with X g x l
  exact funext fun t => (g l t).trans (Offer.tickets_apply ..).symm

lemma purse_inject {a} (x : Input S i a) (z) :
    measure A D i j e (MarkCH.inject A.D.stepRep x z) ∈ (A.alcove D).purse := by
  obtain ⟨u⟩ := h.plans x
  obtain ⟨P,c,rfl,m⟩ := h.menus u z
  refine ⟨?_,h.stable_inject x _⟩
  intro s rep
  filter_upwards [h.tickets u m c rep,h.cooks u m] with X g k y
  obtain ⟨l⟩ := k y
  rw [g l]
  exact Offer.tickets_mem l c

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

theorem purse (z) :
    measure A D i j e z ∈ (A.alcove D).purse := by
  have g : (A.alcove D).purse.mkQ ∘ₗ measure A D i j e = 0 :=
    MarkCH.inject_ext _ fun _ x w => (Submodule.Quotient.mk_eq_zero _).mpr
      (h.purse_inject x w)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun g z)

theorem feature_step [R.Valid] {F : Matinee (A.alcove D)}
    (g : (A.alcove D).Scaffold)
    (room : Chamber A D i j e ((charged R).sign A D i j e))
    (v : F.Valid) (C : Canvas A.D) {a} (x : Input S i a) (z) :
    v.redeem (measure A D i j e (MarkCH.inject A.D.stepRep x z)) =
      feature C ((charged R).sign A D i j e) F (MarkCH.inject C.rep x (C.embark z)) := by
  obtain ⟨u⟩ := h.plans x
  have p := h.purse_inject x z
  obtain ⟨P,c,rfl,m⟩ := h.menus u z
  generalize rep : measure A D i j e _ = w at p
  induction w using Germ.inductionOn with | _ s =>
  let := g.ample
  obtain ⟨X,x,r,t,k⟩ := (g.active.and ((redemption g s p).and
    ((h.tickets u m c rep).and (h.cooks u m)))).exists
  obtain ⟨l⟩ := k x
  rw [r x v,t l,Offer.kiosk_tickets,room.feature_menu C v u.paid m l]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact
