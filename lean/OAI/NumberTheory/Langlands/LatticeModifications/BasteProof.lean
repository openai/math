module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Baste
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Gallery
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Overhang
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.QuietBook
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-! # Pull silence along a trip -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory _root_.Filter
variable {ι κ : Type} [Finite κ] {L : Lab ι} {M : Lab κ}

lemma Shows.silent {V W : Lab.Venue M} {G : V.C ⟶ W.C} {s x}
    (v : V.Staffed) (w : W.Staffed) (d : Shows G s) (h : W.P.Silent x) :
    V.P.Silent x :=
  Chart.Quiet.pull (p := .id κ) h v.bench w.bench (Route.enters_id _).toSafe
    (fun _ hz => (d hz).quotes v.bench w.bench hz hz)

variable {m : Seal.Mode} {p : Route ι κ}
  {A B : Scene L} {X : Gadget A M} {Y : Gadget B M} {x : κ → ℝ}

lemma Fly.silent {f r} (d : Fly m p X Y f r) : Y.V.P.Silent x → X.V.P.Silent x := by
  induction d with
  | nil => exact id
  | forth h =>
    obtain ⟨_,showing⟩ := h.showF
    exact showing.silent h.left.license.toStaffed h.right.license.toStaffed
  | back h =>
    obtain ⟨_,showing⟩ := h.showF
    exact Shows.silent h.right.license.toStaffed h.left.license.toStaffed
      (fun _ hz => (showing hz).inv)
  | trans _ _ i j => exact i ∘ j

lemma Trip.silent [BookLaw] {I : Type} {U : UFrame I} {C : I → Scene L}
    {Z : ∀ i, Gadget (C i) M} {f r}
    (d : Trip m p X U Z f r)
    (h : ∀ᶠ i in U.f, (Z i).V.P.Silent x) : X.V.P.Silent x := by
  obtain ⟨_,_,_,_,_,_,_,go,scan,_⟩ := d
  obtain ⟨_,showing⟩ := scan.showG
  have paid := scan.right.target
  exact go.silent (showing.silent scan.left.license.toStaffed paid.mix
    (paid.stock.inPrint.silent tendsto_const_nhds (v := x) (h.mono fun _ h _ => h)))

end OAI.NumberTheory.Langlands.LatticeModifications.BP

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply Emission Rush XP Moray Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}
  [W.Installed] [W.Equipped] [Desk W] [Gusts W]
  [Dust.ChartKit] [RankQuotients.{0}] [PyreLaw] [BookLaw]
  {D : Daylight S} {r : Reservoir} {c : Census}

lemma baste_of (p : Port W D r c)
    (sage : ∀ {P : Pulp W}, P.Viable →
      ∀ {g : Rise P.l Unit} {M : Pantry g} {G : Face}, G ⊆ P.face →
      ∀ {K j f o}, M.Clear (o := P.out) D r K P.t G j f o →
      ∀ {a}, a ∈ Set.Ioo 0 (M.rate D K) → ∀ m, P.Sage G a o m) :
    Baste W D r where
  rank := by
    intro P v _ _ G ne _ _ _ _ h _ ha _ _ _ _ _ _ far _ fit mode _ hx
    have path := (h.stairs (p _) v.toFits _ ha).gallery v.duty v.duty.gust
    apply (path.trip v.duty far ne fit mode mode).silent
    refine (far.lim.eventually (eventually_ge_atTop (1:ℝ))).mono fun _ hw => ?_
    exact sage v (Pulp.rankDeck fit ne).sub h ha mode _ hw _ hx

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
