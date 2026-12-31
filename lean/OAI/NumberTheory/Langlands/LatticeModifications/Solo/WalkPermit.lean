module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Invitation
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Punch.Landing
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise

/-!
# Walking from an appointment pad

Includes the case of walking to a pad with *more* colors (to have
a proxy reading on a richer palette).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel _root_.CategoryTheory DG
set_option autoImplicit false

section Low

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {I : Type} {S : Theme I} (x : Years K S) (U : UFrame I)
  (p : x.Buttons) (s : ℕ → ℕ)
  (A : S.Patch) (g F : Face)

/-- Gap transport (including along a price itself read through an arbitrary
second arrow; e.g., palette entry). -/
structure GapTour (t : Narrow x) : Prop where
  gap {i j : S.Pad U} (hi : A.Fits ⊤ g F i) (hj : A.Fits ⊤ g F j) (le : i.tempo ≤ j.tempo)
      {c : Seal.Mode} (up : c.up) {y : ℚ} (hy : 0 ≤ y)
      {w : (x.scene U g i.data).seed.Obj} (ord : Ordinary w)
      {C : DGCat.{0}} [Stable C]
      (e : (x.venue U c g j.data).C ⟶ C)
      {χ : C.Obj → ℂ} (charge : IsCharge (C := C.triCat) χ) :
    ∃ v : (x.scene U g j.data).seed.Obj, Ordinary v ∧
      Oriel.gap x U p s c g i.data w (brow t i.data y)
        (χ ∘ ((bareDepot K c).walk x A g F i j ≫ e).obj) =
      Oriel.gap x U p s c g j.data v (brow t j.data y) (χ ∘ e.obj)

structure BareTour : Prop where
  reach {i : S.Pad U} (hi : A.Fits ⊤ g F i)
      {g' : Face} (sub : g' ⊆ F) :
    ∃ j : S.Pad U, A.Fits ⊤ g' F j ∧ i.tempo = j.tempo
  staffed {i : S.Pad U} (hi : A.Fits ⊤ g F i) (c : Seal.Mode) :
    (x.venue U c g i.data).Staffed
  passport {i j : S.Pad U} (hi : A.Fits ⊤ g F i) (hj : A.Fits ⊤ g F j) (le : i.tempo ≤ j.tempo)
      (c : Seal.Mode) :
    (x.venue U c g i.data).Passport (x.venue U c g j.data)
      (.id _) 1 ((bareDepot K c).walk x A g F i j)

end Low

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]
  {W : Palace S}

abbrev Pulp.ActPad (P : Pulp W) :=
  (P.script.theme Index).Pad frame

lemma Pulp.fits_act {P : Pulp W} {G : Face} (ne : G.Nonempty)
    {H} (h : 1 ≤ H)
    {i : P.ActPad} (fit : (P.target Index).Fits ⊤ G P.face i) :
    P.ActDeck G {i.card} i.data (fun _ => H) :=
  ⟨onDeck fit ne,fit.works,.of_forall fun _ => h⟩

variable [Reamp.{0}] [Serre.Available.{0}]
  (W : Palace S) [W.Installed]

structure WalkPermit (D : Daylight S) (r : Reservoir) : Prop where
  width_tour {P : Pulp W} (v : P.Viable) {G : Face} (ne : G.Nonempty) (sub : G ⊆ P.face)
      {H} (h : 1 ≤ H) :
    BareTour ((P.film P.pol).years (fun _ => H)) frame (P.target Index) G P.face
  width {P : Pulp W} (v : P.Viable) {G : Face} (ne : G.Nonempty) (sub : G ⊆ P.face)
      {H} (h : 1 ≤ H)
      {g : Rise P.l Unit} {M : Pantry g}
      {K j f o} (clear : M.Clear (o := P.out) D r K P.t G j f o)
      {a} (ha : a ∈ Set.Ioo 0 (M.rate D K)) :
    GapTour ((P.film P.pol).years (fun _ => H)) frame
      ((P.plate P.pol).buttons (fun _ => H)) P.degree (P.target Index) G P.face
      (P.lights P.pol o (fun _ => H))
  rank {P : Pulp W} (v : P.Viable) {G : Face} (ne : G.Nonempty) (sub : G ⊆ P.face)
      {I : Type} (U : UFrame I)
      {g : Rise P.l Unit} {M : Pantry g}
      {K j f o} (paid : P.Punch D r M K G j f o)
      {a} (ha : a ∈ Set.Ioo 0 (M.rate D K)) :
    GapTour (P.seat.years I) U (P.seat.dials I) P.degree
      (P.patch I) G P.face (P.seat.lights o I)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
