module

public import OAI.NumberTheory.Langlands.LatticeModifications.LucentLight
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Engine
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Balcony
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Span
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.TillBank

/-!
# Packed billing service
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

open Sky MeasureTheory
variable {o : Venue K} {f : Flight o} {A B : ℝ}

local notation "P₀" => P.outer I
local notation "v₀" => v.outer V
local notation "P₁" => deck (P.outer I)
local notation "v₁" => high (v.outer V)
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable [(V.prod U).CI]
variable {X Y Z : Estate C V P v K F}


variable {Q : Aperture ι} {L : Set Tolerance}

omit [(V.prod U).CI] in
lemma negativeStand {s} (hs : X.Couple Y Z s)
    (hf : ∀ t ∈ L, Frame o.z Q t (fun _ : Unit => X) (fun _ => Y) Z (fun _ => s))
    {D} (x : Stand f X A) (y : Stand f Y B) (z : Stand f Z D) (h : D = A+B)
    (a : X.Switch) (b : Y.Switch) (c : Z.Switch)
    (j : a.gain.Feeds b.gain c.gain) :
    (x.screen a).Splits (y.screen b) (z.screen c) (trio a b c s j).ram ∧
    ∀ t ∈ L, (x.screen a).Single (y.screen b) (z.screen c)
      (trio a b c s j).ram (o.shape Q) t := by
  subst D
  exact ⟨trio_splits _ _ _ _ hs .., fun t ht => trio_single hs (hf t ht) x y z a b c j⟩

open Balcony
variable [TangentAPI.{u}] (f : Flight o)

lemma negatives {s} (hs : X.Couple Y Z s)
    (hf : ∀ t ∈ L, Frame o.z Q t (fun _ : Unit => X) (fun _ => Y) Z (fun _ => s))
    (x : (o.window X).Ticket) (y : (o.window Y).Ticket) (z : (o.window Z).Ticket)
    (h : z.B = x.B + y.B) (j : x.a.gain.Feeds y.a.gain z.a.gain)
    (hw : (Reservation.letter x).Writes (Reservation.letter y) (Reservation.letter z)
      ((s.outer V).watt x.a y.a z.a j)) :
    Sliver.Negatives (o.shape Q) L ((s.outer V).watt x.a y.a z.a j)
      (screen x f) (screen y f) (screen z f) := by
  intro a b c k
  dsimp only
  rw [powered,powered,powered]
  obtain ⟨_,_,m⟩ := (hw.up.play a b c k).express
  let j' := feed x.a y.a z.a j
  have base := negativeStand hs hf ((watch x).stand f) ((watch y).stand f) ((watch z).stand f) h
    (series (tower x.a) a) (series (tower y.a) b) (series (tower z.a) c) (cascadeFeed j' k)
  unfold trio at base
  erw [watt_series] at base
  exact ⟨m.splits _ _ _ base.1, fun t ht => m.single _ _ _ base.1 (base.2 t ht)⟩

def buildLamp (g : Flight o) : Lamp C V P v K F o.z Q where
  window := o.window
  density _ := rfl
  welcome := o.welcome
  pair := o.window_pair
  bank := Venue.bank
  light := { W := W, e := e, Q := o.shape Q }
  photos _ := {
    screen := fun r => screen r g
    u := fun r => Balcony.u r g
    B := fun r => cap r g
    shows := fun r => shows r g }
  snap hs hf x y z hx hy h ha j hp :=
    negatives g hs hf x y z h j (Reservation.writes x y z (o.window_pair hs) hx hy h ha j hp)

omit [Serre.Available] in
public theorem lampBuild : LampAPI.{u} where
  openLamp valid z hz _ _ _ _ := by
    obtain ⟨g,-⟩ := Flight.exists_good (⟨valid, _, hz⟩ : Venue _)
      (fun _ => True) (Eventually.of_forall fun _ => trivial)
    exact ⟨buildLamp g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
