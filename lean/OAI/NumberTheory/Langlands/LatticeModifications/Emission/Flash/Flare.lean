module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Flash: control of arrows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
open Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {A : I → Heart} {b : U.Branch V} {B : J → Heart}
variable {F : Flash A b B}

local notation "P" => Heart.plan U A
local notation "Q" => Heart.plan V B
local notation "N" => Heart.plan U (fun i => Heart.step (b.over i) B)
local notation "Z" => Heart.plan (U.bind b.over) (fun ij => B (Sigma.snd ij))

namespace Place

variable {X Y : ∀ i, (A i).C} {X' Y' : ∀ j, (B j).C}
variable (x : F.Place X X') (y : F.Place Y Y')

/-- Arrow on the left. -/
def lmap (_ : F.Place X X') (_ : F.Place Y Y')
    (hx : (P).ok X) (hy : (P).ok Y) (f : ∀ i, Mor (X i) (Y i)) :=
  F.left.map ((P).map ((P).obj _ hx) ((P).obj _ hy) f)

/-- Arrow on the right. -/
def rmap (hx : (P).ok X) (hy : (P).ok Y) (g : ∀ j, Mor (X' j) (Y' j)) :=
  (right b B).map ((Q).map ((Q).obj _ (x.ok' hx)) ((Q).obj _ (y.ok' hy)) g)

abbrev Midd (i : I) := ∀ j, Mor ((x.row i).val j) ((y.row i).val j)

/-- Match of fractions at a placement. -/
def Sail (f : ∀ i, Mor (X i) (Y i))
    (p : ∀ j, Mor (X' j) (X' j)) (g : ∀ j, Mor (X' j) (Y' j)) : Prop :=
  ∀ᶠ i in U.f, ∃ (q : x.Midd x i) (w : x.Midd y i),
    (x.row i).clasp.Sail (y.row i).clasp (f i) q w ∧
    (∀ᶠ j in (b.over i).f, q j ≍ p j) ∧ (∀ᶠ j in (b.over i).f, w j ≍ g j)

/-- Match of arrows. -/
def Rel (f : ∀ i, Mor (X i) (Y i)) (g : ∀ j, Mor (X' j) (Y' j)) : Prop :=
  ∀ᶠ i in U.f, ∃ w : x.Midd y i,
    (x.row i).clasp.Rel (y.row i).clasp (f i) w ∧
    ∀ᶠ j in (b.over i).f, w j ≍ g j

variable (hx : (Heart.plan U A).ok X) (hy : (Heart.plan U A).ok Y)

/-- Lift from the left to the nested step. -/
def lift (f : ∀ i, Mor (X i) (Y i)) : Mor (x.mid hx) (y.mid hy) :=
  (N).map (x.mid hx) (y.mid hy)
    (fun i => (x.row i).clasp.lift (y.row i).clasp (f i))

def via (w : ∀ i, x.Midd y i) : Mor (x.mid hx) (y.mid hy) :=
  (N).map (x.mid hx) (y.mid hy)
    (fun i => (x.row i).clasp.map (y.row i).clasp (w i))

theorem lift_eq (f) :
    x.lift y hx hy f =
      (x.up hx).inv ≫ₐ F.loft.map ((P).map _ _ f) ≫ₐ (y.up hy).hom := by
  rw [loft_map]
  unfold up
  simp only [ULPlan.iso]
  rw [← ULPlan.map_seq, ← ULPlan.map_seq]
  rfl

theorem lift_fl (f) :
    (x.iso hx).inv ≫ₐ x.lmap y hx hy f ≫ₐ (y.iso hy).hom =
      (x.down hx).inv ≫ₐ (fl b B).map (x.lift y hx hy f) ≫ₐ (y.down hy).hom := by
  simp only [lift_eq, iso, AF.map_seq, IsoA.trans, Mor.seq_assoc]
  rfl

omit [Serre.Available] in
theorem switch_seq {C : Ac} {X Y S T : C} {f : Mor X Y} {g : Mor S T}
    (h : X = S) (h' : Y = T) (e : f ≍ g) :
    switch X S ≫ₐ g = f ≫ₐ switch Y T := by
  subst h h' e
  simp

theorem via_fl (w : ∀ i, x.Midd y i) (g : ∀ j, Mor (X' j) (Y' j))
    (h : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, w i j ≍ g j) :
    x.rmap y hx hy g =
      (x.down hx).inv ≫ₐ (fl b B).map (x.via y hx hy w) ≫ₐ (y.down hy).hom := by
  rw [← (x.down hx).hom_isIso.cancel_left, raₐ% IsoA.hom_inv]
  unfold rmap right
  rw [UFrame.Reindex.ranked_map]
  have e : (fl b B).map (x.via y hx hy w) =
      (Z).map _ _ (fun ij => w ij.1 ij.2) :=
    U.rankedFlat_map b.over (fun _ j => (B j).C) (x.mid hx) (y.mid hy) w
  rw [e]
  simp only [down,Mor.IsIso.iso]
  erw [← ULPlan.map_seq, ← ULPlan.map_seq]
  apply ULPlan.map_congr_ae
  apply U.eventually_bind.mpr
  filter_upwards [h,x.eq,y.eq] with i hi hx hy
  filter_upwards [hi,hx,hy] with j hj hx hy
  exact switch_seq hx hy hj

variable {x y} {f : ∀ i, Mor (X i) (Y i)} {p : ∀ j, Mor (X' j) (X' j)}
variable {g : ∀ j, Mor (X' j) (Y' j)}

/-- Fraction comparison in the combined step. -/
theorem Sail.eq (h : x.Sail y f p g) :
    (x.rmap x hx hx p).IsIso ∧
    x.rmap x hx hx p ≫ₐ (x.iso hx).inv ≫ₐ x.lmap y hx hy f ≫ₐ (y.iso hy).hom =
      x.rmap y hx hy g := by
  obtain ⟨q,h⟩ := U.eventually_exists.mp h
  obtain ⟨w,h⟩ := U.eventually_exists.mp h
  have el : x.via x hx hx q ≫ₐ x.lift y hx hy f = x.via y hx hy w := by
    unfold via lift
    rw [← ULPlan.map_seq]
    exact (N).map_congr_ae _ _ (h.mono fun _ hi => hi.1.eq)
  rw [lift_fl, via_fl _ _ _ _ q p (h.mono fun _ hi => hi.2.1),
    via_fl _ _ _ _ w g (h.mono fun _ hi => hi.2.2)]
  refine ⟨(x.down hx).inv_isIso.seq (.seq ?_ (x.down hx).hom_isIso), ?_⟩
  · exact (fl b B).map_isIso ((N).map_isIso _ _ (h.mono fun _ hi => hi.1.isIso))
  · rw [Mor.seq_assoc, Mor.seq_assoc, raₐ% IsoA.hom_inv, ← el, AF.map_seq, Mor.seq_assoc]

/-- Arrow comparison in the combined step. -/
theorem Rel.eq (h : x.Rel y f g) :
    x.lmap y hx hy f ≫ₐ (y.iso hy).hom =
      (x.iso hx).hom ≫ₐ x.rmap y hx hy g := by
  obtain ⟨w,h⟩ := U.eventually_exists.mp h
  have el : x.via y hx hy w = x.lift y hx hy f :=
    (N).map_congr_ae _ _ (h.mono fun _ hi => hi.1)
  rw [← (x.iso hx).inv_isIso.cancel_left, raₐ% IsoA.inv_hom,
    lift_fl,via_fl _ _ _ _ w g (h.mono fun _ hi => hi.2), el]

end Place
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
