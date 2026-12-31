module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Brace
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.ManacleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Blo.Lattice

/-!
# Pinning a joint actual ribbon

Years as in a Foyer. All assertions about plates tested at high positive
widths. The join is **literal** in actual opals, before scalar windows or
reading billed inclusions. We have to prove the meet-of-plates description
for this generic join, not merely use the meet as a prescription.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT Oriel

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

namespace Foyer
variable (s : Foyer P I)

abbrev δ := slitScalars s.wa s.m s.H

/-- Full plate pushed to a scalar slit (parameter t is depth removed from H). -/
abbrev slit (o : Ribbon P.out S) (y : ℚ) (t : ℝ) : Plate s.lamps :=
  plateS s.wa s.m s.H t (fun _ => o) y

abbrev image (t : ℝ) : Plate s.lamps := Plate.push ⊤ (s.δ t)

/-- Accuracy condition for an actual ribbon at this yaw, as required
at high total widths. Used with a Cuff. -/
def Visible (o : Ribbon P.out S) (y : ℚ) : Prop :=
  ∀ᶠ x in upper s.G, Shown s.wa s.U s.G s.m x (fun _ => o) y

/-- This ribbon has an activated torch at some aperture. -/
def Beacon (o : Ribbon P.out S) : Prop :=
  ∃ a, (s.torch o).Backed s.U s.G a s.m s.buttons (fun _ => S.clock.totalDim)

/-- Joint activation properties needed from geometry. No activation of
a horizontal *torch* required at the joint ribbon itself. -/
structure Pin (o : ι → Ribbon P.out S) : Prop where
  wide : 1 ≤ s.H
  cuff : Cuff s.wa s.U s.G s.m
  lit : ∃ b, s.Beacon b
  beacon (i : ι) : s.Beacon (o i)
  visible (i : ι) {y} : 0 ≤ y → s.Visible (o i) y
  /-- Split condition. -/
  bu {y} : 0 ≤ y → ∀ {a : Finset ι} {i}, i ∉ a →
    Below s.station ⊤ (s.badge (o i) y ⊔ meet a (fun j => s.badge (o j) y))

lemma badge_zero (b d) : s.badge b 0 = s.badge d 0 := rfl

lemma slit_start (b y) : s.slit b y 0 = s.badge b y :=
  plateS_zero s.wa s.m s.H (fun _ => b) y

variable {s}

private lemma twin {p q : Plate s.lamps}
    (h : ∀ᶠ x in upper s.G, OrdLE s.station x p q ∧ OrdLE s.station x q p) :
    Twin s.station p q :=
  ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩

namespace Pin

variable {o : ι → Ribbon P.out S} (p : s.Pin o) {y : ℚ}
include p

lemma bottom_visible (y) : s.Visible ⊥ y :=
  .of_forall fun x => p.cuff.bottom x y

lemma bottom_badge (y) : Twin s.station (s.badge ⊥ y) ⊤ :=
  ⟨Blo.top, .of_forall fun x => p.cuff.empty x s.H y⟩

lemma zero_badge (b) : Twin s.station (s.badge b 0) ⊤ := by
  rw [s.badge_zero b ⊥]
  exact p.bottom_badge _

lemma sup_visible {b d} (hb : s.Visible b y) (hd : s.Visible d y) :
    s.Visible (b ⊔ d) y := by
  filter_upwards [hb, hd] with x xb xd using p.cuff.sup xb xd

lemma sup_badge {b d} (hb : s.Visible b y) (hd : s.Visible d y)
    (h : Below s.station ⊤ (s.badge b y ⊔ s.badge d y)) :
    Twin s.station (s.badge (b ⊔ d) y) (s.badge b y ⊓ s.badge d y) := by
  apply twin
  filter_upwards [hb, hd, h] with x xb xd split
  exact (p.cuff.joint xb xd split).symm

lemma joint_visible (hy : 0 ≤ y) (a : Finset ι) : s.Visible (a.sup o) y := by
  classical
  induction a using Finset.induction_on with
  | empty => exact p.bottom_visible y
  | @insert i a _ ih =>
    rw [Finset.sup_insert]
    exact p.sup_visible (p.visible i hy) ih

/-- Full plate of the raw joint ribbon is equivalent to the meet. -/
lemma joint_badge (hy : 0 ≤ y) (a : Finset ι) :
    Twin s.station (s.badge (a.sup o) y) (meet a (fun i => s.badge (o i) y)) := by
  classical
  induction a using Finset.induction_on with
  | empty => exact p.bottom_badge y
  | @insert i a hi ih =>
    rw [Finset.sup_insert, meet_insert]
    have split := (p.bu hy hi).trans (Blo.sup_mono Blo.refl ih.2)
    exact (p.sup_badge (p.visible i hy) (p.joint_visible hy a) split).trans
      (Blo.inf_twin (.refl _) ih)

variable {t : ℝ}

lemma slit_knot {b} (h : s.Visible b y) (ht : t ∈ Set.Ico 0 s.H) :
    Twin s.station (s.slit b y t) (s.badge b y ⊓ s.image t) := by
  apply twin
  filter_upwards [h] with x hx using p.cuff.knot hx ht.1 ht.2

lemma zero_image (b) (ht : t ∈ Set.Ico 0 s.H) :
    Twin s.station (s.slit b 0 t) (s.image t) :=
  (p.slit_knot (p.bottom_visible 0) ht).trans
    ⟨Blo.snd, Blo.le_inf (Blo.top.trans (p.bottom_badge 0).2) Blo.refl⟩

/-- Joint through slit. Intersect with `image` for empty plaques as well. -/
lemma joint_slit (hy : 0 ≤ y) (ht : t ∈ Set.Ico 0 s.H) (a : Finset ι) :
    Twin s.station (s.slit (a.sup o) y t)
      (s.image t ⊓ meet a (fun i => s.slit (o i) y t)) := by
  have full := p.joint_badge hy a
  have knot (i) := p.slit_knot (p.visible i hy) ht
  apply (p.slit_knot (p.joint_visible hy a) ht).trans
  constructor
  · refine Blo.le_inf Blo.snd <| Blo.le_meet fun i hi => ?_
    exact (Blo.inf_mono (full.1.trans (Blo.meet_le hi)) Blo.refl).trans (knot i).2
  · refine Blo.le_inf (Below.trans ?_ full.2) Blo.fst
    refine Blo.snd.trans <| Blo.meet_mono fun i _ => ?_
    exact (knot i).1.trans Blo.fst

end Pin

lemma depth_mem {d} (hd : d ∈ Set.Ioc 0 s.H) : s.H - d ∈ Set.Ico 0 s.H :=
  ⟨sub_nonneg.mpr hd.2, sub_lt_self _ hd.1⟩

end Foyer
end OAI.NumberTheory.Langlands.LatticeModifications.Union
