module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup.Builders
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Inlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Diction
public import OAI.NumberTheory.Langlands.LatticeModifications.Seaboard.IntegralAt
import OAI.ArithmeticGeometry.Langlands.CpUnram.LiftWitt
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Glove
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Cohort

/-!
# Coastal exhibits

Simultaneous arithmetic scope for horizontal comparisons.
A coastal exhibit is unmasked, inlaid from the splitter,
and its market is simultaneously framed.

Also supplies coastal builders, notably using any marker
over the ring of integers at the donor places.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

section
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {R : Type}

namespace Billet.Exhibit

variable {L : Lineup W R} {m : L.Seal}

structure Coastal (e : Exhibit L m) : Prop where
  inlay : ∃ i : e.A →+* S.E, ∀ d, S.Inlay (L.donor d).l i (e.map d)
  mask (d) : e.mask d = 1
  white {y} : y ∈ e.market → ∃ h, MGL.toAuto h = y ∧
    ∀ d, MGL.primePart (L.donor d).p h = 1

end Billet.Exhibit

end

variable {A : Type} [CommRing A]

namespace FieldSetup.Scope

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : Nat.Primes}

/-- Reduction to Witt constants via the scope's embedding. -/
def Splashes (l : S.Scope p) (i : A →+* S.E) (f : A →+* WittVector p.val l.ground.k) : Prop :=
  ∀ x, CpUnram.theta p (Laurent.of (f x)) = algebraMap (QpBar p) _ (l.τ (i x))

variable {l : S.Scope p} {i : A →+* S.E} {f : A →+* WittVector p.val l.ground.k}

lemma Splashes.unique {g} (h : l.Splashes i f) (h' : l.Splashes i g) : f = g :=
  RingHom.ext fun x => Laurent.of_injective
    ((CpUnram.theta p).injective ((h x).trans (h' x).symm))

variable [HaveBridge]

open scoped Laurent.PAdic in
lemma splashes (h : S.Velvet l i) : ∃ f, l.Splashes i f := by
  obtain ⟨κ,hκ⟩ := l.bridge.compatible
  have (x : A) : ∃ w, Laurent.of w = κ (i x) := by
    rw [← Laurent.fil_zero_iff, Laurent.fil_iff_norm_le,
        Laurent.radius_coe, neg_zero, zpow_zero,
        ← CpUnram.norm_theta, hκ, norm_algebraMap, norm_one, mul_one, l.norm]
    exact h x
  choose f e using this
  refine ⟨{
    toFun := f
    map_zero' := ?_
    map_one' := ?_
    map_add' := ?_
    map_mul' := ?_
  }, fun x => (congrArg (CpUnram.theta p) (e x)).trans (hκ _)⟩
  all_goals intros; apply Laurent.of_injective; simp [e]

lemma Splashes.inlay (hs : l.Splashes i f) (h : S.Velvet l i) :
    S.Inlay l i ((Locker.paint l.field).comp f) := by
  obtain ⟨κ,hκ⟩ := l.bridge.compatible
  refine ⟨h,κ,hκ, fun x => ?_⟩
  have hx : Laurent.of (f x) = κ (i x) :=
    (CpUnram.theta p).injective ((hs x).trans (hκ _).symm)
  change algebraMap _ _ (WittVector.map (CpUnram.resLift p) (f x)) =
    Frame.of (Laurent.map (CpUnram.resLift p) (κ (i x)))
  rw [Frame.algebraMap_eq, ← Laurent.map_of, hx]

end FieldSetup.Scope

namespace Billet

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {R : Type}

namespace Exhibit
variable {L : Lineup W R} {m : L.Seal} (e : Exhibit L m)

open Gild Profile FieldSetup

/-- Even for masked, unmarked exhibits: exact incidence
in the resulting chart coordinates. -/
lemma point_realizes (x : e.s.I → ℤ) (d : R) :
    Realizes (L.center m d) (stage (L.g d)) (Coil.beta _) (fun _ => e.point x d)
      (Pose.cast e.s.levels (e.mask d * Pose.map (e.map d) (rubbing e.s x))) :=
  realizes_rubbing _ _ _ (fun _ => rfl) _ _ _ _

/-- Exact incidence on a marked stencil with mask one. -/
lemma point_marked {z : (L.a.profile false).Marker m.val e.A}
    (fits : z.Fits e.s) (x : e.s.I → ℤ) (d : R) (un : e.mask d = 1) :
    let b := Cast.map (e.map d) (Pose.cast e.s.levels (rubbing e.s x))
    b ∈ range (z.ι.app (A := above (R := (L.donor d).l.roster Unit)
      (F := (L.donor d).l.field) (e.map d))) ∧
      Realizes (L.center m d) (stage (L.g d)) (Coil.beta _) (fun _ => e.point x d) b := by
  unfold point
  rw [un]
  exact marked_rubbing (L.center m d) (stage (L.g d)) _ (fun _ => rfl) (e.map d) fits x

end Exhibit

namespace Lineup

open FieldSetup

variable (L : Lineup W R) (m : L.Seal)

abbrev Reductions (A : Type) [CommRing A] :=
  ∀ d, A →+* WittVector (L.donor d).p.val (L.donor d).l.ground.k

structure Simultaneous (i : A →+* S.E) (f : L.Reductions A) : Prop where
  velvet (d) : S.Velvet (L.donor d).l i
  splash (d) : (L.donor d).l.Splashes i (f d)

variable [HaveBridge]

theorem simultaneous {i : A →+* S.E} (vel : ∀ d, S.Velvet (L.donor d).l i) :
    ∃ f, L.Simultaneous i f := by
  choose f h using fun d => Scope.splashes (vel d)
  exact ⟨f,vel,h⟩

theorem simultaneous_integral (V : Set (FinPlace S.E)) (h : ∀ d, (L.donor d).l.v.val ∈ V) :
    ∃ f, L.Simultaneous (Seaboard.integralAt V).subtype f :=
  L.simultaneous fun d x => Seaboard.abv_le V ⟨_,h d⟩ x

variable {T : Finset Nat.Primes}

omit [HaveBridge] in
private lemma white_ok (ht : ∀ d, (L.donor d).p ∈ T) {y} (hy : y ∈ S.white T) :
    ∃ h, MGL.toAuto h = y ∧ ∀ d, MGL.primePart (L.donor d).p h = 1 := by
  obtain ⟨h,rfl,wh⟩ := hy
  exact ⟨h,rfl, fun d => wh _ (ht d)⟩

theorem coastal_bare (s : (L.a.profile false).Chart m.val ℤ)
    (ht : ∀ d, (L.donor d).p ∈ T) (noAux) :
    (L.bare m s (S.white T) (fun _ => Int.castRingHom _) (fun _ => 1) noAux).Coastal where
  inlay := ⟨Int.castRingHom _, fun _ => Inlay.ints _⟩
  mask _ := rfl
  white := L.white_ok ht

theorem coastal_marker
    {i : A →+* S.E} {f} (w : L.Simultaneous i f)
    (ht : ∀ d, (L.donor d).p ∈ T) (z s q) :
    (L.marker m z s (S.white T) f q).Coastal where
  inlay := ⟨i, fun d => (w.splash d).inlay (w.velvet d)⟩
  mask _ := rfl
  white := L.white_ok ht

/-!
## Supplies

Ready-made good coastal exhibits; in the marker case to obtain
request validity also use any certified choice of graph coefficients.
-/

theorem supply_bare (ht : ∀ d, (L.donor d).p ∈ T) (noAux) :
    ∃ s : (L.a.profile false).Chart m.val ℤ,
      let e := L.bare m s (S.white T) (fun _ => Int.castRingHom _) (fun _ => 1) noAux
      s.Full ∧ e.Good ∧ e.Coastal := by
  obtain ⟨s,full,pr⟩ := (L.a.profile false).has_chart m.val
  exact ⟨s,full,L.good_bare _ _ _ _ _ _ pr full (S.tides_white T),L.coastal_bare _ _ ht _⟩

open Seaboard

theorem supply_marker [Rialto.AtlasAPI]
    (V : Set (FinPlace S.E)) [Finite V]
    (h : ∀ d, (L.donor d).l.v.val ∈ V)
    (ht : ∀ d, (L.donor d).p ∈ T) :
    ∃ f, L.Simultaneous (integralAt V).subtype f ∧
    ∀ z : (L.a.profile false).Marker m.val (integralAt V),
      ∃ s, z.Fits s ∧ s.Proper ∧
        (∀ d, (z.baseChange (f d)).Fits (s.baseChange (f d)) ∧
          (s.baseChange (f d)).Proper) ∧
        ∀ q, (L.marker m z s (S.white T) f q).Good ∧ (L.marker m z s (S.white T) f q).Coastal := by
  obtain ⟨f,w⟩ := L.simultaneous_integral V h
  refine ⟨f,w, fun z => ?_⟩
  obtain ⟨s,fit,pr⟩ := z.has_chart
  exact ⟨s,fit,pr,fun _ => ⟨fit.baseChange _,pr.baseChange _⟩,
    fun _ => ⟨L.good_marker _ _ _ _ _ _ pr (S.tides_white T),L.coastal_marker _ w ht ..⟩⟩

end Lineup
end Billet

end OAI.NumberTheory.Langlands.LatticeModifications
