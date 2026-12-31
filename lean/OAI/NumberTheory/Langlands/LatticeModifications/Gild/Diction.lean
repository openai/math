module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Focal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Regular
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Enact
import OAI.NumberTheory.Langlands.LatticeModifications.MintMark

/-!
# Depth reading in direct marker coordinates
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gild

open Set

open Wall FieldSetup Filigree Profile

/-!
Dictionary for actual tariff of a fitted marker. No achievement, positivity or
calibration statement here.
-/

section Depth

section

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) {C : Scene S F} (t : Tag R.p F.K)
  {A : Type} [CommRing A] (z : c.profile.Marker c.a A) (f : A →+* F.W)

/-- Test-ring $\mathbb A/(J_d,t)$ as algebra over the marker base. -/
abbrev tagTest (d : ℝ) : CommAlgCat.{0} A :=
  letI := (((F.sieve t d).comp (F.ashore d)).comp f).toAlgebra
  CommAlgCat.of A (F.pebble t d)

/-- There is a marker point over the tag test ring whose prescribed
path (including auxiliary steps) is this one modulo $J_d$. -/
def Criterion (y : C.Strings) (d : ℝ) : Prop :=
  ∃ u, c.Mirrors t d y (z.ι.app (A := tagTest t f d) u)

private lemma showplace_criterion (h : ∀ i, C.tag i = t)
    {s : c.Charts A} (fits : z.Fits s) (y : C.Strings) (d : ℝ) (hd : 0 < d) :
    y ∈ c.showplace C t h s f 1 d ↔ Criterion c t z f y d := by
  have : IsLocalRing (tagTest t f d) := (F.pebble_local t d hd).1
  rw [c.showplace_iff_exists C t h s f 1 hd]
  simp only [inv_one, map_one, Cast.slide_one]
  have eq : s.troupe (((F.sieve t d).comp (F.ashore d)).comp f) =
      range (z.ι.app (A := tagTest t f d)) :=
    fits (tagTest t f d)
  rw [eq]
  exact ⟨by rintro ⟨_,h,u,rfl⟩; exact ⟨u,h⟩,
    fun ⟨u,h⟩ => ⟨_,h,u,rfl⟩⟩

end

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

/-- For any fitted marker, the actual toll reads the depth for
the direct incidence criterion. -/
theorem focus_marker [HaveLocale] (g : Rise l Unit) (c : (g.shape g.base).Center)
    {A : Type} [CommRing A] (z : c.profile.Marker c.a A)
    (f : A →+* l.field.W) {s : c.Charts A} (fits : z.Fits s) (m : Fabric g)
    {Γ : Set ℝ} (dense : Dense Γ) :
    Focus g (Criterion c (Coil.beta p) z f) Γ
      (markedLounge g c m s f 1).toll := by
  apply focus_of_iff _ dense (mist_showplace ..).anti
  intro y d hd
  rw [←showplace_criterion c _ z f (stageBeta g) fits y d hd]
  refine ⟨fun hy => ⟨?_,hy⟩,And.right⟩
  exact c.close_of_tube (stage g) _ (stageBeta g)
    (c.showplace_sub _ _ _ s f 1 d hy)

end Depth

/-!
## Exact rubric

An exact lattice-chain reading on templates. The Marked test
here even uses flags lifted as points of the marker over
the full Witt ring (only flags modulo tag determine the chain).

Furthermore a template at an integral chart parameter has its
arithmetic data themselves over the original coefficient ring:
the basis masks on the blocks and auxiliary factors are defined
jointly over that ring. In the Marked case, such a mask indeed
gives marker points after *any* local base change.
-/

section

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A : Type} [CommRing A] (s : P.Chart a A)

/-- Flags come from a marker point after any local base change.
In particular can test over localizations and fraction fields. -/
def LocalFlag (z : P.Marker a A) (b : P.Cast a A) :=
  ∀ (R : CommAlgCat.{0} A) [IsLocalRing R],
    Cast.map (algebraMap A R) b ∈ range (z.ι.app (A := R))

/-- Integral template, still in the original model. -/
def rubbing (x : s.I → ℤ) : P.Pose a A :=
  s.pose (.id A) (fun i => x i)

lemma map_rubbing {B : Type} [CommRing B] (f : A →+* B) (x : s.I → ℤ) :
    Pose.map f (rubbing s x) = s.pose f (fun i => x i) := by
  rw [rubbing, Chart.map_pose]
  simp [Function.comp_def]

lemma localFlag_rubbing {s : P.Chart a A} {z : P.Marker a A}
    (fits : z.Fits s) (x : s.I → ℤ) :
    LocalFlag z (Pose.cast s.levels (rubbing s x)) := by
  intro R i
  rw [← fits R, Pose.map_cast, map_rubbing]
  exact ⟨_,rfl⟩

end

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ i, C.tag i = t)
  {A : Type} [CommRing A] (f : A →+* F.W)

/-- The exact path, as lattices. -/
def fullView (y : C.Strings) : c.profile.BoxView F.W F.Frame :=
  (fun v => ((y c.i).lat v).sub, fun i => ((y c.i).aux i).sub ())

/-- Exact return, prescribed by the indicated flags and auxiliaries. -/
def Realizes (y : C.Strings) (b : c.Roles F.W) : Prop :=
  (y c.i).lat (Fin.last _) = Coset.mk F.W 1 ∧
  let π := Ideal.Quotient.mk (Ideal.span {t.α})
  Layout Witt.Frame.algebraMap_injective π (Inverts.of_unit (show _ = t.z.val from rfl))
    (fullView c C y) (Cast.map π b)

lemma realizes_enact (l : c.a.Levels) (p : c.Masks F.W) :
    Realizes c C t (c.enact C t h l p) (Pose.cast l p) := by
  have e : fullView c C (c.enact C t h l p) = Pose.view l t.z p := by
    unfold fullView
    apply Prod.ext
    · dsimp only
      funext v
      rw [c.enact_lat, c.mint_lat]
      rfl
    · dsimp only
      funext i
      rw [c.enact_aux]
      rfl
  refine ⟨?_,?_⟩
  · rw [c.enact_lat, c.mint_last]
  · intro π
    rw [e, Pose.map_cast]
    exact Pose.layout_view _ t.leg rfl _ _

/-- At integral parameters with arbitrary left mask. -/
lemma realizes_rubbing (s : c.Charts A) (x : s.I → ℤ) (u : c.Masks F.W) :
    Realizes c C t (c.face C t h s f u (fun i => x i))
      (Pose.cast s.levels (u * Pose.map f (rubbing s x))) := by
  rw [map_rubbing]
  exact realizes_enact ..

abbrev above : CommAlgCat.{0} A :=
  letI := f.toAlgebra
  CommAlgCat.of A F.W

/-- At integral parameters in a marked fitting. -/
lemma marked_rubbing {s : c.Charts A} {z : c.profile.Marker c.a A}
    (fits : z.Fits s) (x : s.I → ℤ) :
    let b := Cast.map f (Pose.cast s.levels (rubbing s x))
    b ∈ range (z.ι.app (A := above f)) ∧
      Realizes c C t (c.face C t h s f 1 (fun i => x i)) b := by
  have : IsLocalRing (above f) := Tags.localRing
  refine ⟨localFlag_rubbing fits x (above f),?_⟩
  rw [Pose.map_cast]
  simpa only [one_mul] using realizes_rubbing c C t h f s x 1

end OAI.NumberTheory.Langlands.LatticeModifications.Gild
