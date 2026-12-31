module

import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.HasRankExact

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VTrim
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData.Trip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Full matrices in the return chamber
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
open _root_.OAI.NumberTheory.Langlands.Witt Profile

variable {R : Roster} (S : Shape R) {m : ℕ∞}


namespace Far

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {n : ℕ}

/-- The first coordinate read backwards. -/
def readout (g : MatUnit (n+1) A) :
    (Fin (n+1) →₀ A) →ₗ[A] A :=
  (LinearMap.proj 0).comp
    ((Finsupp.linearEquivFunOnFinite ..).trans (MatUnit.aut g⁻¹)).toLinearMap

lemma surj (g : MatUnit (n+1) A) : Function.Surjective (readout g) :=
  fun a => by
    obtain ⟨x,h⟩ := ((Finsupp.linearEquivFunOnFinite ..).trans
      (MatUnit.aut g⁻¹)).surjective (fun _ => a)
    exact ⟨x,congrFun h 0⟩

def dimmer (g : MatUnit (n+1) A) :
    ProjSpace (pt k) (Fin (n+1)) A :=
  ⟨(),LinearMap.ker (readout g),
    (HasRank.self A).equiv ((readout g).quotKerEquivOfSurjective (surj g)).symm⟩

lemma kernel_ext {M : Type} [AddCommGroup M] [Module k M]
    {x y : QuotientPoint k M n} (h : x.kernel ≤ y.kernel) : x = y := by
  have hinj := x.hasRank.injective_of_surjective y.hasRank (Submodule.factor_surjective h)
  refine QuotientPoint.ext (h.antisymm fun m hm => (Submodule.Quotient.mk_eq_zero _).mp ?_)
  apply hinj
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hm

lemma map_dimmer (g : MatUnit (n+1) A) (f : A ⟶ B) :
    (ProjSpace ..).map f (dimmer g) = dimmer (MatUnit.map f.hom.toRingHom g) := by
  refine Grass.map_eq_iff.mpr ⟨rfl,kernel_ext ?_⟩
  rw [QuotientPoint.kernel_map, spanMap_le]
  intro x hx
  change MatUnit.aut ((MatUnit.map f.hom.toRingHom g)⁻¹)
    (f.hom.toRingHom ∘ (x : Fin (n+1) →₀ A)) 0 = 0
  rw [← map_inv, MatUnit.aut_map]
  change MatUnit.aut g⁻¹ x 0 = 0 at hx
  rw [Function.comp_apply,hx,map_zero]

end Far

variable {A B : CommAlgCat.{0} R.k}

def backLamp (j : S.Aux) (x : S.Matrices (WittVector R.p A)) :
    ProjSpace (pt R.k) (S.auxIndex j) A :=
  Far.dimmer (MatUnit.map WittVector.constantCoeff ((x j.1).before (.inr j.2) ()))

lemma map_backLamp (j : S.Aux) (x : S.Matrices (WittVector R.p A)) (f : A ⟶ B) :
    (ProjSpace ..).map f (S.backLamp j x) =
      S.backLamp j (Matrices.map (WittVector.map f.hom.toRingHom) x) := by
  rw [backLamp,Far.map_dimmer]
  have h : f.hom.toRingHom.comp WittVector.constantCoeff =
      WittVector.constantCoeff.comp (WittVector.map (p:=R.p) f.hom.toRingHom) := by
    ext w
    exact (WittVector.map_coeff ..).symm
  rw [backLamp]
  apply congrArg Far.dimmer
  exact congrArg (fun z => MatUnit.map z ((x j.1).before (.inr j.2) ())) h

variable [PerfectRing A R.p] [PerfectRing B R.p]

@[no_expose]
def lamp (j : S.Aux) (x : S.Matrices (WittVector R.p A)) : S.auxSlot j A :=
  ((perfection.proj_bijective R.p).2 (S.backLamp j x)).choose

lemma proj_lamp (j : S.Aux) (x : S.Matrices (WittVector R.p A)) :
    (perfection.proj ..).app (S.lamp j x) = S.backLamp j x :=
  ((perfection.proj_bijective R.p).2 (S.backLamp j x)).choose_spec

lemma map_lamp (j : S.Aux) (x : S.Matrices (WittVector R.p A)) (f : A ⟶ B) :
    (S.auxSlot j).map f (S.lamp j x) =
      S.lamp j (Matrices.map (WittVector.map f.hom.toRingHom) x) := by
  apply (perfection.proj_bijective R.p).1
  rw [Hom.naturality, proj_lamp, proj_lamp, map_backLamp]

def track (m : ℕ∞) (x : S.Matrices (WittVector R.p A)) : S.trim m A :=
  ⟨((fun i => (x i).reach R.σ m, fun j => S.lamp j x),()),rfl⟩

lemma slot_track (m : ℕ∞) (x : S.Matrices (WittVector R.p A)) (i : R.I) :
    (S.seat m ≫ S.slot m i).app (S.track m x) = (x i).reach R.σ m := rfl

lemma locate_track (m : ℕ∞) (x : S.Matrices (WittVector R.p A)) (i : R.I) :
    (S.seat m ≫ S.locate m i).app (S.track m x) = (x i).steps.pt := rfl

lemma lowerTrim_track (x : S.Matrices (WittVector R.p A)) {m' : ℕ∞} (h : m' ≤ m) :
    (S.lowerTrim h).app (S.track m x) = S.track m' x :=
  Subtype.ext (Prod.ext (Prod.ext (funext fun i => (x i).lower_reach _ _ h) rfl) rfl)

lemma map_track (x : S.Matrices (WittVector R.p A)) (f : A ⟶ B) :
    (S.trim m).map f (S.track m x) =
      S.track m (Matrices.map (WittVector.map f.hom.toRingHom) x) :=
  Subtype.ext (Prod.ext (Prod.ext (funext fun i => (x i).map_reach _ _ f)
    (funext fun j => S.map_lamp j x f)) rfl)

end Shape

namespace Shape

open _root_.OAI.NumberTheory.Langlands.Witt Profile

variable {R : Roster} (S : Shape R) {m l : ℕ∞}
    {A B : R.Alg}

def buffer : ℕ := 2 * Finset.univ.sup (fun i => (S.profile i).word.length) + 1

/-- Trim depth → raw/actor depth requirement -/
def throttle (m : ℕ∞) : ℕ∞ := m + S.buffer

structure Fits (m l : ℕ∞) : Prop where
  pos : 0 < m
  spare : S.throttle m ≤ l

lemma fits_top (hm : 0 < m) : S.Fits m ⊤ := ⟨hm,le_top⟩

lemma fits_max : S.Fits ⊤ ⊤ := S.fits_top (ENat.natCast_lt_top 0)

lemma le_throttle : m ≤ S.throttle m := le_self_add

lemma throttle_mono : Monotone S.throttle := fun _ _ h => add_le_add_left h _

namespace Fits

variable {S} {m' l' : ℕ∞}

lemma le (h : S.Fits m l) : m ≤ l := S.le_throttle.trans h.spare

lemma right_pos (h : S.Fits m l) : 0 < l := h.pos.trans_le h.le

lemma left (h : S.Fits m l) (hp : 0 < m') (k : m' ≤ m) : S.Fits m' l :=
  ⟨hp,(S.throttle_mono k).trans h.spare⟩

lemma right (h : S.Fits m l) (k : l ≤ l') : S.Fits m l' :=
  ⟨h.pos,h.spare.trans k⟩

end Fits

/-- Padding-matrices over core for travel. -/
def carrier (h : 0 < l) (x : S.atlas l A) : S.Matrices (WittVector R.p (R.Coord A)) :=
  fun i => (fun j => Gauge.out h ((x i).before j), Gauge.out h (x i).last)

lemma of_carrier (h : 0 < l) (x : S.atlas l A) :
    Matrices.map JetRing.of (S.carrier h x) = x :=
  funext fun _ => VertexData.ext (fun _ => Gauge.trunc_out ..) (Gauge.trunc_out ..)

lemma carrier_map (h : 0 < l) (x : S.atlas l A) (f : A ⟶ B) :
    S.carrier h ((S.atlas l).map f x) =
      Matrices.map (WittVector.map (core.map R.p f).hom.toRingHom) (S.carrier h x) :=
  funext fun _ => VertexData.ext (fun _ => Gauge.out_map h _ _) (Gauge.out_map h _ _)

/-- Travel from the raw matrix atlas. -/
def bridge (h : S.Fits m l) : S.atlas l ⟶ S.trim m where
  app x := (S.trim m).map (core.proj ..) (S.track m (S.carrier h.right_pos x))
  naturality f x := by
    rw [carrier_map, ← map_track, ← Space.map_comp, ← Space.map_comp, core.map_proj]

def run (h : S.Fits m l) : S.atlas l ⟶ S.uTrim m :=
  S.bridge h ≫ S.seat m

lemma bridge_track [PerfectRing A R.p] (h : S.Fits m l) (x : S.atlas l A) :
    (S.bridge h).app x = S.track m (Matrices.map
      (WittVector.map (core.proj ..).hom.toRingHom) (S.carrier h.right_pos x)) :=
  S.map_track ..

lemma bridge_top [PerfectRing A R.p] (x : S.atlas ⊤ A) :
    (S.bridge S.fits_max).app x = S.track ⊤ (Matrices.map (R.unjet A) x) := by
  rw [bridge_track]
  congr 1
  conv_rhs => rw [← S.of_carrier S.fits_max.right_pos x]
  rw [← Matrices.map_comp]
  exact congrArg (fun z => Matrices.map z _) (RingHom.ext (R.unjet_of (A := A))).symm

lemma locate_top [PerfectRing A R.p] (x : S.atlas ⊤ A) (i : R.I) :
    (S.run S.fits_max ≫ S.locate ⊤ i).app x =
      (VertexData.map (R.unjet A) (x i)).steps.pt := by
  rw [run,Category.assoc, Space.comp_app, bridge_top]
  exact S.locate_track ..

@[reassoc (attr := simp)]
lemma run_foot (h : S.Fits m l) : S.run h ≫ S.foot m = toPt _ ≫ R.standard := by
  rw [run, Category.assoc, seat_foot]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
