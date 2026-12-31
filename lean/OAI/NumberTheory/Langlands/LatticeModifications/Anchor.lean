module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Radial
public import OAI.NumberTheory.Langlands.LatticeModifications.Dictionary
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Box
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Shim
import OAI.NumberTheory.Langlands.LatticeModifications.Shear

/-!
# Integral adelic anchor
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

open Matrix Coil Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {s : Bool} {p : Nat.Primes} {d : S.Dial}
  (m : Mosaic (a.arr s).word) (l : m.Levels) {D : Type} [CommRing D] (δ : m.Bases D)

open MGL Period

variable (L : S.Scope p)

def period (a : S.QuakeShape) (d : S.Dial) (x : MGL S.n (Adele F)) : Period S.Main :=
  Period.fromAdele (S.absAdele x (-(logDet x).toAdd + d.bias a.step) d.mainScale)

private lemma period_eq {x : MGL S.n (Adele F)} (X : L.Plate a s) (hx : X.h = x) (h0 : X.degree = 0) :
    period a d x = X.mainΛ d := by
  simp [Scope.Plate.mainΛ,Scope.Plate.adjust,hx,h0,period]

private lemma integral [HaveRep] (X : L.Plate a s)
    (h : primePart p X.h ∈ AtPrime.maxK S.n F p) :
    lat ((X.mainΛ d).fin p) = lat 1 := by
  rw [X.main_fin d p,← (Scope.lat_shear_iff p X.h).mpr _]
  · symm
    rw [← same_iff_lat_eq,Same,inv_one,one_mul,mul_one]
    exact S.whole_shearP _ L.level
  · rwa [S.rep.guild.good p L.level]

structure Anchor where
  j : L.J
  mem : j ∈ J.unit ..
  shade : S.Rows (AinfC p)
  lift : Gauge.map (algebraMap (AinfC p) (FrameC p)) shade = L.field.gauge j

def neutral : Anchor L := ⟨1,(J.unit ..).one_mem,1,by simp⟩

lemma exists_anchor [HaveDictionary] (x : MGL S.n (Adele F)) :
    ∃ A : Anchor L, primePart p x ∈ AtPrime.maxK S.n F p →
      L.localize A.j = (primePart p x)⁻¹ := by
  by_cases h : primePart p x ∈ AtPrime.maxK S.n F p
  · let j := L.rise (primePart p x)⁻¹
    have hj : L.localize j = (primePart p x)⁻¹ := L.dict.localize_rise _
    have hm : j ∈ J.unit .. := (L.dict.localize_mem _).mp
      (hj.symm ▸ (AtPrime.maxK ..).inv_mem h)
    obtain ⟨s,hs⟩ := L.field.lift_unit hm
    exact ⟨⟨j,hm,s,hs⟩,fun _ => hj⟩
  · exact ⟨neutral L,fun hh => (h hh).elim⟩

variable {L} (A : Anchor L) (f : D →+* AinfC p)
local notation "φ" => (RingHom.comp (algebraMap _ (FrameC p)) f)

def pose : (a.star L).String s :=
  a.mint s L m l (m.cling A.shade * m.sendBases f δ)

lemma pose_neutral :
    pose m l δ (neutral L) f = a.mint s L m l (m.sendBases f δ) := by
  rw [pose,show m.cling (neutral L).shade = 1 from rfl, one_mul]

variable (x : MGL S.n (Adele F)) (y : (a.star L).Site s)

def exhibit : L.Plate a s where
  h := x
  z _ := (beta p).z
  vertex v := L.field.gauge A.j * vertexPose a s m l δ φ (beta p).z v
  aux := ((a.star L).plate x y.string).aux

private lemma face_pose {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    (ρ : D →+* B)
    (g : S.Rows B) {g' : S.Rows R} (e : Gauge.map (algebraMap B R) g = g')
    (z : Rˣ) (v) :
    Coset.mk B (g' * vertexPose a s m l δ ((algebraMap B R).comp ρ) z v) =
      Coset.mk B (m.face l
        (m.sendBases (algebraMap B R) (m.cling g * m.sendBases ρ δ)) z v) := by
  erw [map_mul,Mosaic.cling_send,Mosaic.face_cling_mul,← map_inv,Coset.mk_mul_map,e]
  rfl

lemma presents (h : y.string.lat = (pose m l δ A f).lat) :
    (a.star L).Presents (exhibit m l δ A f x y) y.string := by
  refine ⟨fun _ => rfl, fun v => ?_,
    ((a.star L).presents_plate x y.string).aux⟩
  erw [h,pose, QuakeShape.mint, Mosaic.strike_lat]
  exact face_pose m l δ f A.shade A.lift (beta p).z v

private lemma degree : (exhibit m l δ A f x y).degree = 0 := by
  have hv : vertexPose a s m l δ φ (beta p).z (Fin.last _) = 1 := m.face_last ..
  change Scope.vertexDeg (S := S) (_ * vertexPose _ _ _ _ _ _ _ _) = _
  rw [hv,mul_one]
  exact L.jump_unit A.mem

variable [HaveBridge] [HaveRep]

lemma aligned (h : L.localize A.j = (primePart p x)⁻¹) :
    Aligned m l δ φ (exhibit m l δ A f x y) := by
  refine ⟨rfl,L.field.gauge A.j,?_,fun _ => rfl⟩
  change _ = (Fr.rat (S.Wp p x))⁻¹
  rw [L.bridge.combine_gauge, ← map_inv,← map_inv]
  refine congrArg Fr.rat (S.Wp_congr _ S.rep.split ?_)
  intro v
  suffices primePart p (insertPrime (L.localize A.j)) = primePart p x⁻¹ from congrFun this v
  rw [primePart_insertPrime,map_inv,h]

lemma anchor_reads [HaveKinematics] {hi : ℝ} (j : ℝ)
    (hi' : primePart p x ∈ AtPrime.maxK S.n F p) (h : L.localize A.j = (primePart p x)⁻¹)
    (cut : Cut a s p d hi) (hx : toAuto x = y.label)
    (hy : y.string.lat = (pose m l δ A f).lat) :
    (register m l δ d hi j (period a d x)).Reads L φ (y.path d none j) := by
  have hp := period_eq (d := d) L (exhibit m l δ A f x y)
    (show _ = x from rfl) (degree ..)
  refine Aligned.reads _ (aligned m l δ A f x y h) cut hp ?_
    (L.kinematics.repr (q := a.star L) (x := y) (X := exhibit m l δ A f x y)
      (presents m l δ A f x y hy) hx d none j)
  rw [hp]
  exact integral _ _ hi'

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

namespace OAI.NumberTheory.Langlands.LatticeModifications
open FieldSetup FieldSetup.Sight MGL

theorem haveSilver [HaveBridge] [HaveRep] [HaveKinematics] : HaveSilver where
  readings {F _ _ S D _ a s} m x l δ t w j := by
    obtain ⟨hi,hc⟩ := cut_of_dial a s t w
    refine ⟨_,register_step m l δ (S.dial t w) hi j
      (period a (S.dial t w) x), fun p L f y h ht hw hx hy => ?_⟩
    refine anchor_reads m l δ (neutral L) f x y j ?_ ?_ (hc p L ht hw) hx.symm ?_
    · rw [h]; exact (AtPrime.maxK ..).one_mem
    · change L.localize 1 = _
      rw [h,map_one,inv_one]
    · rwa [pose_neutral]

end OAI.NumberTheory.Langlands.LatticeModifications
