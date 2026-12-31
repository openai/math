module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Gloss
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Tariff

/-!
# The well axle sample formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
open Shape Scene
variable {D : Setting R} {F : FieldOver R.toGround} {C : Scene S F}

lemma Offer.Ready.sample (hp : Pixel S)
    {p : Offer D C} (h : p.Ready)
    (f : Face S) (hw : p.w = f.w)
    {x y : C.Framed} (he : p.y = y.strings)
    {d} (hd : d ∈ p.win)
    (hb : x.pilot.badge = y.pilot.badge)
    (z : R.meadow S.Rung F.ring) (hz : (R.meadow S.Rung).map F.red z = Axle.zero S)
    (sh : x.data = y.data * rise (fun j => core.proj R.p _ (z j)))
    (u : R.line F.ring) (hu) (t : unitBall F.K) (ht : core.proj R.p _ u = (t : F.ring))
    (hc : p.cap = f.cap * -Real.log ‖t‖) :
    p.price x.strings d = f.glint.height F.naturalEnv ⟨(u,z),hu⟩ := by
  let V := F.naturalEnv
  have eq (a : V.R) : V.val (V.ι a) = -Real.log ‖(show unitBall F.K from a)‖ := div_one _
  have cap : f.cap * V.val (V.ι (core.proj R.p _ u)) = p.cap := by
    erw [ht,eq,hc]
  apply h.pinned_eq (by rw [he,berth_strings,berth_strings,hb]) hd
    ⟨f.glint.nonneg _ _, ((f.le_iff.mp le_rfl).1.trans_eq cap)⟩
  intro r hr rc
  erw [he,hw,crossNear_iff,hp (scaleNative f.native hr) hb _ (small hz) sh,f.le_iff]
  refine ⟨fun k => ⟨rc.trans_eq cap.symm, ?_⟩, ?_⟩
  · rintro ⟨i,j⟩ n
    exact (k i j n).trans_eq (eq _).symm
  · exact fun k i j n => (k.2 ⟨i,j⟩ n).trans_eq (eq _)

def Face.axle (f : Face S) (b : Badge S R.home) (U : Set D.D) (r : ℝ) :
    Axle D S :=
  ⟨b,b.plumb,U,f.glint.height,r⟩

lemma Face.good [PlumbAxleLaw S] (f : Face S) (b : Badge S R.home)
    {U : Set D.D} (hu : U ∈ D.plaques.large) {r : ℝ} (hr : 0 < r) :
    (f.axle b U r).Good :=
  ⟨hu,b.plumb_zero,PlumbAxleLaw.isolated b,hr,
   f.glint.verdant,f.glint.nonneg,fun _ _ _ _ => f.punctual⟩

/-- Identity `Badge.full_plumb`, supplied below from `Drift`. -/
def Head (S : Shape R) : Prop :=
  ∀ {A : R.Alg} (b : Badge S R.home) (z : R.meadow S.Rung A),
    S.full (b.plumb.app z) =
      Matrices.map (WittVector.map (fromBase A).hom.toRingHom) (S.full b.data) *
      rise (fun j => core.proj R.p _ (z j))

structure Surface (D : Setting R) (S : Shape R) where
  b : Badge S R.home
  U : Set D.D
  f : Face S
  large : U ∈ D.plaques.large
  bound : f.cap • f.w ≤ .const (1 / 2)

namespace Surface
variable (p : Surface D S)

def basin (d : ℝ) : Basin D S :=
  ⟨p.b.coast,p.f.w,p.f.cap * d,p.U⟩

def axle : Axle D S :=
  p.f.axle p.b p.U (p.f.cap * (small_speed p.f.native).choose)

lemma good [PlumbAxleLaw S] : p.axle.Good :=
  p.f.good p.b p.large (mul_pos p.f.pos (small_speed p.f.native).choose_spec.1)

lemma rides {d : ℝ} (hd : 0 < d) :
    (shallow (p.basin d) F).Rides p.axle (d / 2) where
  toReady := shallow_ready (mul_pos p.f.pos hd) p.f.native
  coast := berth_radio ..
  win := rfl
  pos := half_pos hd
  fast i j := by
    change p.f.cap * d * p.f.w i j ≤ d / 2
    rw [mul_comm _ d,mul_assoc,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (p.bound i j) hd.le
  slow i j := by
    have e := (small_speed p.f.native).choose_spec
    change p.f.cap * _ * (d/2) ≤ p.f.cap * d * p.f.w i j
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (half_lt_self hd).le p.f.pos.le)
      (e.2 i j) e.1.le (mul_pos p.f.pos hd).le

lemma compatible {d : ℝ} (hd : 0 < d) (hc : C.TagsNear (residual S F) (d/2)) :
    p.axle.Compatible (d/2) (p.basin d).stoneHeight
      ((p.basin d).stoneHeight (C := C)) :=
  ⟨hc,(shallow (p.basin d) F).price_smul,(p.rides hd).support,
   fun _ _ _ _ => (p.rides hd).test⟩

lemma weather (hp : Pixel S) (hh : Head S)
    {t : unitBall F.K} (ht : t ≠ 0) (hs : ‖t‖ < 1)
    {d} (eq : -Real.log ‖t‖ = d) :
    p.axle.Weather t (d/2) (p.basin d).stoneHeight := by
  have hd : 0 < d := eq ▸ neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr ht) hs)
  refine ⟨ht,hs,half_pos hd,by rw [eq],p.compatible hd (.refl _ _), ?_⟩
  intro x i z u hu hi hb hz he et
  refine (p.rides hd).toReady.sample hp p.f rfl (p.b.castle_strings F).symm hi
    (hb.trans (p.b.castle_badge F).symm) z hz ?_ u hu t et (by rw [eq]; rfl)
  rw [← Framed.pilot_full,he,← Framed.pilot_full,Badge.castle_data,S.full_map]
  exact hh _ _
end Surface
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
