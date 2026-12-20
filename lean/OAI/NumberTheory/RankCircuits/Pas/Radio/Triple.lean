/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Radio.Basic
public import OAI.NumberTheory.RankCircuits.Pas.Rhythm.Song
public import OAI.NumberTheory.RankCircuits.EC.Froben

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096

namespace Pas
open scoped Radio
open EC

lemma cycle [PlaceAPI] {E : Env} {J : Job E} {p} (h : J.Test p) : Cycle J p where
  test := h
  clean := J.clean_unram h.1
  small w _ hp := by
    dsimp only
    have g := J.froben_char h.1 (PlaceAPI.frobeniusAt_spec w) (J.main_full hp)
    rw [J.auto_act_mul _ _ (J.main_full hp), neg_smul, natCast_zsmul]
    convert g using 2; abel

@[internal] def traceP (E : Env) (p : HPrime) : ℤˢ := ★(E.tr p)

variable {z : Archive} (T : Torch z) (p : HPrime)
local notation "a" => traceP z.E p

@[internal] def triple (j : ℤˢ) (k : Steps z) : Radio z p :=
  broadcast p j (T.rock ((p.nat:ℤˢ) • k)) *
  broadcast p (j+1) (T.rock ((-a) • k)) *
  broadcast p (j+2) (T.rock k)


@[internal] def sting (k : Steps z) : Radio z p :=
  ★[J := job z.E, y := T.y](fun v σ i =>
    Keys.chip J (Keys.join J (k i • correction J y (verticalAt v σ)) 0))

variable {p}

lemma ringing_triple (h : TestPrime z.E p) (j k) : Ringing (triple T p j k) :=
  ((ringing_broadcast (T.rock_cooled h _) _).mul (ringing_broadcast (T.rock_cooled h _) _)).mul
    (ringing_broadcast (T.rock_cooled h _) _)


section
variable [PlaceAPI]
private lemma triple_yaw (h : TestPrime z.E p) (j k) :
    broadcast p j (T.pivot ((p.nat:ℤˢ) • k)) *
    broadcast p (j+1) (T.pivot ((-a) • k)) *
    broadcast p (j+2) (T.pivot k) =
    sting T p k := by
  have y := T.y_good
  standardize with h y
  funext v σ i
  simp only [Pi.mul_apply, Pi.smul_apply, ← Keys.chip_add]

  rw [smul_eq_mul _ (k i),mul_comm _ (k i),mul_smul,
    smul_eq_mul _ (k i),mul_comm _ (k i),mul_smul,
    ← smul_add, ← smul_add]
  erw [(cycle h).gauge_relation y v σ j]
  congr 1; funext b; cases b <;> simp [Keys.join]


lemma ringing_sting (h : TestPrime z.E p) (k) : Ringing (sting T p k) := by
  rw [← triple_yaw T h 0 k]
  have f (l j) := ringing_broadcast ((T.pivot_safe l).cooled h) j
  exact ((f ..).mul (f ..)).mul (f ..)

lemma triple_eq (h : TestPrime z.E p) (j k) :
    triple T p j k =
      (emit p (T.flag ((p.nat:ℤˢ) • k)) * emit p (T.flag ((-a) • k)) * emit p (T.flag k)) *
        sting T p k := by
  rw [← triple_yaw T h j k]
  standardize
  funext v σ i
  simp only [Pi.mul_apply]
  ac_rfl

lemma triple_tag (h : TestPrime z.E p) (i j k) :
    triple T p i k = triple T p j k := by rw [triple_eq T h,triple_eq T h]

lemma Deck.play_triple {X : z.main.H.Obj} (K : Deck z p X) (j k) :
    K.play T (triple T p j k) =
      (K.retag j).gun T ((p.nat:ℤˢ) • k) *
      (K.retag (j+1)).gun T ((-a) • k) *
      (K.retag (j+2)).gun T k := by
  have f (l j) := ringing_broadcast (T.rock_cooled K.test l) j
  rw [triple,K.play_mul T ((f ..).mul (f ..)) (f ..),K.play_mul T (f ..) (f ..),
    play_rock,play_rock,play_rock]
