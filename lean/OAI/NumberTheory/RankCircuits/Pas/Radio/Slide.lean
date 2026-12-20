/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Radio.Accompany
public import OAI.NumberTheory.RankCircuits.Pas.Board.Draft
public import OAI.NumberTheory.RankCircuits.Pas.Block.Interpolate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096

lemma Square.Station.MatchDepth.ok {z : Station} {p} {A B : z.localMat p} {e}
    (h : z.MatchDepth e A B) (k : z.OkLocal B) : z.OkLocal A := by
  obtain ⟨C,m,r⟩ := h.dvd
  rw [show A=A-B+B by standardize; simp, r]
  exact .add (.mul (.depth _) m) k

namespace Pas
variable {z : Archive} (T : Torch z) (p : HPrime)

@[internal] def groove (e : ℕˢ) (t : Spins z) (k : Steps z) : z.main.localMat p :=
  tuner T ★[J := job z.E, c := T.c, y := T.y](fun v σ i =>
    clipSong J c y (verticalAt v σ) (t i) e (k i))

private lemma keys_sub {E} {J : EC.Job E} {L : Type} [Finite L] (A : Keys.Action J L)
    (u v) : Keys.mat A (u-v) = Keys.mat A u - Keys.mat A v := by
  classical
  let := Fintype.ofFinite L
  rw [← Keys.spec_mat,map_sub,Keys.spec_mat,Keys.spec_mat]


private lemma floor_bundle {E} {J : EC.Job E} {S L : Type} [Finite L] (A : Keys.Action J L)
    {p} (hp : J.Test p) (w : FinEmb J.K p)
    {u v : S → Keys.Board J → J.K} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i q, ‖w (u i q - v i q)‖ ≤ c) (i j) :
    ‖w (bundle (fun i => Keys.mat A (u i)) i j -
        bundle (fun i => Keys.mat A (v i)) i j)‖ ≤ c := by
  classical
  rw [bundle_apply,bundle_apply]; split
  · rw [← Matrix.sub_apply, ← keys_sub]
    exact Keys.floor_mat _ hp _ (fun q => h _ q) ..
  · simpa

lemma groove_matches [PlaceAPI] (hp : TestPrime z.E p) (e t k) :
    z.main.MatchDepth e (groove T p e t k) (tuner T (playback T p t k)) := by
  have y := T.y_good
  have c := T.c_dvd
  have f : HFinite (Rest z) := inferInstance
  standardize with y c hp f

  intro v σ i j
  exact floor_bundle _ hp _ (by positivity)
    (fun i q => (cycle hp).clip_price c y _ _ _ _ q) _ _

private lemma slide_std {E} {J : EC.Job E} {S L : Type}
    [Finite S] [Finite L] [inst : Fintype (S × L)] (A : Keys.Action J L)
    {m : ℕ} {x : Port S (Fin m)} {t : S → Keys.Pad J} (h : x.Free t)
    {e} (he : e ≤ m) {p} (c y) (w : FinEmb J.K p) (r b : ℤ) :
    let P := strand L (icast J.K (x.infM (shiftM m b)))
    let D := strand L (icast J.K (x.infM (passM m e)))
    let F i l := Keys.mat A (clipSong J c y w (t i) e (r • l))
    (P * bundle (fun i => F i (x.get i : ℤ))) * D =
      (bundle (fun i => F i ((x.get i : ℤ) + b)) * P) * D := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite L
  have g : inst = instFintypeProd S L := Subsingleton.elim ..
  subst inst
  intro P D F
  refine x.interpolate_bundle F (by intro i a; dsimp only [F]; rw [h i]) e he (fun i => IsMahler.mono ?_ (Nat.le_succ _)) b
  classical
  simpa [F, Keys.spec_mat] using
    ((clipMahler J c y w (t i) e).affine r 0).map (Keys.spec A).mat


lemma slide_groove {m} {x : HP z.Spect (HFin m)} {t} (h : hpFree x t)
    {e} (he : e ≤ m) (r b : ℤˢ) :
    let P := z.hitch p (hpShift x (iconst z.Spect b))
    let D := z.hitch p (hpPass x e)
    (P * groove T p e t (r • hpNode x)) * D =
      (groove T p e t (r • (hpNode x + iconst _ b)) * P) * D := by
  have i : HFinite z.Spect := inferInstance
  have j : HFinite (Rest z) := inferInstance
  standardize with i j h he
  funext v σ
  exact @slide_std _ _ _ _ i j (_) _ _ _ _ h _ he _ _ _ (verticalAt v σ) r b


end Pas


namespace Assembly.Cab.Boiler
open scoped Radio
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} {F : Cab z} {K : Deck z p X} (B : Boiler F K)
local notation "T" => F.torch
local notation "δ" => z.main.G.res (Q 1600)

include B
lemma draft_playback {x : HP z.Spect (HFin volExtra)} {t} (h : hpFree x t)
    (r : ℤˢ) {b : ℤˢ} (hb : (b:ℝˢ) ≼ₐ[pasFuel] shearBase) :
    Draft (K.helm.shift x (iconst _ b))
      (K.play T (playback T p t (r • hpNode x)))
      (K.play T (playback T p t (r • (hpNode x + iconst _ b)))) := by
  have l : (B.e:ℝˢ) ≤ volLong := by exact_mod_cast B.limit
  have le : B.e ≤ volExtra := by exact_mod_cast (show (B.e:ℝˢ) ≤ volExtra by trop only [l])
  apply K.fueled.dust_pass (by trop only) x vol_volExtra B.e (by trop only [l])
  have w := ringing_playback T p K.test t
  have o k := (w k).ok T K.test
  have g := groove_matches T p K.test B.e t
  have v k := (g k).ok (o k)
  have c k := (K.play_hom T (w k)).trans (Deck.spin_congr B.depth (v k) (o k) (g k)).symm
  rw [HX.Obj.Iso.hom_mul,HX.Obj.Iso.hom_mul,c,c,
    K.fueled.shift_seat_of_free vol_volExtra (.const hb) (.const ..),
    K.seat_eq,K.seat_eq,
    ← K.spin_mul (z.hitch_ok ..) (v _), ← K.spin_mul (v _) (z.hitch_ok ..),
    ← K.spin_mul ((z.hitch_ok ..).mul (v _)) (z.hitch_ok ..),
    ← K.spin_mul ((v _).mul (z.hitch_ok ..)) (z.hitch_ok ..),
    slide_groove T p h le]
