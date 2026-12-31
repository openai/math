module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Lighting
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Panorama
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Power
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Multiples
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Feed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelHit
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Slanted crossing by a shift

Transport a lower bound on the pane pairing after cooling one
side of the crossing. Use the shift law to identify the response.
On literal straight sheets (no spectators), this gives a one-sided
orthogonality estimate for sheared tiles.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open Analysis.Langlands ArithmeticGeometry.Langlands

open Logic.Langlands.Pulse

section Panes

variable {L : Mill} {A E : Alphabet} {D : Drum A} {J : Type}
  {X : Texture L D .low J} {Y : Texture L D .high J}
  {p q : Port A E} {C : Climate L.S} {b c : Band} {k : Nat.Primes}

/-- Low recipe inputs plus cold. -/
def blue (C : Climate L.S) (X : Texture L D .low J) (b : Band) (x : J) :=
  X.flag C b x + (L.slot .low b).play ((D.cold C).scale (Nat.card J))

/-- Tween test for one shot, before texture multiples. -/
def Tween (C : Climate L.S) (X : Texture L D .low J) (Y : Texture L D .high J)
    (p q : Port A E) (b c : Band) (k : Nat.Primes) (t : ℝ) : Prop :=
  ∀ (x y : J) (i : (X.pix b).pane) (j : (Y.pix c).pane),
    0 < (shot .low k).area ((X.pix b).shape i) ((Y.pix c).shape j) →
      -t ≤ pairing (L.S.run p (X.tag C b x i + D.cold C)) (L.S.run q (Y.tag C c y j))

lemma floor (hc : C.Valid) : Tween C X Y p q b c k D.f := by
  intro x y i j _
  let u := X.tag C b x i + D.cold C
  let v := Y.tag C c y j
  have self (p : Port A E) (z : L.S.Flag A) :
      dist (L.S.run p z) 0 ^ 2 = pairing z z := by
    rw [← pairing_self, Score2.pairing_eq, Rack.pair_run, ← Score2.pairing_eq]
  have hu : dist (L.S.run p u) 0 ^ 2 ≤ D.f := by
    unfold u
    have m := X.tag_meter hc x i
    rw [self, ← Score2.coneAdd_eq, pairing_coneAdd_self, m.power, m.cold, D.pair_cold hc]
    linarith [(X.power_bounds x).1]
  have hv : dist (L.S.run q v) 0 ^ 2 ≤ D.f := by
    rw [self, (Y.tag_meter hc y j).power, one_pow, one_mul]; exact (Y.power_bounds y).2
  refine (neg_le_neg ?_).trans ((abs_le.mp (abs_pairing_le (L.S.run p u) (L.S.run q v))).1)
  nlinarith

lemma Tween.echo {t : ℝ} (tw : Tween C X Y p q b c k t)
    (w : L.Works) (good : L.K.good k) (hb : b.Good) (hc : c.Good)
    (ha : 0 < (shot .low k).area (b.shape L.D .low) (c.shape L.D .high)) (x y : J) :
    -((Nat.card J : ℝ)^2 * t) ≤ hit (shot .low k)
      ((L.slot .low b).run p (blue C X b x))
      ((L.slot .high c).run q (Y.flag C c y)) := by
  obtain ⟨i, j, hij, g⟩ := exists_le_hit_paint w
    ⟨⟨good, Nat.one_pos⟩, hb.short .., hc.short ..⟩ ha (X.pix b) (Y.pix c)
    (fun i => (L.S.run p (X.tag C b x i + D.cold C)).scale (Nat.card J))
    (fun j => (L.S.run q (Y.tag C c y j)).scale (Nat.card J))
  have nn := Nat.cast_nonneg (α := ℝ) (Nat.card J)
  have f := w.sound.toSlotLaw
  simp only [Pixel.paint_scale _ f, Pixel.paint_run _ f, Pixel.paint_add _ f,
    Pixel.paint_const _ f, ← Rack.run_scale] at g

  rw [blue, Texture.flag, Screen.play_scale, ← Score2.dilate_eq, ← Score2.dilate_eq,
    ← Score2.coneAdd_eq, ← dilate_coneAdd _ _ nn, Score2.coneAdd_eq, Score2.dilate_eq]
  refine le_trans ?_ g
  rw [Rack.run_scale, Rack.run_scale, ← Score2.dilate_eq, ← Score2.dilate_eq,
    pairing_dilate _ _ nn, pairing_dilate_right _ _ nn, ← mul_assoc, ← sq, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (tw x y i j hij) (sq_nonneg _)

end Panes

variable [Scope] [Clock] [Lamps] {M : Mission} {L : ∀ [Tick], Stage M}
  {P : ∀ [Tick], ℝ}

section Reels

variable {bot : ∀ [Tick], Bot L.toMill}
  {A E : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
  {J : Type} [Fintype J] [Nonempty J]
  {R : ∀ [Tick], Reel L.toMill D .low J}
  {S : ∀ [Tick], Reel L.toMill D .high J}

lemma slanted (w : World L P) (g : Drum.Good D) (e : Engine bot)
    (pays : Recipe.BoardPays L.toMill) (hr : Glows R) (hs : Glows S)
    (p q : ∀ [Tick], Port A E)
    (t : ∀ [Tick], ℝ) (m : Moderate base (ink t))
    (trail : Trail L.toMill R.band S.band (fun k =>
      ∀ (i j : ∀ [Tick], Row), Often
        (Tween L.C R.texture S.texture p q (R.window i) (S.window j) k t))) :
    -((Nat.card J : HR)^2 * ink t) ≤
      dot (L.F.board.run p (R.center L.C)) (L.F.board.run q S.z) := by
  obtain ⟨l, Z, rare, tw⟩ := trail
  obtain ⟨y, hy, h⟩ := hr.center w g pays e
  rw [(h.run p).gsubst_dot (hs.steam.tame.run q)]
  refine le_trans ?_ (l.crossing (σ := J) (τ := J)
    (x := blue L.C R.texture) (y := S.texture.flag L.C)
    w.works hr.journey hs.journey hy hs.steam hs.ready p q
    (-((Nat.card J : ℝ)^2 * t)) ?_)
  · simp only [ink_neg, sq, mul_assoc, ink_nat_mul, le_rfl]

  have scale (x : ∀ [Tick], ℝ) (mx : Moderate base (glim x)) :
      Moderate base (glim (-((Nat.card J : ℝ)^2 * x))) := by
    rw [glim_neg, glim_mul, glim_std]
    exact ((limited_std _).moderate.mul mx).neg
  intro u j v
  refine ⟨scale _ (moderate_ink.mp m), Z, _, rare, scale _ g.size, ?_⟩
  intro i k hk ha
  constructor
  · intro hZ
    apply ink_le
    pulse [w.works, l.good, hk, (hr.journey.row i).good, (hs.journey.row j).good, ha,
      tw k hk hZ i j] with w good zone left right area test
    exact test.echo w (good _ zone) left right area u v
  · intro _
    apply ink_le
    pulse [w.works, l.good, hk, (hr.journey.row i).good, (hs.journey.row j).good, ha, w.climate]
      with w good zone left right area c
    exact (floor c).echo w (good _ zone) left right area u v

end Reels

variable [Tile.ExposureAPI] [EN.PredictionResults]
  {k : ℝ} {B : ∀ [Tick], Pack.Box ℝ} {prec : ∀ [Tick], ℝ} {S : ∀ [Tick], Sheet M}
  {V : ∀ [Tick], Alphabet} {amp : ∀ [Tick], ℝ}

public theorem slant (d : ℕ) (pays : Recipe.BoardPays L.toMill)
    (paper : Paper k L P B prec S) (w : Asphalt L P)
    (tune : Tune prec (S.straight V amp)) :
    Slant d k L B prec (S.straight V amp) := by
  intro bot e b c hb hc J m trail _ t shear
  have g := tune.good paper
  have hr := (glows_pair paper.world g hb e (fun i => paved_band d w g (hb.row i))).1
  have hs := (glows_pair paper.world g hc e (fun i => paved_band d w g (hc.row i))).2
  refine slanted paper.world g e pays hr hs (.left ..) t (amp^2 * k * J) m ?_
  obtain ⟨l, Z, rare, test⟩ := trail
  refine ⟨l, Z, rare, ?_⟩
  intro p hp hz i j
  pulse [test p hp hz i j, shear, tune.amp, paper.venue (hb.row i).good (hc.row j).good]
    with test shear ha v
  intro x y _ _ area
  exact Focus.slant ⟨v, test.1, Nat.one_pos, area⟩ test t shear x y ha

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
