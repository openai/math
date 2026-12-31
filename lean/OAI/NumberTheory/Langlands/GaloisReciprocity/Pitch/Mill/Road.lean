module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SeatTranslate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Valid.Send
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Sample
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CrossTitle
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.ForecastLayer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.RadTitle
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Watches

/-!
# Physical travel

Box comparison at any script level. Dry, use cropping. Wet,
the script displays a title (by the ray pane presentation).
Its comparison therefore uses title nesting with the appropriate pitch.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {E : Base} {g : Geo} {κ : Skyview g} {j : ℕ}
    {A : Alphabet} {w : ℝ} {X : Pitch.Box} {W : Window}

namespace Mill

variable (o : Mill R E g κ j)

def line (w X) (m : g.Addr → g.S.Flag A) (z) :=
  o.dry w X (((day g j X).draw m).ge z)

def reel (w X W i) (m : g.Addr → g.S.Flag A) (z) :=
  o.wet w X W (((night κ j X W).draw (m ∘ (κ W (physical j X)).addr i)).ge z)

variable {Y : Pitch.Box} {v : ℝ}

private lemma phys_mono (h : X ≤ Y) : physical j X ≤ physical j Y :=
  ⟨⟨by exact add_le_add_left h.1.1 _,by exact add_le_add_left h.1.2 _⟩,
    mul_le_mul_of_nonneg_left h.2 (octave_pos j).le⟩

private lemma phys_cross {p t a b} (h : Cross p t X Y a b) :
    Cross p t (physical j X) (physical j Y) a b where
  band := by rw [physical_band,physical_band,h.band,← FBand.shift_add,← FBand.shift_add,add_comm]
  age := mul_lt_mul_of_pos_left h.age (octave_pos j)
  le := h.le
  bound := by
    apply h.bound.trans_eq
    rw [crossDepth,crossDepth,physical_band,physical_band,shifted_lower,shifted_lower,
        physical_age,physical_age,min_div_div_right (octave_pos j).le, ← mul_sub]
    field_simp [(octave_pos j).ne']

namespace Valid

variable [R.Coherent] {C : ℝ} {o} (s : o.Valid C)
include s

variable (m : g.Addr → g.S.Flag A) (z : ℝ)

lemma line_larger (h : X ≤ Y) (hy : Y.mass < w) :
    o.line w X m z ≤ o.line w Y m z := by
  have f : (shape g j X).Starts (shape g j Y) :=
    Eventually.of_forall (Box.profile_mono (phys_mono h))
  apply (s.spools.dry_le A (plus hy) _ _).mpr
  unfold day
  rw [← Geo.crop_draw s.sound.toSlotLaw f,Beam.ge_flag,
    s.deck.read_crop s.sound.toSlotLaw f (fits g j hy)]
  exact inf_le_right

lemma line_rad (p) (hx : X.mass < v) (h : v ≤ w) :
    ((o.view A).radG p v w).push (o.line w X m z) = o.line v X m z := by
  have e := mul_le_mul_of_nonneg_left h (octave_pos j).le
  refine (s.spools.dry_rad A (plus hx) e p _).symm.trans ?_
  exact congrArg (o.Q.dry A _) ((s.deck.normal _).read.rad (s.use p) (fits g j hx) e)

private theorem display (i) (hx : X.mass < w) (hp : g.K.good W.p) :
    o.reel w X W i m z =
      o.Q.wet A (octave j * w) W.p W.a W.b
        (title g o.k o.M (octave j * w) W.p (-W.b) (-W.a)
          (physical j X).band (physical j X).profile (fun τ => (m (τ i)).ge z)) := by
  obtain ⟨f,h⟩ := s.printing hx hp
  rw [reel,h,(s.sky W hp (physical j X)).sound.ge_draw]
  exact congrArg _ (f.send_paint (fun τ => (m (τ i)).ge z))

omit s [R.Coherent] in
private lemma size_lt (hx : X.mass < w) : (physical j X).mass < octave j * w := by
  rw [physical_mass]; exact mul_lt_mul_of_pos_left hx (octave_pos j)

lemma reel_near (hx : X.mass < w) (hp : g.K.good W.p)
    {x : (day g j X).Cut A} {ε : ℝ} (e : rdist (((day g j X).draw m).ge z) x ≤ ε) :
    (o.view A).c * rdist (o.reel w X W 0 m z)
      ((o.view A).sp w W.p W.a W.b (o.dry w X x)) ≤ W.len * (ε * X.mass) := by
  have h := s.sky W hp (physical j X)
  have f := Scene.Local.draw h.loc (g.scene_sound s.sound.toSlotLaw _) h.sound m
  rw [reel, ← f, Beam.ge_flag, ← s.wet_beam hx hp, s.wet_dist hx hp,
    mul_comm ε, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_pos W.pos X.mass_pos).le
  apply le_trans _ e
  rw [rdist_eq,rdist_eq, ← h.rk_beam (x := _ ⊔ x), ← h.rk_beam (x := _ ⊓ x)]
  exact sub_le_sub (rk_mono (Monotone.le_map_sup (Beam.monotone _) _ _))
    (rk_mono (Monotone.map_inf_le (Beam.monotone _) _ _))

variable (i : ℤ)

lemma reel_larger (hx : X.mass < w) (hy : Y.mass < w) (h : X ≤ Y)
    (hp : g.K.good W.p) :
    o.reel w X W i m z ≤ o.reel w Y W i m z := by
  rw [s.display m z i hx hp,s.display m z i hy hp,s.spools.wet_le A (plus hx)]
  exact title_le s.seat s.titles hp (size_lt hx) (size_lt hy) (phys_mono h) ..

lemma reel_cross (hx : X.mass < w) (hy : Y.mass < w) {t}
    (h : Cross W.p t Y X W.a W.b) (hp : g.K.good W.p) :
    o.reel w X W i m z ≤ o.reel w Y W (i+t) m z := by
  rw [s.display m z i hx hp,s.display m z _ hy hp,s.spools.wet_le A (plus hx)]
  simpa [Function.comp_def,rebase] using
    title_cross s.seat s.titles hp (size_lt (j := j) hx) (size_lt hy) (phys_cross h)
      (fun τ => (m (τ (i+t))).ge z)

lemma reel_rad (q) (hx : X.mass < v) (h : v ≤ w) (hp : g.K.good W.p) :
    ((E.P.reduce W.p W.a W.b).map ((o.view A).rad q v w)).push
      (o.reel w X W i m z) ≤ o.reel v X W i m z := by
  rw [s.display m z i (hx.trans_le h) hp, s.display m z i hx hp]

  have e := mul_le_mul_of_nonneg_left h (octave_pos j).le
  refine (s.spools.wet_rad A (plus hx) e q ..).symm.trans_le ?_
  rw [s.spools.wet_le A (plus hx)]
  exact titleMove s.seat s.panes (s.use q) (fits g j hx).le e hp s.span ..

variable (hx : X.mass < w) {p : Nat.Primes} (hp : g.K.good p)
include hx hp

lemma reel_slide {a b c d} (ab cd) (ha : a ≤ c) (hb : b ≤ d) :
    ((E.prime p).slide a b c d ((o.view A).T w).obj).push
      (o.reel w X ⟨p,a,b,ab⟩ i m z) ≤ o.reel w X ⟨p,c,d,cd⟩ i m z := by
  rw [s.display _ _ _ hx (W := ⟨p,a,b,ab⟩) hp,s.display _ _ _ hx (W := ⟨p,c,d,cd⟩) hp]
  refine (s.spools.wet_slide A (plus hx) p ha hb _).symm.trans_le ?_
  dsimp
  rw [s.spools.wet_le A (plus hx)]
  rw [(s.titles hp (Watches.box g.K p (physical j X)) (fits g j hx)).slide
      (neg_le_neg hb) (neg_le_neg ha)]
  exact inf_le_left

lemma reel_move {a b c d} (ab cd) (h : Arith.width a b = Arith.width c d) :
    (E.prime p).translate h ((o.view A).T w).obj (o.reel w X ⟨p,a,b,ab⟩ i m z) =
      o.reel w X ⟨p,c,d,cd⟩ i m z := by
  rw [s.display _ _ _ hx (W := ⟨p,a,b,ab⟩) hp,s.display _ _ _ hx (W := ⟨p,c,d,cd⟩) hp]
  refine (s.spools.wet_move A (plus hx) p h _).symm.trans ?_
  exact congrArg (o.Q.wet A _ p c d)
    ((s.titles hp (Watches.box g.K p (physical j X)) (fits g j hx)).translate _
      ((s.seat.station (s.seat.retained hp)).move_sp _ _ (flip_width h))
      (o.k.move_elength _ _ _ (flip_width h)) _)

end Valid
end Mill
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
