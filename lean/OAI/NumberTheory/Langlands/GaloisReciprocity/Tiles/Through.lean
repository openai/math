module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Binding
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Upgrade
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Through the two gradings

Finite comparison on a page and sum estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {A : Alphabet} {L : Mill} {D : Drum A} {s : Side} {J : Type}
  {P : Panel} {C : Climate L.S}

/-- A hot tag in the rear extension, of limited power. -/
def Gust (D : Drum A) (C : Climate L.S) (s : Side) (R : Alphabet)
    (w : L.S.Flag (A.prod R)) : Prop :=
  ∃ (X : Alphabet) (p : Port X (A.prod R)),
    D.level X ≤ D.level (D.bank s R) ∧ C.tag p D.amp = w

namespace Binding

variable (B : Binding D s J P)
  (T : Texture L D s J)
  (X : Screen L.S)

def through (C : Climate L.S) (k : ℝ) (x : X.Flag (A.prod P.rear)) :=
  (B.second C).run X k ((D.first C s P.rear).run X k x)

/-- Final pairing on a sheet. -/
def prize (C : Climate L.S) (k : ℝ) (z : X.Flag A) (j : J) : ℝ :=
  pairing (B.through X C k (X.run (.left A P.rear) z)) (X.play (B.sheet T C j))

variable {k : ℝ}

variable [Fintype J]

theorem reactive [ProjectionBound] [EN.PredictionResults] [Nonempty J]
    (h : C.Valid) (ha : 0 ≤ D.amp)
    (hx : X.rank = 1) (hk : 1 ≤ k) (z : X.Flag A)
    {b : Band} {j : J} {i : (T.pix b).pane} {e : ℝ} (he : 0 ≤ e)
    (code : D.Code P s j B.e (T.read b j i) e) :
    ∃ u, Gust D C s P.rear u ∧
      pairing z (X.play (T.tag C b j i)) +
        pairing (X.run (.left A P.rear) z) (X.play u) ≤
      B.prize T X C k z j +
        dist (z + X.play (D.low C))
          ((X.play (D.full C)).scale (copies (Nat.card J) s)) ^ 2 / (4*Nat.card J) +
        6*Nat.card J*(D.amp^2*e) +
        3 * (dist z 0 ^ 2 / (2*k)) := by
  obtain ⟨_,t,d,U,zread,g,i1,i2,f,hg,size,err⟩ := code
  let a : ℝ := copies (Nat.card J) s
  let c := sel s ((a-1)*D.amp) (a*D.amp)
  have n : 1 ≤ (Nat.card J : ℝ) := by exact_mod_cast Nat.card_pos
  have nq := zero_lt_one.trans_le n
  have ch : 0 ≤ c ∧ c ≤ Nat.card J * D.amp := by
    dsimp only [c,a]
    cases s with
    | low =>
      simp only [sel,copies]
      exact ⟨mul_nonneg (sub_nonneg.mpr n) ha,
        mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) ha⟩
    | high =>
      simp only [sel,copies,Nat.cast_one]
      exact ⟨by simpa, mul_le_mul_of_nonneg_right n ha⟩
  let y := P.axis (B.e.trans g) s j
  obtain ⟨p,r,joint,near,heat⟩ := upgrade h t zread y f ha ch.1 size err
  let u := D.stack s C (C.tag r D.amp) 0 0
  refine ⟨u, ⟨U,_, D.level_le r, (D.stack_only s h ..).symm⟩, ?_⟩
  let l := Port.left A P.rear
  let v := T.step C j (C.tag (t.trans (.left _ P.rear)) D.amp)
  let w := T.step C j (C.tag y D.amp)
  have up : v + u = T.step C j (C.tag p D.amp) := by
    unfold v u
    rw [T.step_add h,joint]
  let turn := D.first C s P.rear
  have ht : turn.Takes (L.S.run l (T.tag C b j i)) v := T.transforms_tag d h ha _
  have hu : turn.Takes u u := Drum.transforms_stack h (placed_tag h ..) ..
  have hw : (B.second C).Takes w (B.sheet T C j) := B.erase T h ha hg j
  have hn : dist (v+u) w ^ 2 ≤ 4*(D.amp^2*e) := by
    rw [up]; unfold w Texture.step
    rw [D.dist_stack]
    exact near
  let d := L.S.run l (D.heater C a)
  have hc : pairing d (v+u) - pairing d w ≤ 2*Nat.card J*(D.amp^2*e) := by
    rw [up]; unfold w d l Drum.heater Texture.step
    rw [D.stripe_stack s _, D.pairing_sub_stack s h (placed_tag h ..)
      (placed_tag h ..) (placed_tag h ..)]
    exact heat.trans (by
      calc
        _ ≤ 2*(Nat.card J*D.amp)*D.amp*e := by gcongr; exact ch.2
        _ = _ := by ring)
  have cmp := Turn.compare X hx turn (B.second C) (D.first_good h ..)
    ht hu hw nq (zero_lt_one.trans_le hk) hn hc (X.run l z)
  have norm : dist (X.run l z) 0 = dist z 0 := by
    simpa using X.dist_run l z 0
  rw [Screen.play_run, pairing_run, norm] at cmp
  unfold prize through
  refine cmp.trans ?_
  change _ ≤ pairing ((B.second C).run X k (turn.run X k (X.run l z))) _ + _ + _ + _
  gcongr
  exact D.dist_heater h s P.rear X z hk (Nat.cast_nonneg _)

omit [Fintype J] in
private lemma super {W : Alphabet} (z : X.Flag W) (u v : L.S.Flag W) :
    pairing z (X.play u) + pairing z (X.play v) ≤ pairing z (X.play (u+v)) := by
  rw [Screen.play_add,←Score2.coneAdd_eq,pairing_comm z,pairing_comm z,pairing_comm z]
  exact pairing_coneAdd_ge ..

theorem through_track (h : C.Valid) (hk : 0 < k) (x : X.Flag (A.prod P.rear)) (u v : ℝ) :
    pairing x (X.play (D.track C s P.rear u v)) ≤
      pairing (B.through X C k x) (X.play (D.track C s P.rear u v)) +
        dist x 0 ^ 2 / k := by
  let f := D.first C s P.rear
  have gt := (B.second C).pair_run X hk (B.stays_track h u v) (f.run X k x)
  have ft := f.pair_run X hk (Drum.transforms_track h u v) x
  have cost : dist (f.run X k x) 0 ^ 2 / (2*k) ≤ dist x 0 ^ 2 / (2*k) := by
    gcongr; exact f.run_norm X (D.first_good h ..) k x
  unfold through
  linear_combination ft + gt + cost

/-- Rear tag far temperature. -/
def chill (D : Drum A) (s : Side) (q : ℕ) : ℝ :=
  sel s (-((copies q s - 1 : ℝ)*D.amp)) (-(copies q s * D.amp))

theorem sum_prize (h : C.Valid) (hk : 0 < k) (z : X.Flag A) :
    (∑ j, B.prize T X C k z j) +
      pairing z (X.play (D.low C)) +
      copies (Nat.card J) s * pairing z (X.play (D.cold C)) +
      pairing (X.run (.left A P.rear) z)
        (X.play (C.tag (.right A P.rear) (chill D s (Nat.card J)))) ≤
      dist z 0 ^ 2 / k := by
  let a : ℝ := copies (Nat.card J) s
  let x := X.run (.left A P.rear) z
  let y := B.through X C k x
  let u := (a-1)*D.amp
  let v := a*D.amp
  have pos : 0 ≤ a := Nat.cast_nonneg _
  let w := D.track C s P.rear u v
  let n := D.track C s P.rear (-u) (-v)
  have sum : (∑ j, B.prize T X C k z j) + pairing y (X.play n) ≤ 0 := by
    have bd : (∑ j, B.prize T X C k z j) ≤ pairing y (X.play w) :=
      B.sum_le T h (by simp) (super X y)
    refine ((add_le_add bd le_rfl).trans (super X y w n)).trans ?_
    rw [show w+n = 0 from D.track_opposite h ..]
    simp
  have l : pairing z (X.play (D.low C)) + a * pairing z (X.play (D.cold C)) ≤
      pairing z (X.play (D.stripe C (-u) (-v))) := by
    have sy := super X z (D.low C) ((D.cold C).scale a)
    rw [Screen.play_scale, ← Score2.dilate_eq,
      pairing_comm z (dilate ..), pairing_dilate _ _ pos,pairing_comm _ z,
      D.cold_eq h,D.low_eq h,D.stripe_scale h _ _ pos,D.stripe_add h,
      zero_add,mul_neg] at sy
    rw [D.low_eq h,D.cold_eq h,show -u = D.amp + -v by unfold u v; ring]
    exact sy
  let rear := C.tag (.right A P.rear) (chill D s (Nat.card J))
  have rear_le : pairing z (X.play (D.stripe C (-u) (-v))) + pairing x (X.play rear) ≤
      pairing x (X.play n) := by
    have sx := super X (X.run (.left A P.rear) z)
      (L.S.run (.left A P.rear) (D.stripe C (-u) (-v))) rear
    rw [Screen.play_run,pairing_run] at sx
    exact sx
  have run : pairing x (X.play n) ≤ pairing y (X.play n) + dist z 0 ^ 2 / k := by
    have norm : dist x 0 = dist z 0 := by simpa [x] using X.dist_run (.left A P.rear) z 0
    rw [← norm]
    exact B.through_track X h hk x _ _
  linear_combination sum + run + l + rear_le

end Binding

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
