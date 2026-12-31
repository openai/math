module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Unhide
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Phase
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Cross.Couple
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Shear

/-!
# Valve: the simultaneous lens gate

On each pair of pixels across a shot, this gate undoes the hide shift
and also adds a coarse correction to each x. We prove the three
finite formulas for negative state, digit increments and high probes.
These work after any further specialization of those pixels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage Port


namespace Arena

variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N] {D : L.Sensor N}
  {P : Panel D} {S : Selection P} {n : ℕ} [NeZero n] (A : Arena S n)

namespace Scan

variable {A} {b c : Band} (s : A.Scan c)
  (i : L.pane .low b) (j : L.pane .high c)

/-- High row displacement. -/
def rot (v : Fin M.r → ℝ) (o : A.O) : ZMod N :=
  row N (L.dir .high c M.d j) v s.θ (s.offset j o)

/-- Correct all x's by one (lifted) coarse row displacement. -/
def adjust (v : Fin M.r → ℝ) : Perm A.Disk :=
  steer fun o => Equiv.addRight
    (fun _ => tooth (N*P.m) (-(s.rot j v o)))

def tweak : Perm A.All :=
  steer fun w => duo (s.adjust j (A.H.coarse w.2)) 1

def valve : Perm A.All :=
  (s.tweak j).trans (A.wrap b i).symm

lemma valve_w (k : Fin A.h) : Coasts (A.w k) 1 (s.valve i j) := fun _ _ => rfl

lemma undo_valve {R : Rack} (z : R.Flag A.All) :
    rename (s.valve i j) (rename (A.wrap b i) z) = rename (s.tweak j) z := by
  rw [rename_comp]; congr 1
  exact Equiv.ext (fun w => (A.wrap b i).apply_symm_apply _)

variable {K J : ℕ} {F : ℝ} {X : Screen L.S}

/-- Bound after the valve for the negative state, on a further specialization
of low pixel i. The high pixel j supplies data for the valve only. -/
lemma valve_start (h : A.Awake K F J) (d : log (Nat.card A.Disk) ≤ exp (2*F))
    (p : Beam (L.F.slot ((L.pix .low b).shape i)) X) :
    let q := p.comp ((L.pix .low b).proj L.F i)
    dist (rename (s.valve i j) (q.flag (A.start b))) (q.flag (A.plain b)) ≤ K / √F := by
  let q := p.comp ((L.pix .low b).proj L.F i)
  have u : q.flag (A.start b) = rename (A.wrap b i) (q.flag (A.plain b)) := by
    rw [A.start_rotate b h.slot, Beam.flag_comp, Pixel.rotate, Pixel.proj_fuse _ h.slot, rename,
      Beam.flag_run, Beam.flag_comp]; rfl
  have ap : A.grid.Apart A.disk := fun _ _ _ => rfl
  let tag := L.S.run (.left A.H.Grid A.Disk) A.H.residue
  have split :
      q.flag (A.plain b) =
      X.run A.cabin (q.flag (A.H.pad b)) + X.run ap.pair (X.play tag) := by
    rw [plain, Beam.flag_run]
    change X.run _ (q.flag ((L.slot .low b).adjoin _ _)) = _
    rw [Beam.flag_adjoin, Screen.adjoin, Rack.run_add, ← Rack.run_trans, ← Rack.run_trans]
    dsimp only [tag]
    rw [Screen.play_run, ← Rack.run_trans, ap.left_pair]; rfl
  let g := steer (fun w => s.adjust j (A.H.coarse w))
  have coast : Coasts ap.pair g (s.tweak j) := fun _ _ => rfl
  have fixed : Coasts A.cabin 1 (s.tweak j) := fun _ _ => rfl
  change dist (rename _ (q.flag _)) (q.flag _) ≤ _
  rw [u, undo_valve, split, rename_add, fixed.fixed, coast.renamed]
  apply (plus_lip ..).trans
  rw [dist_self, zero_add, Rack.dist_run, rename, ← Screen.play_run, Screen.dist_play, dist_comm]
  exact (mul_le_of_le_one_left dist_nonneg X.rank_le_one).trans
    (h.good.steady A.Disk d (s.adjust j))

lemma valve_click (h : A.Awake K F J)
    (p : Beam (L.slot .low b) X)
    (k : Fin S.len) (v : Fin A.h) :
    rename (s.valve i j) (p.flag (A.click b k v)) = p.flag (A.click b k v) :=
  h.fixed b k v p _ (fun _ => rfl) (fun _ => rfl)

abbrev turn : Perm ((Sensor.Grid M n A.O).prod D.carrier) :=
  D.turn s.θ c s.offset j

/-- Effective port for a gated scan at a pixel pair. -/
def out (v : Fin A.h) : Port D.carrier A.All :=
  (((right _ _).trans (pull (s.turn j))).trans (A.pickup v)).trans (pull (s.valve i j))

lemma valve_scan (h : L.F.SlotLaw)
    (p : Beam (L.F.slot ((L.pix .high c).shape j)) X)
    (v : Fin A.h) :
    let q := p.comp ((L.pix .high c).proj L.F j)
    rename (s.valve i j) (q.flag (s.scan v)) =
      (X.run (s.out i j v) (q.flag ((Tone.treble D).note .high c .whole))).scale A.gain := by
  dsimp only
  rw [scan, Beam.flag_scale, rename_scale, Beam.flag_run, Sensor.probe, Pixel.rotate,
    Beam.flag_comp, Pixel.proj_fuse _ h, rename, rename,
    Beam.flag_run, Beam.flag_run, Beam.flag_run,
    ← Rack.run_trans, ← Rack.run_trans, ← Rack.run_trans, Beam.flag_comp]; rfl

private lemma pullback_one {A B : Alphabet} (p : Port A B) (g : Perm B) (e : Coasts p 1 g) :
    p.trans (pull g) = p := by
  rw [e.pullback]; rfl

lemma out_left (v : Fin A.h) :
    (left _ _).trans (s.out i j v) = A.w v := by
  let w := left D.W (circle N)
  let r := right (Sensor.Grid M n A.O) D.carrier
  have e : Coasts (w.trans r) 1 (s.turn j) := fun _ _ => rfl
  rw [out, ← trans_assoc, ← trans_assoc, ← trans_assoc, pullback_one _ _ e,
    trans_assoc w r, pickup, Apart.right_pair, plug_left]
  exact pullback_one _ _ (s.valve_w i j v)

open ZMod

/-- Net coarse displacement read by the positive port. -/
def beat (z : A.All) : ZMod N :=
  let d := col n (L.dir .low b M.d i) (A.u (A.word.get z))
  let o := A.outer.get z
  let y : Fin M.r → ZMod n := A.y.get z
  s.rot j (atPoint (y + d)) o - s.rot j (A.H.coarse (A.grid.get z)) o

lemma out_get (v : Fin A.h) (z : A.All) :
    (s.out i j v).get z =
      ((A.w v).get z, cell N (toAddCircle ((A.x v).get z)) + s.beat i j z) := by
  let x : ZMod (N*P.m) := (A.x v).get z
  let o := A.outer.get z
  let y : Fin M.r → ZMod n := A.y.get z
  let d := col n (L.dir .low b M.d i) (A.u (A.word.get z))
  let w := (A.w v).get z
  let k := s.rot j (A.H.coarse (A.grid.get z)) o
  have e : (s.out i j v).get z =
      (w, cell N (toAddCircle (x + tooth (N*P.m) (-k))) +
        s.rot j (atPoint ((Equiv.addRight (-d)).symm y)) o) := rfl
  have yd : (Equiv.addRight (-d)).symm y = y + d := by simp
  rw [e, cell_move_self (dvd_mul_right ..), yd]
  congr 1
  change cell N (toAddCircle x) + -k + s.rot j (atPoint (y + d)) o =
    cell N (toAddCircle x) + (s.rot j (atPoint (y + d)) o - k)
  abel

variable {l : ℕ} [NeZero l]

lemma lift_get (dig : S.Word → ZMod l) (hl : l ∣ P.m) (v : Fin A.h) (z : A.All) :
    (A.liftPort dig v).get z =
      ((A.w v).get z, cell N (toAddCircle ((A.x v).get z) + toAddCircle (dig (A.word.get z)))) := by
  let x : ZMod (N*P.m) := (A.x v).get z
  let d := dig (A.word.get z)
  have e : (A.liftPort dig v).get z =
      ((A.w v).get z, cell N (toAddCircle (x + tooth (N*P.m) d))) := rfl
  rw [e, map_add, tooth_angle (hl.trans (dvd_mul_left _ _))]

/-- Coarse phase beat close to desired digit shift on non-boundary y.
For pairs cut by a lens; may vary even at fixed prime. -/
def Audible (F : ℝ) (dig : S.Word → ZMod l) : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧
    M.r * (2*δ + 3 / n) ≤ exp (-5*F) ∧
    ∀ z : A.All, Interior δ (A.y.get z) →
      dist (toAddCircle (s.beat i j z)) (toAddCircle (dig (A.word.get z))) ≤ 8 / N

private lemma via_port {B C : Alphabet} (f : Port B C)
    (p : B → Prop) (q : C → Prop) (sub : ∀ c, q c → p (f.get c))
    {e : ℝ} (h : Nat.card {b // p b} ≤ e * Nat.card B) :
    Nat.card {c // q c} ≤ e * Nat.card C := by
  obtain ⟨G,g,rfl⟩ := f.exists_gate
  let w := g.toEquiv.symm
  let t (x : {c // q c}) : {b // p b} × G := (⟨(w x.val).1, sub _ x.prop⟩, (w x.val).2)
  have inj : Function.Injective t := fun _ _ h =>
    Subtype.ext (w.injective (Prod.ext (congrArg (fun z => z.1.val) h) ((Prod.mk.inj h).2)))
  have le := Nat.card_le_card_of_injective t inj
  have card : Nat.card C = Nat.card B * Nat.card G :=
    (Nat.card_congr w).trans (Nat.card_prod _ _)
  rw [Nat.card_prod] at le
  rw [card, Nat.cast_mul, ← mul_assoc]
  exact le_trans (by exact_mod_cast le) (mul_le_mul_of_nonneg_right h (by positivity))

lemma valve_motion (dig : S.Word → ZMod l) (hl : l ∣ P.m)
    (aud : s.Audible i j F dig) (v : Fin A.h)
    {x : L.S.Flag D.carrier} (hx : D.Stable K F x) :
    dist (L.S.run (A.liftPort dig v) x) (L.S.run (s.out i j v) x) ≤ K / √F := by
  obtain ⟨δ,hδ,edge,aud⟩ := aud
  apply hx.motion
  · intro z; rw [lift_get dig hl, out_get]
  · refine via_port A.y (fun y => ¬ Interior δ y) _ ?_ ?_
    · intro z bad inside
      apply bad
      rw [lift_get dig hl, out_get]
      exact few_move _ _ _ (aud z inside)
    · exact (card_outer_le hδ).trans (mul_le_mul_of_nonneg_right edge (by positivity))

end Scan
end Arena

/-! ### Applying the valve at a crossing -/


open Real Stage


namespace Arena.Scan

variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N] {D : L.Sensor N}
  {P : Panel D} {S : Selection P} {n : ℕ} [NeZero n] (A : Arena S n)

variable {A} {b c : Band} (s : A.Scan c) (x : Cross L b c)

/-- Mosaic gate. -/
def wires (t : x.Tile) := pull (s.valve t.1 t.2)

abbrev turnLens (z : x.Z.Flag A.All) :=
  x.mosaic.channels (s.wires x) z

/-- Mosaic ports from the positive carrier. -/
def ports (v : Fin A.h) (t : x.Tile) :=
  s.out t.1 t.2 v

variable {x}

lemma turn_focus (hx : x.Live) (z : x.Z.Flag A.All) (t : x.Tile) :
    (hx.focus t).flag (s.turnLens x z) =
      rename (s.valve t.1 t.2) ((hx.focus t).flag z) := by
  rw [turnLens, Mosaic.channels, hx.pick, Beam.flag_run]; rfl

variable {K J : ℕ} {F : ℝ}

lemma turn_start (hx : x.Live) (h : A.Awake K F J)
    (d : log (Nat.card A.Disk) ≤ exp (2*F)) :
    dist (s.turnLens x (x.left.flag (A.start b))) (x.left.flag (A.plain b)) ≤ K / √F := by
  apply hx.dist_le (by positivity); intro t _
  rw [turn_focus, hx.left, hx.left, ← Beam.flag_comp, ← Beam.flag_comp]
  exact s.valve_start t.1 t.2 h d (x.seeL t)

lemma turn_click (hx : x.Live) (h : A.Awake K F J)
    (i : Fin S.len) (v : Fin A.h) :
    s.turnLens x (x.left.flag (A.click b i v)) =
      x.left.flag (A.click b i v) := by
  apply hx.eq; intro t _
  rw [turn_focus, ← Beam.flag_comp]
  exact s.valve_click t.1 t.2 h _ i v

lemma turn_scan (hx : x.Live) (v : Fin A.h) :
    s.turnLens x (x.right.flag (s.scan v)) =
      (x.mosaic.channels (s.ports x v) (x.right.flag ((Tone.treble D).note .high c .whole))).scale A.gain := by
  apply hx.eq; intro t _
  rw [turn_focus, Beam.flag_scale, Mosaic.channels, hx.pick, Beam.flag_run,
    hx.right, hx.right, ← Beam.flag_comp, ← Beam.flag_comp]
  exact s.valve_scan t.1 t.2 hx.works.sound.toSlotLaw (x.seeR t) v

variable {l : ℕ} [NeZero l]

def Near (x : Cross L b c) (F : ℝ) (dig : S.Word → ZMod l) : Prop :=
  ∀ t, x.Touch t → s.Audible t.1 t.2 F dig

lemma lift_link (K : ℕ) (dig : S.Word → ZMod l) (hl : l ∣ P.m)
    (near : s.Near x F dig) (v : Fin A.h) :
    x.Link K F (fun _ => A.liftPort dig v) (s.ports x v) := by
  constructor
  · intro t; rw [ports, out_left, liftPort_left]
  · intro t ht q h
    exact s.valve_motion _ _ dig hl (near t ht) _ h

end Arena.Scan

namespace Arena

variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N] {D : L.Sensor N}
  {P : Panel D} {S : Selection P} {n : ℕ} [NeZero n] (A : Arena S n)

variable {b c : Band} (x : Cross L b c)
  {l : ℕ} [NeZero l]

lemma mix_lift (dig : S.Word → ZMod l)
    (a : Bool → Tone D) (branch : x.Tile → Bool) (v : Fin A.h) :
    x.mosaic.mix branch (fun k => x.left.flag (A.lift b dig (a k) v)) =
      (x.mosaic.channels (fun _ => A.liftPort dig v)
        (x.mosaic.mix branch (fun k => x.left.flag ((a k).note .low b .whole)))).scale A.gain := by
  simp only [lift, Beam.flag_scale, Beam.flag_run]
  rw [Mosaic.mix_scale, Mosaic.mix_run, Mosaic.channels_const]

variable {x} {K : ℕ} {F : ℝ}

/-- Blind lift increments have nonnegative specialized pairing
with the plain start, even with mixing across tiles. -/
lemma blind_nonneg (hx : x.Live)
    (hd : D.Good K F n) (hb : FitsBand F b) (g : 0 ≤ A.gain)
    (a : Bool → Tone D) (branch : x.Tile → Bool) (v : Fin A.h) :
    0 ≤ pairing (x.mosaic.mix branch
        (fun k => x.left.flag (A.lift b (l := l) 0 (a k) v))) (x.left.flag (A.plain b)) := by
  simp only [lift, liftPort_zero, ← Rack.run_scale]
  exact hx.nonneg branch ((A.front_box v).pre_right P.port).symm _
    (fun k => ((a k).centered .low hx.works.sound.toSlotLaw hd hb .whole).scale g)
    (A.H.plain b)

end Arena

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
