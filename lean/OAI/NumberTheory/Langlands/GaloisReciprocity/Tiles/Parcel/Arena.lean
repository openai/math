module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Panel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Segment

/-!
# The digit arena

One alphabet for the low state, recurrence and comparison with
high increments. Negative carrier, outer + many x circles, and
reserve with many W's and digit masks. Circle and W at each substep
index can be reused across segments: needed for just one segment
at a time. Masks are fresh even across segments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage Lab Port


variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N] {D : L.Sensor N}

/-- Selected list from the panel. -/
structure Selection (P : Panel D) where
  len : ℕ
  [pos : NeZero len]
  pick : Fin len ↪ Fin P.count

attribute [instance] Selection.pos

variable {P : Panel D}

namespace Selection

variable (S : Selection P)

abbrev ℓ (i : Fin S.len) := P.ℓ (S.pick i)
abbrev Letter (i : Fin S.len) := circle (S.ℓ i)
abbrev Word := fpi S.Letter

def coord (i : Fin S.len) (w : S.Word) : ZMod (S.ℓ i) := w i

end Selection

structure Arena (S : Selection P) (n : ℕ) [NeZero n] where
  O : Alphabet
  u : S.Word → ℝ
  H : L.HideSensor n S.Word
  h : ℕ
  [steps : NeZero h]
  gain : ℝ

attribute [instance] Arena.steps

namespace Arena

variable {S : Selection P} {n : ℕ} [NeZero n] (A : Arena S n)

abbrev array (B : Alphabet) := fpi (fun _ : Fin A.h => B)

abbrev Disk := A.O.prod (A.array (circle (N * P.m)))
abbrev Reserve := (A.array D.W).prod (A.array S.Word)
abbrev Back := A.Disk.prod A.Reserve

abbrev All := A.H.carrier.prod A.Back

/-! ### Ports -/

abbrev front : Port A.H.carrier A.All := .left _ _
abbrev back : Port A.Back A.All := .right _ _

def cabin : Port (S.Word.prod A.H.W) A.All := (left _ _).trans A.front
def grid : Port A.H.Grid A.All := (right _ _).trans A.front

def word : Port S.Word A.All := (left _ _).trans A.cabin
def y : Port (torus M.r n) A.All := (right _ _).trans A.grid

lemma word_y : A.word.Apart A.y := fun _ _ _ => rfl

def disk : Port A.Disk A.All := (left _ _).trans A.back
def reserve : Port A.Reserve A.All := (right _ _).trans A.back

def outer : Port A.O A.All := (left _ _).trans A.disk
def xs : Port (A.array (circle (N * P.m))) A.All := (right _ _).trans A.disk
def ws : Port (A.array D.W) A.All := (left _ _).trans A.reserve
def ts : Port (A.array S.Word) A.All := (right _ _).trans A.reserve

def x (j : Fin A.h) := (coord _ j).trans A.xs
def w (j : Fin A.h) := (coord _ j).trans A.ws

def mask (i : Fin S.len) (j : Fin A.h) : Port (S.Letter i) A.All :=
  (coord _ i).trans ((coord _ j).trans A.ts)

lemma w_x (j k : Fin A.h) : (A.w j).Apart (A.x k) := fun _ _ _ => rfl

def box (j : Fin A.h) : Port P.Box A.All := (A.w_x j j).pair

def plug (j : Fin A.h) : Port D.carrier A.All := P.port.trans (A.box j)

lemma plug_left (j : Fin A.h) :
    (left _ _).trans (A.plug j) = A.w j := by
  rw [plug, ← trans_assoc, Panel.port, frame_left, box, Apart.left_pair]

lemma front_box (j) : A.front.Apart (A.box j) := fun _ _ _ => rfl
lemma front_mask (i j) : A.front.Apart (A.mask i j) := fun _ _ _ => rfl
lemma word_box (j) : A.word.Apart (A.box j) := fun _ _ _ => rfl
lemma word_mask (i j) : A.word.Apart (A.mask i j) := fun _ _ _ => rfl
lemma mask_box (i j k) : (A.mask i j).Apart (A.box k) := fun _ _ _ => rfl

lemma box_box {j k} (e : j ≠ k) : (A.box j).Apart (A.box k) :=
  apart_pair _
    (apart_pair _ ((apart_coord _ e.symm).post A.ws) (A.w_x _ _)).symm
    (apart_pair _ (A.w_x _ _).symm ((apart_coord _ e.symm).post A.xs)).symm

lemma mask_mask {i j v k} (e : i ≠ v ∨ j ≠ k) : (A.mask i j).Apart (A.mask v k) := by
  by_cases h : j = k
  · subst k; exact (apart_coord _ (e.resolve_right (not_not.mpr rfl))).post _
  · exact (((apart_coord _ h).post _).pre_left _).pre_right _

lemma outer_y : A.outer.Apart A.y := fun _ _ _ => rfl

/-- Probe uses the arena outer and y factors. -/
def reader : Port (Sensor.Grid M n A.O) A.All := A.outer_y.pair

lemma reader_plug (j) : A.reader.Apart (A.plug j) :=
  (show A.reader.Apart (A.box j) from fun _ _ _ => rfl).pre_right _

def pickup (j : Fin A.h) : Port ((Sensor.Grid M n A.O).prod D.carrier) A.All := (A.reader_plug j).pair

/-- Digit read for step (i,j). -/
def digitPort (i : Fin S.len) (j : Fin A.h) : Port (S.Letter i) A.All :=
  mounted (A.word_mask i j) (digit (S.coord i))

variable {l : ℕ} [NeZero l]

/-- Positive carrier port after the desired circle shift. -/
def liftPort (c : S.Word → ZMod l) (j : Fin A.h) : Port D.carrier A.All :=
  P.port.trans (mounted (A.word_box j) (roll _ _ _ c))

lemma liftPort_zero (j : Fin A.h) :
    A.liftPort (l := l) 0 j = A.plug j := by
  rw [liftPort, plug]; congr 1
  have e : roll D.W N P.m (0 : S.Word → ZMod l) = 1 := by
    funext v; ext a
    simp [tooth_zero]
  rw [e, mounted, spin_one, Apart.right_pair]

lemma liftPort_left (c : S.Word → ZMod l) (j : Fin A.h) :
    (left _ _).trans (A.liftPort c j) = A.w j := by
  rw [liftPort, ← trans_assoc, Panel.port, frame_left]
  -- via mount put
  let p := left D.W (circle (N * P.m))
  have e : p.trans (A.box j) = A.w j := (A.w_x j j).left_pair
  rw [← e]
  apply Port.ext; intro z u
  rw [put_trans, mounted_get, mounted_put, put_trans]
  congr 1
  apply (Equiv.symm_apply_eq _).mpr; rfl

def string (i : Fin S.len) : Stringer S.Word (S.Letter i) P.Box A.All A.h where
  ctl := A.word
  a := A.mask i
  b := A.box
  ca := A.word_mask i
  cb := A.word_box
  ab := A.mask_box i
  aa := fun h => A.mask_mask (.inr h)
  bb := A.box_box

/-! ### Flags -/

variable (b : Band)

/-- Negative state and plain variant. -/
def start : (L.slot .low b).Flag A.All :=
  (L.slot .low b).run A.front (A.H.call A.u b)

def plain : (L.slot .low b).Flag A.All :=
  (L.slot .low b).run A.front (A.H.plain b)

/-- Scaled digit. -/
def bead (i : Fin S.len) : (L.slot .low b).Flag (S.Letter i) :=
  (P.button .low b (S.pick i)).scale A.gain

/-- Digit increment. -/
def click (i : Fin S.len) (j : Fin A.h) : (L.slot .low b).Flag A.All :=
  (L.slot .low b).run (A.digitPort i j) (A.bead b i)

/-- Scaled pad. -/
def coin (a : Tone D) : (L.slot .low b).Flag P.Box :=
  (P.pad a .low b).scale A.gain

/-- Arithmetic increment given low tone and target shift c. -/
def lift (c : S.Word → ZMod l) (a : Tone D) (j : Fin A.h) : (L.slot .low b).Flag A.All :=
  ((L.slot .low b).run (A.liftPort c j) (a.note .low b .whole)).scale A.gain

lemma click_eq (i : Fin S.len) :
    A.click b i = (A.string i).left (digit (S.coord i)) (A.bead b i) := rfl

lemma lift_eq (i : Fin S.len) (a : Tone D) :
    A.lift b (S.coord i) a =
      (A.string i).right (roll _ _ _ (S.coord i)) (A.coin b a) := by
  funext j
  rw [lift, liftPort, Rack.run_trans, ← Rack.run_scale]; rfl

lemma away_click (i k : Fin S.len) (j v : Fin A.h) (ne : i ≠ k ∨ j ≠ v) :
    Away ((A.string k).port v) (A.click b i j) := by
  apply away _ (A.bead b i)
  apply mounted_apart
  · exact apart_pair _ (A.word_mask k v) (A.word_box v)
  · exact apart_pair _ (A.mask_mask ne) (A.mask_box i j v)

/-- Digit paths, indexed by completed segments. -/
def path := march (A.start b) (A.click b)
def bare := march (A.plain b) (A.click b)

/-- Arithmetic endpoint from the plain digit path. -/
def gateEnd (i : Fin S.len) (a : Tone D) :=
  hop (A.bare b i.castSucc) (A.lift b (S.coord i) a) (Fin.last _)

lemma away_bare (i : Fin S.len) (j : Fin A.h) :
    Away ((A.string i).port j) (A.bare b i.castSucc) := by
  refine ahead (Away ((A.string i).port j)) (A.plain b) (A.click b) (A.click b i)
    i.castSucc 0 ?_ ?_ ?_
  · exact away (apart_pair _ (A.front_mask i j) (A.front_box j)) _
  · intro k lt v y hy
    exact hy.add ((A.away_click b k i v j (.inl (ne_of_lt (show k < i from lt)))).scale _)
  · intro _ lt; simp at lt

/-- High probe data at a band. -/
structure Scan where
  θ : ℝ
  offset : L.pane .high b → A.O → ℝ

namespace Scan

variable {A b} (s : A.Scan b)

/-- High increment (scaled). -/
def scan (j : Fin A.h) : (L.slot .high b).Flag A.All :=
  ((L.slot .high b).run (A.pickup j) (D.probe s.θ b s.offset)).scale A.gain

end Scan

end Arena

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
