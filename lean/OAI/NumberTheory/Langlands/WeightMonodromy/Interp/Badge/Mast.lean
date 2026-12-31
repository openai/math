module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Badge
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Stitch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Texture

/-!
# The two textures on the pressure surface

Recipe inputs and calibration with fixed palette-size and fixed calibration
error in nats. All variation in band location therefore available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Block Real

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

namespace Badge

variable {X : Input p} (r : Badge X)

def target : Side → Alphabet
  | .low => r.left
  | .high => bit p r.f

def read : (s : Side) → X.V r.m → Port (r.target s) r.word
  | .low => r.x
  | .high => r.y

def mast (c : Cartridge X r.m) (s : Side) : Texture c.L r.drum s X.Axis where
  dummy := 0
  X := r.target s
  pix := c.pix s
  read e j i := (r.read s (c.direction s e j i)).trans r.split

lemma size (c : Cartridge X r.m) (s : Side) : (r.mast c s).Size := by
  rw [Texture.Size,X.axes]
  cases s
  · exact r.low_size
  · exact r.high_size

open Ribbon

def palette : (s : Side) → Palette r.drum s X.Axis
  | .low =>
    { panel := pane p r.b
      colors := X.Color
      recode := fun z => (X.low_map r.b z).choose
      error := log X.burden }
  | .high =>
    { panel := pane p r.f
      colors := X.Color
      recode := fun z => (X.high_map r.f z).choose
      error := log X.burden }

lemma palette_cost (s) : (r.palette s).error = log X.burden := by cases s <;> rfl
lemma palette_size (s) : Nat.card (r.palette s).colors = Nat.card X.Color := by cases s <;> rfl
lemma palette_rear (s) : r.drum.level (r.palette s).panel.rear = 0 := by
  cases s <;>
    change _ * log (Nat.card blank) = 0 <;> rw [card_blank,Nat.cast_one,log_one,mul_zero]

lemma code (s : Side) (k : AbsGal ℚ) : ∃ z, ∀ j,
    r.drum.Code _ s j ((r.palette s).recode z)
      ((r.read s (X.row r.m s k j)).trans r.split) (r.palette s).error := by
  cases s with
  | low =>
    refine ⟨X.shade .low k, fun j => ⟨_, _, r.low_codec _, ?_⟩⟩
    rw [show r.trim (X.row r.m .low k j) = X.row r.b .low k j from
      funext fun i => X.red_row (show r.b ≤ r.m from Nat.le_add_right ..) ..]
    exact (X.low_map ..).choose_spec k rfl j
  | high =>
    refine ⟨X.shade .high k, fun j => ⟨_, _, r.high_codec _, ?_⟩⟩
    rw [show r.raiseDir (X.row r.m .high k j) = X.row r.f .high k j from
      funext fun i => X.red_row (show r.f ≤ r.m from Nat.le_add_left ..) ..]
    exact (X.high_map ..).choose_spec k rfl j

theorem calibrated {Q K : ℝ} {d : ℕ} {c : Cartridge X r.m}
    (hc : c.Valid Q K d) (s : Side) {e : Band} (he : e.Good) :
    (r.palette s).Calibrates (r.mast c s) e := by
  constructor
  · rw [palette_cost]
    apply log_nonneg
    have := (Fact.out : p.Prime).pos
    exact_mod_cast (show 0 < X.burden by unfold Input.burden; positivity)
  obtain ⟨g,hg,h⟩ := hc.adapt s he
  refine ⟨g,hg,fun z i _ t => ?_⟩
  obtain ⟨k,p⟩ := h z
  obtain ⟨a,b⟩ := r.code s k
  refine ⟨a,fun j => ?_⟩
  have := b j
  rw [← p j (i j) (t j)] at this
  exact this

private lemma loop :
    (r.split.trans (.left ..)).trans r.drum.mount = .refl _ := by
  let f := (r.split.trans (.left ..)).trans r.drum.mount
  refine Port.ext (fun a b => ?_)
  exact (r.return_read (f.put a b)).symm.trans (f.get_put a b)

theorem read_stroke (c : Cartridge X r.m) (s e j i) :
    ((r.mast c s).stroke e j).tag c.C i =
      c.C.tag (r.read s (c.direction s e j i)) r.drum.amp := by
  change c.C.tag ((r.read s _).trans ((r.split.trans (.left ..)).trans r.drum.mount)) _ = _
  rw [loop, Port.trans_refl]

omit [PeriodRings] in
private lemma extend {A C T E : Alphabet} {x : Port E A} {c : Port C A} {t : Port T C}
    (h : Packed x c t) (B : Alphabet) :
    Packed (x.trans (.left A B)) (c.prod (.refl B)) (t.trans (.left C B)) where
  reads e := h.reads e
  full {u v} e g := by
    change (c.get u.1,u.2) = (c.get v.1,v.2) at g
    obtain ⟨g,k⟩ := Prod.mk.inj g
    exact Prod.ext (h.full e g) k
  size := by
    change _ * Nat.card (C × B) = _ * Nat.card (A × B)
    rw [Nat.card_prod,Nat.card_prod, ← mul_assoc, ← mul_assoc,h.size]

theorem kept (c : Cartridge X r.m) (e j) : ((r.mast c .low).stroke e j).Kept :=
  fun i => ⟨_, _, extend (r.low_codec (c.direction .low e j i)) _⟩

end Badge
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
