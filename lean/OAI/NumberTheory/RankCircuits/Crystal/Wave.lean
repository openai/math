module
-- OAI.NumberTheory.EllipticRank changes: pointed observation in Pod.
public import OAI.NumberTheory.RankCircuits.Crystal.Hue
public import OAI.NumberTheory.RankCircuits.Marker.Move
public import OAI.NumberTheory.RankCircuits.HGridMap
public import OAI.NumberTheory.RankCircuits.Crystal.Maneuver

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth

variable (E : EC.Env)

abbrev Couple := Legs ⟶ᵢ GridM E
abbrev Cord := Col ⟶ᵢ Couple E

@[internal] def CoupleAut : Obj := ★[u := job E](AddAut (Wire.Duo u))

instance : Zero (CoupleAut E) := ⟨★(0)⟩
instance : Add (CoupleAut E) := ⟨fun f g => ★(f+g)⟩
instance : Neg (CoupleAut E) := ⟨fun f => ★(-f)⟩

variable {E}

@[internal] def caper (f : CoupleAut E) (x : Couple E) : Couple E := ★(f x)

abbrev Tone (E : EC.Env) := EC.HGridAut (masterN E)
abbrev ToneEnd (E : EC.Env) := EC.HGridEnd (masterN E)

@[internal] def plain (f : Tone E) : CoupleAut E := ★(Wire.plain f)
@[internal] def inclineBy (g : ToneEnd E) : CoupleAut E := ★(Wire.inclineBy g)

@[simp] lemma plain_h (f : Tone E) (x) : caper (plain f) x 0 = f (x 0) := by standardize; rfl
@[simp] lemma plain_v (f : Tone E) (x) : caper (plain f) x 1 = x 1 := by standardize; rfl

@[simp] lemma incline_h (g : ToneEnd E) (x) : caper (inclineBy g) x 0 = x 0 := by standardize; rfl
@[simp] lemma incline_v (g : ToneEnd E) (x) : caper (inclineBy g) x 1 = x 1 - g (x 0) := by
  standardize; rfl

lemma plain_add (f g : Tone E) :
    plain (f+g) = plain f + plain g := by standardize; exact Wire.plain_add ..

lemma inclineBy_add (g k : ToneEnd E) :
    inclineBy (g+k) = inclineBy g + inclineBy k := by
  standardize; exact Wire.inclineBy_add ..

lemma inclineBy_plain (g : ToneEnd E) (f : Tone E) :
    inclineBy g + plain f = plain f + inclineBy (EC.gridComp g (EC.gridEnd f)) := by
  standardize; exact Wire.inclineBy_plain ..

@[simp] lemma inclineBy_zero : inclineBy (0 : ToneEnd E) = 0 := by
  standardize; exact Wire.inclineBy_zero

variable (a : Duet)

@[internal] def thread (v : Cord E) : Registry E := ★(Wire.thread a v)

@[internal] def twirl (f : CoupleAut E) (ρ : Registry E) : Registry E :=
  ★(Wire.twirl a f ρ)

@[internal] def block (ρ : Registry E) : Cord E := ★(Wire.block a ρ)

lemma block_apply (ρ : Registry E) (j i) :
    block a ρ j i = ρ (ipair (duetRow a i) j) := by standardize; rfl

@[internal] def FlatOn (ρ : Registry E) : Prop := ★(Wire.block a ρ = 0)

lemma flatOn_iff (ρ : Registry E) :
    FlatOn a ρ ↔ ∀ i j, ρ (ipair (duetRow a i) j) = 0 := by
  standardize
  exact ⟨fun h i j => congrFun (congrFun h j) i,
    fun h => funext fun _ => funext fun _ => h ..⟩

@[simp] lemma thread_at (v : Cord E) (i j) :
    thread a v (ipair (duetRow a i) j) = v j i := by
  standardize; exact Wire.thread_at ..

lemma thread_out (v : Cord E) (k) (hk : ∀ i, duetRow a i ≠ k) (j) :
    thread a v (ipair k j) = 0 := by
  standardize with hk; exact Wire.thread_out _ _ hk _

@[internal] def castCord (f : CoupleAut E) (v : Cord E) : Cord E := ★(Wire.castCord f v)
lemma castCord_apply (f : CoupleAut E) (v) (j) :
    castCord f v j = caper f (v j) := by standardize; rfl

variable (f g : CoupleAut E) (ρ : Registry E)

lemma twirl_at (i j) :
    twirl a f ρ (ipair (duetRow a i) j) = caper f (block a ρ j) i := by
  standardize
  exact congrFun (congrFun (Wire.twirl_block a f ρ) j) i

lemma twirl_out (k) (hk : ∀ i, duetRow a i ≠ k) (j) :
    twirl a f ρ (ipair k j) = ρ (ipair k j) := by
  standardize with hk
  rw [Wire.twirl_def, Pi.add_apply, Wire.thread_out _ _ hk, add_zero]

/-- Deck spin, on lanes. -/
@[internal] def spin : HPerm (Cell E) := ★(Wire.spin a f)

lemma spin_add : spin a (f+g) = spin a f * spin a g := by standardize; exact Wire.spin_add ..

@[simp] lemma spin_zero : spin a (0 : CoupleAut E) = 1 := by
  standardize; exact Wire.spin_zero ..

@[simp] lemma spin_neg : spin a (-f) = (spin a f)⁻¹ := by
  standardize; exact Wire.spin_neg ..

lemma spin_shift :
    spin a f * cellShift ρ = cellShift (twirl a f ρ) * spin a f := by
  standardize; exact Wire.spin_shift ..

lemma spin_thread (v) :
    spin a f * cellShift (thread a v) =
      cellShift (thread a (castCord f v)) * spin a f := by
  standardize; exact Wire.spin_thread ..

lemma spin_flat (h : FlatOn a ρ) : Commute (spin a f) (cellShift ρ) := by
  show _ * _ = _ * _
  standardize with h; exact (Wire.spin_flat _ _ _ h).eq

lemma spin_move (s : Move) (b) : Commute (spin a f) (moveCell E s b) := by
  show _ * _ = _ * _
  standardize; exact (Wire.painted_spin ..).eq

variable (A : Tone E)
lemma spin_plain_eq (b : Duet) (h : duetRow a 0 = duetRow b 0) :
    spin a (plain A) = spin b (plain A) := by
  standardize with h; exact Wire.spin_plain_eq _ _ _ h

lemma spin_plain_flat (h : ∀ j, ρ (ipair (duetRow a 0) j) = 0) :
    Commute (spin a (plain A)) (cellShift ρ) := by
  show _ * _ = _ * _
  standardize with h; exact (Wire.spin_plain_flat _ _ _ h).eq

abbrev Note (E : EC.Env) (a : Duet) := Legs ⟶ᵢ Letter E (ifst a)

@[internal] def note (x : Packet E) : Note E a := ★(Wire.note a x)

@[internal] def playCell : HPerm (Packet E) := ★(Wire.playNote a f)

lemma spin_obs (x) :
    observe (spin a f x) = hearPod (playCell a f) (observe x) := by
  standardize; exact Wire.spin_obs ..

end OAI.NumberTheory.RankCircuits.Crystal.Deck
