module

public import OAI.NumberTheory.RankCircuits.Ramp.Arm
public import OAI.NumberTheory.RankCircuits.Ramp.Inset
public import OAI.NumberTheory.RankCircuits.Ramp.Rewrap

/-!
Decoded row shifts using the noisy marker signal. The packet moves
by advance on a single axis. The measured row coordinate moves by
our estimate of the true movement, using the observed marker and
the overheard bits. Here we track the error of the row shadow through
centered lifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

section Standard
variable {E : EC.Env} {r : Rack} {u : EC.Job E}

/-- Error coefficient for the row shift. -/
def thaw (x : r.Packet u) (y : r.Marks u) (b : r.Bits E) : r.Col → ℝ
  | .inl k => torLift (y k - x.1 k)
  | .inr j => (b j).val - ((x.2.1 j).val : ℝ)

theorem signal_covers (x : r.Packet u) (y : r.Marks u) (b : r.Bits E)
    (c : r.Col) {n : ℕ} (dn : n ∣ u.d) (z : ZMod n) :
    Covers ((Rack.signal y b c - Rack.signal x.1 x.2.1 c) • z)
      (thaw x y b c * torLift z) := by
  rw [zsmul_eq_mul]
  refine Covers.mul ?_ (covers_lift z)
  rcases c with k|j
  · refine ⟨_, ?_, rfl⟩
    have : ((Rack.signal y b (.inl k) -
        Rack.signal x.1 x.2.1 (.inl k) : ℤ) : ZMod u.d)
        = ↑(y k - x.1 k).valMinAbs := by simp [Rack.signal]
    simpa only [map_intCast] using congrArg (ZMod.castHom dn (ZMod n)) this
  · exact ⟨_, rfl, by simp [thaw,Rack.signal]⟩

end Standard

/-- Keep first factor, shift second depending on first factor. -/
def skewShift {A B : Type} [AddGroup B] (f : A → B) : Equiv.Perm (A × B) where
  toFun y := (y.1, y.2 + f y.1)
  invFun y := (y.1, y.2 - f y.1)
  left_inv := by intro; simp
  right_inv := by intro; simp

private theorem shadow_err {E : EC.Env} {r : Rack} {u : EC.Job E}
    (v : r.Row) (n : ℕ)
    (a : r.Letter u v.1 ≃+ (ZMod n × ZMod n))
    (dn : n ∣ u.d)
    (c : r.Col) (z : EC.Grid u.d)
    (x : r.Packet u) (b : r.Bits E)
    (y : r.Marks u × (ZMod n × ZMod n)) :
    let line := a (r.chop u v.1 z)
    let x' := Rack.advance (Pi.single (v,c) z) x
    let y' := skewShift (fun m => Rack.signal m b c • line) y
    let e := (y'.2 - a (x'.2.2.1 v)) - (y.2 - a (x.2.2.1 v))
    Covers e.1 (thaw x y.1 b c * torLift line.1) ∧
    Covers e.2 (thaw x y.1 b c * torLift line.2) := by
  intro line x' y' e
  have eq : e = (Rack.signal y.1 b c - Rack.signal x.1 x.2.1 c) • line := by
    unfold e x'
    rw [Rack.letter_single,map_add,map_zsmul,sub_smul,
      show y'.2 = y.2 + Rack.signal y.1 b c • line by rfl]
    unfold line; abel
  rw [eq]
  exact ⟨signal_covers x y.1 b c dn line.1, signal_covers x y.1 b c dn line.2⟩


variable (E : EC.Env) (r : Row)

abbrev Joint := Marks E ×ᵢ Room E (rowLevel r)

variable (a : Arm E (rowLevel r)) (c : Col) (z : GridM E)

/-- Chopped displacement in row coordinates. -/
@[internal] def stepLine : Room E (rowLevel r) :=
  coord a (chop (rowLevel r) z)

@[internal] def ferry : Bits E ⟶ᵢ HPerm (Joint E r) :=
  ★[v:=stepLine E r a z](fun b => skewShift (fun m => Rack.signal m b c • v))

theorem ferry_mark (b : Bits E) (y : Joint E r) :
    ifst (ferry E r a c z b y) = ifst y := by standardize; rfl

@[internal] def slip (s : ℝˢ) (x : Packet E) (y : Marks E) : ℝˢ :=
  ★[b:=glow E s x](thaw x y b c)

theorem slip_mark (k : Marker) (s : ℝˢ) (x : Packet E) (y : Marks E) :
    slip E (markCol k) s x y = markLift E x y k := by standardize; rfl
theorem slip_bit (j : Bit) (s : ℝˢ) (x : Packet E) (y : Marks E) :
    slip E (bitCol j) s x y = missing E s x j := by standardize; rfl

theorem errand (s : ℝˢ) (x : Packet E) (y : Joint E r) :
    let v := shadow E r a x (isnd y)
    let w := shadow E r a (advance (inset r c z) x)
      (isnd (ferry E r a c z (glow E s x) y))
    let t := slip E c s x (ifst y)
    let line := stepLine E r a z
    Wrap (ifst w - ifst v) (t * center (ifst line)) ∧
    Wrap (isnd w - isnd v) (t * center (isnd line)) := by
  standardize
  exact shadow_err r _ a
    (dvd_of_mul_right_eq _ (Rack.side_cut ..)) c z x _ y

end OAI.NumberTheory.RankCircuits.Ramp
