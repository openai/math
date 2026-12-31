module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Turn
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Spool
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.ClimateComparison
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature

/-!
# Jittered reading vs bare, one carry per digit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open ArithmeticGeometry.Langlands.Pack Logic.Langlands.Pulse Real

variable {a : Pad ℝ} [NeZero a.radix] {r n : ℕ} [NeZero n] (S : Alphabet)
open scoped Fin.CommRing

abbrev Hull (a : Pad ℝ) [NeZero a.radix] (r n : ℕ) [NeZero n] (S : Alphabet) :=
  (Base a r n).prod S

/-- Coordinate conversion. -/
def rowIso (a : Pad ℝ) [NeZero a.radix] :
    Veil.Row a ≃ torus a.digits a.radix where
  toFun z i := (ZMod.finEquiv _) (z i)
  invFun z i := (ZMod.finEquiv _).symm (z i)
  left_inv _ := by funext; simp
  right_inv _ := by funext; simp

/-- Pull out the mask and Y for a bare reading. -/
def socket : Port ((torus a.digits a.radix).prod (torus r n))
    (Veil.Label a (Hull a r n S)) where
  get z := (rowIso a z.2.2,z.1.1.2)
  put z x := (((z.1.1.1,x.2),z.1.2),z.2.1,(rowIso a).symm x.1)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := rfl

lemma socket_room {A : Alphabet} (q : Port A S) :
    ∃ p, (socket (a := a) (r := r) (n := n) S).Apart (p : Port A _) :=
  ⟨q.trans ((Port.right ..).trans (.left ..)), fun _ _ _ => rfl⟩


private lemma carry_real (x y : ℝ) (hy : 0 ≤ y) (h : y < 1) :
    ∃ c : Fin 2, ⌊x+y⌋ = ⌊x⌋ + (c.val : ℤ) := by
  have lo := Int.floor_mono (show x ≤ x+y from by linarith)
  have hi := Int.floor_mono (show x+y ≤ x+1 from by linarith)
  rw [Int.floor_add_one] at hi
  by_cases z : ⌊x⌋ = ⌊x+y⌋
  · exact ⟨0,by simp [z]⟩
  · exact ⟨1,by simp; omega⟩

lemma carry (x : ℝ) (t : Veil.Seed a) :
    ∃ c : Fin 2, (ZMod.finEquiv a.radix) (Veil.digit a x t) =
      (⌊(a.radix:ℝ)*x⌋ : ZMod a.radix) + c.val := by
  simp only [Veil.digit,Veil.offset,RingEquiv.apply_symm_apply,
    ← AddCircle.coe_add,Parcel.cell_coe,mul_add]
  have p : 0 < (Veil.span a:ℝ) := by exact_mod_cast NeZero.pos _
  have p' : 0 < (a.radix:ℝ) := by exact_mod_cast NeZero.pos _
  have e : (a.radix:ℝ) * (t.val / (Veil.span a * (a.radix:ℝ))) = t.val / Veil.span a := by
    field_simp
  rw [e]
  obtain ⟨c,g⟩ := carry_real ((a.radix:ℝ)*x) (t.val / Veil.span a)
    (by positivity) (by rw [div_lt_one (by positivity)]; exact_mod_cast t.isLt)
  exact ⟨c,by simp [g]⟩

variable (v : Fin r → ℝ) (θ : Fin a.digits → ℝ)

/-- No jitter. -/
def flat (n : ℕ) [NeZero n] :=
  (Stage.bare n a.radix v θ).trans (socket (a := a) S)

/-- With jitter. -/
def lively (n : ℕ) [NeZero n] : Port (Veil.Row a) (Veil.Label a (Hull a r n S)) :=
  Veil.send (phase (.left ..) v θ)

lemma shift (z : Veil.Label a (Hull a r n S)) :
    ∃ c : Fin a.digits → Fin 2, ∀ j,
      rowIso a ((lively S v θ n).get z) j =
        (flat S v θ n).get z j + ((c j).val : ZMod a.radix) := by
  let y := atPoint z.1.1.2
  choose c g using fun j => carry (a := a) (θ j * (v ⬝ᵥ y)) z.2.1
  refine ⟨c,fun j => ?_⟩
  change (ZMod.finEquiv _) (z.2.2 j + Veil.digit a ((θ j * (v ⬝ᵥ y) : ℝ)) z.2.1)
    = ((ZMod.finEquiv _) (z.2.2 j) + row a.radix v y (θ j) 0) + _
  rw [map_add,g,row,add_zero,add_assoc,mul_assoc]

variable {X : Static} {C : Climate X}

lemma jitter [EN.ReadingComparisonResults] (h : C.Valid) :
    dist (C.tag (flat S v θ n) (temp a)) (C.tag (lively S v θ n) (temp a)) ^ 2 ≤
      temp a ^ 2 * (4 * (a.digits:ℝ)) := by
  choose c e using shift (n := n) S v θ
  have g x y (eq : c x = c y) :
      ((flat S v θ n).get x = (flat S v θ n).get y) ↔
      ((lively S v θ n).get x = (lively S v θ n).get y) := by
    rw [← (rowIso a).injective.eq_iff]
    constructor
    · intro f; funext j; rw [e,e,eq,f]
    · intro f; funext j
      have t := congrFun f j
      rw [e,e,eq,add_left_inj] at t
      exact t
  have cheap : log (Nat.card (Fin a.digits → Fin 2)) ≤ (a.digits:ℝ) := by
    simp only [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  let d := √(a.digits:ℝ)
  have b : (d+d)^2 = 4 * (a.digits:ℝ) := by
    rw [← two_mul,mul_pow,sq_sqrt (by positivity)]; norm_num
  have p : 0 ≤ temp a := Veil.temp_nonneg a
  rw [← b, ← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  refine (h.dist_tag_le _ _ p).trans (mul_le_mul_of_nonneg_left (add_le_add
    (sqrt_le_sqrt ((FinLaw.condEntropy_le_of_code _ _ _ c ?_).trans cheap))
    (sqrt_le_sqrt ((FinLaw.condEntropy_le_of_code _ _ _ c ?_).trans cheap))) p)
  · exact fun x y f e => (g x y e).mpr f
  · exact fun x y f e => (g x y e).mp f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
