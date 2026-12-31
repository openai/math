module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Spin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Apart

/-!
# Sharpness on wires and in a pool ring
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open Filter Topology
open scoped Ac
open Shadow Wires
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}

variable (h : F.Good s) {w : P.Word}
include h

lemma put_inv {u : d.Rˣ} (x : IsoA w.obj w.obj) (hu : F.put w x.hom = u) :
    F.put w x.inv = ↑(u⁻¹ : d.Rˣ) := by
  have a : F.put w x.inv * (u : d.R) = 1 := by rw [← hu, ← h.seq, x.hom_inv, h.aid]
  simpa [mul_assoc] using congrArg (· * (↑(u⁻¹ : d.Rˣ) : d.R)) a

lemma put_twice (x : IsoA w.obj w.obj) (n : ℕ) :
    F.put w (twice x n).hom = F.put w x.hom ^ (2 ^ n) := by
  induction n with
  | zero => simp [twice]
  | succ n ih =>
    change F.put w ((twice x n).hom ≫ₐ _) = _
    rw [h.seq, ih, pow_succ, pow_mul, pow_two]


variable [W.Laws]

lemma Dyad.sharp_put (a : Dyad w.obj) {u v : d.Rˣ}
    (hu : F.put w a.x.hom = u) (hv : F.put w a.y.hom = v) :
    Frame.Sharp s u v ↔ a.Sharp := by
  let r := (W.size w.obj)⁻¹
  have cr : r ≠ 0 := (h.pres w).pos.ne'
  have c : Commute u v := Commute.units_of_val (by
    unfold Commute SemiconjBy
    rw [← hu, ← hv, ← h.seq, ← h.seq, a.comm])
  have eq (n : ℕ) :
      (s.height ((u : d.R) ^ (2 ^ n)) +
        s.height ((v : d.R) ^ (2 ^ n)) -
        s.height (((u / v : d.Rˣ) : d.R) ^ (2 ^ n))) / 2 ^ n =
      slip (twice a.x n) (twice a.y n) / 2^n * r := by
    have ex : F.put w (twice a.x n).hom = (u : d.R) ^ (2 ^ n) := by rw [put_twice h, hu]
    have ey : F.put w (twice a.y n).hom = (v : d.R) ^ (2 ^ n) := by rw [put_twice h, hv]
    have q : F.put w ((twice a.y n).inv ≫ₐ (twice a.x n).hom) =
        ((u / v : d.Rˣ) : d.R) ^ (2 ^ n) := by
      rw [← Units.val_pow_eq_pow_val] at ey
      rw [h.seq, put_inv h _ ey, ex, div_eq_mul_inv]
      rw [← Units.val_pow_eq_pow_val (u * _), c.inv_right.mul_pow, inv_pow]
      rfl
    have hx := rat_twice a.rx n
    have hy := rat_twice a.ry n
    have hr := W.seq.rat ((W.inverse _).rat hy) hx
    rw [← ex, ← ey, ← q, (h.pres w).height hx, (h.pres w).height hy, (h.pres w).height hr, slip]
    dsimp [r]
    ring
  unfold Frame.Sharp Dyad.Sharp
  simp only [eq]
  constructor
  · intro hz
    simpa only [mul_assoc, mul_inv_cancel₀ cr, mul_one, zero_mul] using hz.mul_const r⁻¹
  · intro hz
    simpa only [zero_mul] using hz.mul_const r

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
