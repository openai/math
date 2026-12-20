/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Lamp
public import OAI.NumberTheory.RankCircuits.Flags.Move

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)


open HX HX.Obj

variable {C} [PlaceAPI] {s : Slot} (l : C.z.Live s)
  {X : (C.z.X s).Flag} {u v : C.Line}

include l

theorem fee_move (a : C.Works u) (b : C.Soft v) :
    C.fee s ((C.play s u).move X) v = C.fee s X v := by
  unfold fee
  rw [Iso.leak_move,a.sound l]
  have e := (comm_listen l a.soft b).symm.eq
  change Hom.comp _ _ = Hom.comp _ _ at e
  rw [e,← a.sound l,Iso.leak_move_right]
  congr 2
  ext; simp

theorem fee_d₁ (a : C.Works u) :
    ((C.play s u).move X).d₁ X / (C.z.X s).dim = 2 * C.fee s X u := by
  unfold fee
  rw [Flag.d₁, ← a.sound l,Iso.leak_eq_over]
  rw [Flag.over_eq,Flag.over_eq,sup_comm,Iso.tr_move]
  ring

theorem fee_inv (a : C.Works u) : C.fee s X u⁻¹ = C.fee s X u := by
  apply mul_left_cancel₀ (two_ne_zero' _)
  rw [← fee_d₁ l a.inv, ← fee_d₁ l a,play_inv l a, ← Iso.d₁_move (C.play s u)]
  simp; rw [Flag.d₁_comm]


theorem fee_div (a : C.Works u) (b : C.Works v) :
    ((C.play s u).move X).d₁ ((C.play s v).move X) / (C.z.X s).dim =
      2 * C.fee s X (u/v) := by
  rw [show u/v = v⁻¹ * u by standardize; rw [div_eq_mul_inv,mul_comm],
      ← fee_d₁ l (b.inv.mul a),play_mul l b.inv a, play_inv l b,Iso.move_mul]
  rw [← Iso.d₁_move (C.play s v) ((C.play s v)⁻¹ |>.move _) X,Iso.move_move_inv]

omit l
variable {r g : Scale} {x : C.Loop}

theorem Rest.move (h : C.Rest s X r g) (a : C.Works u) :
    C.Rest s ((C.play s u).move X) r g where
  live := h.live
  gap := h.gap
  scalar t p := by
    rw [fee_move h.live a ((C.quiet_const p).mono h.gap.2)]
    exact h.scalar t p

/-- Two quiet ratios with a common label agree up to a quantitative basic error. -/
theorem Rest.compare (h : C.Rest s X r g) {f f' : Card C.E} {z : Ink} {d d' n : ℕˢ}
    (a : Ratio d z f) (b : Ratio d' z f') (e : d+d' ≤ 2*n)
    (m : r.Mod n) (p : C.Quiet g (C.draw x f)) (q : C.Quiet g (C.draw x f')) :
    ((C.play s (C.draw x f)).move X).d₁ ((C.play s (C.draw x f')).move X) / (C.z.X s).dim
      ≤ₐ[C.G.res r.v]
      2 * (C.G.res n * C.fee s X (C.basic x false) + 2*C.fee s X (C.basic x true)) := by
  rw [fee_div h.live ⟨p.mono h.gap.2,a.bright _⟩ ⟨q.mono h.gap.2,b.bright _⟩]
  have d := a.div b
  rw [show z-z=0 by standardize; simp] at d
  have c := d.unary e x
  rw [show C.draw x (f/f') = C.draw x f / C.draw x f' by standardize; rfl] at c
  trop -triggers only [h.unary m c (p.div q)]
