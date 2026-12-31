module

public import OAI.Optimization.Langlands.Thermal.Slip

/-!
# Taking out the individual discrepancy
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

namespace Pulse

open Probability.Langlands

variable (s : Pulse P W)

def levy (z : ℝ) := 2*C.η 40 * s.bill C.last (s.endCut z)

theorem levy_nn (z) : 0 ≤ s.levy z :=
  mul_nonneg (mul_nonneg (by norm_num) (C.ηpos _).le) (s.bill_nn C.last_pos _)

theorem levy_cost : Costs s.levy (C.η 38) := by
  have h := (P.mint.pays.mul C.θ).add ((P.tail.pays W).mul C.r)
  have b : Costs (fun z => s.bill C.last (s.endCut z)) (C.p^2/2) := by
    apply ((Costs.paid h).mono (fun z => ?_)).relax
    · have k := W.v_bound P
      rw [W.v_eq] at k
      linarith
    · have e : s.bill C.last (s.endCut z) + callPayoff (s.pick C.last).law z ≤
          C.θ * callPayoff P.root.law z + C.r * P.tail.call W z :=
        s.bill_le C.last_pos P.tail.legs z
      have l := (s.pick_mint C.last_pos).center.nn z
      rw [cash] at l
      rw [Tail.pile_eq, cash]
      linarith [C.blend (min z 0)]
  apply (b.mul (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (C.ηpos 40).le)).relax
  linarith [C.down 2 40 38]

def baseline (B : Tail P) (x : W.K) := 𝔼 i, s.q P.b (some i) (B.B i) x

theorem buy (B : Tail P) (z) :
    s.blue 1 B.B (s.endCut z) ≤ s.baseline B (s.endCut z) + s.levy z := by
  have m : C.N * C.last / C.r ≤ 2*C.η 40 := by
    rw [div_le_iff₀ C.rpos]
    linarith [C.reach, mul_le_mul_of_nonneg_left C.rhalf (C.ηpos 40).le]
  let x := s.endCut z
  have e : s.bill 1 x = C.last * s.bill C.last x := by
    have := C.last_pos
    unfold bill
    field_simp
  have a : (C.N / C.r) * s.bill 1 x ≤ s.levy z := by
    rw [e, ← mul_assoc, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right m (s.bill_nn C.last_pos _)
  have hx : s.h x ≠ ⊤ := s.affordable C.last_pos P.tail.legs z
  have k := av_mono (fun i => s.fund zero_lt_one P.bpos.le (B.range i) hx i)
  rw [Finset.expect_add_distrib, Fintype.expect_const] at k
  exact k.trans (add_le_add le_rfl a)

theorem enhanced (z) :
    cash (s.pick 1) z ≤
      (s.baseline P.tail.inwards (s.endCut z) - z * rk (s.endCut z) + min z 0)
        + s.drag z + s.levy z := by
  rw [cash]
  linarith [s.rough z, s.buy P.tail.inwards z]

/-- Any nonnegative envelope for baseline payoff has second moment
at least the contracted signal's, up to p⁻¹¹. -/
theorem transfer (g : s.Good) {f : ℝ → ℝ} {x δ} (nn : ∀ z, 0 ≤ f z)
    (cost : Costs f (x / 2)) (tiny : volume.real P.box * δ ≤ C.η 12)
    (h : ∀ y z, s.baseline P.tail.inwards y - z * rk y + min z 0 ≤ f z + δ) :
    P.tail.inwards.energy W ≤ x + C.η 11 := by
  have ic : IntegrableOn (fun _ => δ) P.box := by unfold Probe.box; exact integrable_const δ
  have i := (s.pick_mint zero_lt_one).pays.1.integrableOn (s := P.box)
  have c := (cost.add (s.drag_cost g)).add s.levy_cost
  have e := c.box (fun z => add_nonneg (add_nonneg (nn z) (s.drag_nn z)) (s.levy_nn z))
    (i.sub' ic) (fun z => by
      linarith [s.enhanced z, h (s.endCut z) z])
  rw [integral_sub i ic, setIntegral_const, smul_eq_mul] at e
  have d : P.tail.inwards.energy W - 2 * (∫ z in P.box, cash (s.pick 1) z) ≤
      3*C.η 1000 :=
    W.deficit (s.good_box g zero_lt_one)
  linarith [C.low 11 12, C.low 12 1000, C.low 12 38, C.ηpos 12]

end Pulse

namespace Tail

variable (B : Tail P)

/-- Halfway between two outgoing signals. -/
def half (i j) := (B.B i).scale (1/2) + (B.B j).scale (1/2)

theorem half_bounded (i j) : (B.half i j).Bounded :=
  ((B.bounded i).scale _).add ((B.bounded j).scale _)

theorem half_mint (i j) : Mint (B.half i j) := by
  have h := B.mint i
  have k := B.mint j
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨P.norm, ?_, (B.half_bounded i j).l2⟩
  rw [half, Score.mean_add (h.l2.scale' _).l1 (k.l2.scale' _).l1, Score.mean_scale _ hp,
    Score.mean_scale _ hp, h.mean, k.mean]
  ring

/-- Averaged midpoint calls. -/
def pool (v : Votes C.Index) (z) :=
  v.av (fun i => v.av (fun j => cash (B.half i j) z))

def power (v : Votes C.Index) :=
  v.av (fun i => v.av (fun j => (B.half i j).pair (B.half i j)))

theorem pool_nn (v) (z) : 0 ≤ B.pool v z :=
  v.ge fun i => v.ge fun j => (B.half_mint i j).center.nn z

theorem pool_pays (v) : Pays (B.pool v) (B.power v / 2) := by
  unfold power
  simp only [← Votes.div]
  exact Pays.av v fun i => Pays.av v fun j => (B.half_mint i j).pays

end Tail

namespace Probe

variable (P : Probe C)

/-- The once-contracted tail. -/
abbrev back := P.tail.inwards

theorem stage (i) : (P.back.B i).d2 (P.tail.B i) ≤ 2*C.η 33 :=
  (shift_short C P.mint.l2 (P.tail.mint i).l2 (P.small _) (P.small _)).trans_eq (by
    change C.η 34 * _ = _
    linarith [C.down 1 34 33])

theorem spacing (h : ¬ P.Collision) {i j} (ne : i ≠ j) :
    C.η 8 / 4 ≤ (P.back.B i).d2 (P.back.B j)^2 := by
  have m : C.η 8 ≤ (P.tail.B i).d2 (P.tail.B j)^2 :=
    le_of_not_gt (fun k => h ⟨i, j, ne, k.le⟩)
  have e : C.η 4 ^ 2 = C.η 8 := by rw [Climate.η, div_pow, one_pow, ← pow_mul]; rfl
  have l : C.η 4 ≤ (P.tail.B i).d2 (P.tail.B j) :=
    le_of_sq_le_sq (e.trans_le m) (Score.d2_nonneg ..)
  rw [← e, show (4:ℝ) = 2^2 by norm_num, ← div_pow]
  apply pow_le_pow_left₀ (div_nonneg (C.ηpos 4).le (by norm_num))
  linarith [Score.d2_triangle (P.tail.mint i).l2 (P.back.mint i).l2 (P.tail.mint j).l2,
    Score.d2_triangle (P.back.mint i).l2 (P.back.mint j).l2 (P.tail.mint j).l2,
    P.stage i, P.stage j, C.low 4 33, C.ηpos 33, Score.d2_comm (P.back.B i) (P.tail.B i)]

theorem outage (h : ¬ P.Collision) (v : Votes C.Index) :
    P.back.power v ≤
      v.av (fun i => (P.back.B i).pair (P.back.B i)) - (C.η 8 / 16) * (1 - v.av v.w) := by
  let f i := (P.back.B i).pair (P.back.B i)
  let g i j := (P.back.half i j).pair (P.back.half i j)
  have k (i j) :
      g i j ≤ (1/2)*f i + (1/2)*f j - (C.η 8 / 16)*(1- if i = j then (1:ℝ) else 0) := by
    have hp : (0:ℝ) ≤ 1/2 := by norm_num
    apply (norm_combo (P.back.mint i).l2 (P.back.mint j).l2 hp hp (by norm_num)).trans
    apply sub_le_sub le_rfl
    split
    · simp; positivity
    · rename_i ne
      linarith [P.spacing h ne]
  have row (i) :
      v.av (g i) ≤ (1/2)*f i + (1/2)*v.av f - (C.η 8 / 16)*(1-v.w i) := by
    apply (v.mono (k i)).trans_eq
    have eq : v.av (fun j => if i = j then (1:ℝ) else 0) = v.w i := by simp [Votes.av]
    rw [v.sub, v.add, v.const, v.mul, v.mul, v.sub, v.const, eq]
  apply (v.mono row).trans_eq
  change _ = v.av f - _
  rw [v.sub, v.add, v.mul, v.const, v.mul, v.sub, v.const]
  ring

end Probe

/-- If midpoint envelopes furnish the baseline bound, we have a collision.
Here `m` describes the cell law and `v` the posterior in each cell. -/
theorem Pulse.collision (s : Pulse P W) (g : s.Good)
    {ι : Type*} [Fintype ι] (m : Votes ι) (v : ι → Votes C.Index)
    (total : ∀ f, m.av (fun j => (v j).av f) = W.v.av f)
    (mixed : m.av (fun j => (v j).av (v j).w) ≤ 1/2)
    {δ} (tiny : volume.real P.box * δ ≤ C.η 12)
    (h : ∀ y z, s.baseline P.back y - z*rk y + min z 0 ≤
      m.av (fun j => P.back.pool (v j) z) + δ) :
    P.Collision := by
  have cost := Pays.av m fun j => P.back.pool_pays (v j)
  rw [m.div] at cost
  have l := s.transfer g (fun z => m.ge (fun j => P.back.pool_nn (v j) z))
    (Costs.paid cost) tiny h
  by_contra k
  have u := m.mono fun j => P.outage k (v j)
  rw [m.sub, m.mul, m.sub, m.const, total, ← Tail.energy] at u
  linarith [C.low 8 10, C.low 10 11, C.ηpos 11, mul_le_mul_of_nonneg_left mixed (C.ηpos 8).le]

end OAI.Optimization.Langlands.Thermal

