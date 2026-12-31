module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.ThermalGate
import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Drop

/-!
# Robust thermostat

Telescope the variable dust first differences, using
convexity of the simplex volume along the ray. Compare
`Kiln.ThermalGate` for the binary proof. Same dials.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust Supply

open Kiln

lemma secant {d : Dial} {P} (h : d.CurveLaw P) {x y z w k : ℝ}
    (hx : 0 < x) (yx : x ≤ y) (zx : x ≤ z) (wy : y ≤ w)
    (hk : 0 < k) (a : (y - x)/k = w - z) :
    (P y - P x)/k ≤ P w - P z := by
  have pos := hx.trans_le yx
  have pz := hx.trans_le zx
  have gap : 0 ≤ w - z := by rw [← a]; exact div_nonneg (by linarith) hk.le
  suffices ∀ n : ℕ, (y^n - x^n)/k ≤ w^n - z^n by
    obtain ⟨c, hc, _, n, _, r⟩ := h
    rw [r _ hx, r _ pos, r _ (pos.trans_le wy), r _ pz,
      ← mul_sub, ← mul_sub, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (this _) hc
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have step (x y : ℝ) : y^(n+1) - x^(n+1) = y*(y^n - x^n) + x^n*(y-x) := by ring
    rw [step, step, add_div, mul_div_assoc, mul_div_assoc (x^n), a]
    have : 0 ≤ y^n - x^n := sub_nonneg.mpr (by gcongr)
    have pw := pos.trans_le wy
    gcongr

open Kiln Vacuum Filter Needle Strings Stove

variable {I : Type} {U : UFrame I} {S : Shelf} {r : I → RateCard} {p : I → Stove}
  {d : Dial} {v : Volume} {s : ℕ} {X Y : Badges} {ar : Badges → ℕ+}
  {f : ∀ i, Repair (p i).g}
  {L : Face} {c : Cell Badge} {J : Finset Badges} {a : ℝ} {t : Tuning}

namespace Batch

variable (b : Batch U S d r v ar f)
include b

variable {R ε δ : ℝ}

local notation "P" => curve v s L

lemma tally (g : Test S ar s L c a t) {u} (small : ∀ j ∈ c.G, t.width j ≤ u)
    (j : J ⊆ c.G) :
    Cap U (scale r c.A)
      (fun i => - packed (f i) ⟨c.A, J⟩)
      (- P a + (P (a+u) - P (a+u - t.debt J))) := by
  induction J using Finset.induction_on with
  | empty =>
    simpa [curve, g.width_base, Tuning.debt] using (b.fresh g.base).neg.cap
  | @insert Y J y ih =>
    have step := b.drop (g.sub j (Finset.insert_nonempty ..)) y
    have jj := (Finset.subset_insert ..).trans j
    refine (((ih jj).add step).congr (.of_forall fun _ => by ring)).mono ?_
    rw [add_assoc, add_le_add_iff_left, ← le_sub_iff_add_le']
    have k : (1:ℝ) ≤ t.arity Y := by exact_mod_cast (t.arity Y).pos
    have m := j (Finset.mem_insert_self ..)
    have e : t.debt (insert Y J) = t.width Y / t.arity Y + t.debt J :=
      Finset.sum_insert y
    have fit := lt_of_le_of_lt (g.mono jj) g.surplus
    have w := small Y m
    have wp := g.grain_pos Y m
    have d : t.width Y / t.arity Y ≤ u := (div_le_self wp.le k).trans w
    rw [sub_sub_sub_cancel_left, e]
    exact secant (b.oven.curve_law g.toFee) (sub_pos.mpr fit)
      (by linarith) (by linarith) (by linarith) (by positivity) (by ring)

lemma debit_cap (g : Test S ar s L c a t) (ha : a ≤ R)
    (small : ∀ j ∈ c.G, t.width j ≤ min R (d.tune.grain R ε δ)) :
    Cap U (scale r c.A) (fun i => debit (f i) c) (cold P c.G a t + d.room R ε δ) := by
  let u := min R (d.tune.grain R ε δ)
  have um : u ≤ R := min_le_left ..
  obtain ⟨j, hj⟩ := g.grains
  have up : 0 < u := (g.grain_pos j hj).trans_le (small j hj)
  have h := b.tally g (u := u) small Finset.Subset.rfl
  refine (((b.column g).cap.add (h.add_zero (b.slack g))).congr ?_).mono ?_
  · exact .of_forall fun i => by unfold debit; ring
  · have law := b.oven.curve_law g.toFee
    have m : P (a - t.debt c.G) ≤ P (a+u - t.debt c.G) :=
      law.mono (sub_pos.mpr g.surplus) (by linarith)
    have q : P (a+u) - P a ≤ d.room R ε δ := calc
      _ ≤ (a+u-a)*d.slope R := law.slope g.pos (by linarith) (by linarith)
      _ ≤ _ := by
        rw [add_sub_cancel_left]
        exact (le_div_iff₀ (d.slope_pos _)).mp (min_le_right ..)
    unfold cold
    linarith

lemma exhaust [Mirror.MirrorKit] [SemiRotorKit.{0, 0}] [RotorKit.{0, 0}] :
    Yield U S d.tune r (fun i => (p i).G.counter) (fun i => (f i).weave) ar v := by
  refine ⟨fun ok h => b.fee ⟨h, ok⟩, ?_⟩
  intro R ε δ hR he hd s L c a t X ok h x k ha hx hg small
  have g : Test S ar s L c a t := ⟨h, ok⟩
  let score := cold (curve v s L) c.G a t
  have room := d.room_lt hR he hd
  obtain ⟨w, m, hp⟩ := exists_between room
  let q := d.offset R ε * d.tolerance R ε δ - w
  obtain ⟨z, hz, zlt⟩ := exists_between (add_lt_add_right m score)
  have pay : z < score - q + d.offset R ε * d.tolerance R ε δ := by unfold q; linarith
  have fog := b.glazed hR (show 0 < ε/4 by positivity) hd g x k ha hx hg (sub_pos.mpr hp)
  have tiny := b.baked.errors g.base g.rightward
  have cap : Cap (era U p) (span p r c.A) (fun w => debit (f w.1) c) (score+d.room R ε δ) :=
    (Cap.reindex_iff (u := scale r c.A) (a := fun i => debit (f i) c)
      (U.bindFst (fun i => (p i).V))).mpr (b.debit_cap g ha small)
  have paid := (cap.add_zero tiny).bound (fun w => scale_pos w.1) hz
  have load := Load.one x.sub g.base.sub k.lags
  have width' : UpTo (2*R) (X ∪ c.A) := by
    intro i
    rw [width_union k.disj, Pi.add_apply, g.width_base, ray]
    split <;> linarith only [ha, hR, hx i]
  filter_upwards [b.live, b.baked.mild he (.unary x),
    b.baked.quiet hR he (load.used x) load width',
    U.eventually_bind.mp paid, U.eventually_bind.mp fog] with i hb m n u v
  intro l hl
  rw [show ε = 4*(ε/4) by ring]
  exact hb.gate g.fits (.unary g.base) g.used (.unary x) (load.used x) k.disj
    (scale_pos _).le (d.tolerance_pos hR he hd).le (d.offset_pos _ he).le
    (d.offset_lt ..) (mul_lt_mul_of_pos_right pay (scale_pos _)) m n u v l hl

end Batch

variable [Mirror.MirrorKit] [SemiRotorKit.{0, 0}] [RotorKit.{0, 0}] [ChartKit]

lemma good (d : Dial) : Good d d.tune := by
  intro I U S r p v b
  exact ⟨⟨fun h => b.rise h, fun h => b.rank h, fun h => b.emit h, fun h => b.square h,
    fun h => b.null h⟩, b.gate, b.joint⟩

public theorem sootKit : SootKit := by
  refine ⟨fun d => ⟨d.tune, good d, ?_⟩⟩
  intro I U S r p v b o ρ l ar f h
  refine Batch.exhaust ⟨b, o, ?_⟩
  filter_upwards [b.burns, l, h] with i hb hl hh using hh.live hb hl

end
end OAI.NumberTheory.Langlands.LatticeModifications.Soot
