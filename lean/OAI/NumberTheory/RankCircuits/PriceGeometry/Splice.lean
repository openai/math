module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Slant
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Grid

/-!
# Shaving one coordinate: wire estimate

A four-terminal version before splicing into an arbitrary moving-leg
problem. Large-slope coordinate, bounded log-size excess. Following the
splicing methods in OAI.NumberTheory.Transcendence/Tensor/WireGeometry/Crossing and OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot

variable {S : Type}

def Near (d : S → S → ℝ) (site : Knot → S) (t length h η : ℝ) : Prop :=
  ∀ i j, |d (site i) (site j) - |coord t i - coord t j| * length| *
    (1 + |h|) ≤ η

variable {t length : ℝ}

private lemma Near.err {d : S → S → ℝ} {site : Knot → S} {h η : ℝ}
    (hn : Near d site t length h η)
    {A v : ℝ} (ha : 0 ≤ A) (hv : 0 ≤ v) (hb : v ≤ A * (1+|h|))
    (i j : Knot) :
    |v * d (site i) (site j) - v * (|coord t i - coord t j| * length)| ≤ A*η := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hv]
  refine le_trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) ?_
  rw [mul_assoc, mul_comm (1 + |h|)]
  exact mul_le_mul_of_nonneg_left (hn i j) ha

section
variable {K X Y : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)
  [Fintype X] [Fintype Y]

/-- A four-terminal tensor allows both a stay and a pull bound, the
latter with prescribed slope. -/
def Routes (V : Quad X Y → K) (site : Knot → S) (t s e : ℝ) (q : Knot) : Prop :=
  ∀ (i j : Knot), j = i ∨ j = q →
    p.val ((Layout.wire (site i) (site j) X).prod (Layout.wire (site R) (site L) Y)) V ≤
      ↑(p.dist (site R) (site L) * vol Y + (coord t i - coord t j) * s + e)

private lemma abs_LR (ht : t ∈ Set.Icc 0 1) (i : Knot) :
    |coord t L - coord t i| = coord t i ∧ |coord t R - coord t i| = 1 - coord t i := by
  simpa [coord, Set.mem_Icc] using coord_mem ht i

/-- Ideal-coordinate estimate when q=L or R. -/
private lemma ideal (ht : t ∈ Set.Icc 0 1)
    {s r u : ℝ} {q q' : Knot}
    (hq : (q = L ∧ q' = R ∧ (r-u)*length ≤ s) ∨
      (q = R ∧ q' = L ∧ (r-u)*length ≤ -s))
    (i j : Knot) (hj : j = i ∨ j = q) :
    u * (|coord t q' - coord t i| * length + |coord t q - coord t j| * length) +
        r * (|coord t i - coord t j| * length) ≤
      length * u + (coord t i - coord t j) * s := by
  rw [abs_sub_comm (coord t i)]
  rcases hj with rfl | rfl
  · rcases hq with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;>
      rw [(abs_LR ht _).1, (abs_LR ht _).2, sub_self, abs_zero] <;> exact le_of_eq (by ring)
  · rw [sub_self, abs_zero]
    rcases hq with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;>
      rw [(abs_LR ht _).1, (abs_LR ht _).2, coord]
    · linarith only [mul_le_mul_of_nonneg_right h (coord_mem ht i).1]
    · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (coord_mem ht i).2)]

private lemma by_charge (ht : t ∈ Set.Icc 0 1) {s r : ℝ} {q q' : Knot}
    (hq : (q = L ∧ q' = R ∧ (r-vol Y)*length ≤ s) ∨
      (q = R ∧ q' = L ∧ (r-vol Y)*length ≤ -s))
    {site : Knot → S} {h η : ℝ} (hn : Near p.dist site t length h η)
    [Nonempty X] [Nonempty Y]
    {A : ℝ} (ha : 0 ≤ A) (hx : vol X ≤ A * (1+|h|)) (hy : vol Y ≤ A * (1+|h|))
    (hr0 : 0 ≤ r) (hr : r ≤ A * (1+|h|))
    {V : Quad X Y → K}
    (hv : ∀ x y, p.val ((Layout.wire x y X).prod (Layout.wire (site R) (site L) Y)) V ≤
      ↑(charge p.dist x y (site q') (site q) x y (vol X) (vol Y) r))
    : Routes p V site t s (6 * A * η) q := by
  intro i j hj
  refine (hv _ _).trans (WithBot.coe_le_coe.mpr ?_)
  have xe (k) := le_of_abs_le (hn.err ha (vol_nonneg _) hx k k)
  simp only [sub_self, abs_zero, zero_mul, mul_zero, sub_zero] at xe
  have ye := hn.err ha (vol_nonneg _) hy
  have rl := (abs_le.mp (ye R L)).1
  rw [coord, coord, sub_zero, abs_one, one_mul] at rl
  unfold charge
  linarith only [ideal ht hq i j hj, xe i, xe j, le_of_abs_le (ye q' i),
    le_of_abs_le (ye q j), rl, le_of_abs_le (hn.err ha hr0 hr i j)]

private lemma routes_zero (site : Knot → S) (t s e : ℝ) (q : Knot) :
    Routes p (0 : Quad X Y → K) site t s e q := by
  intros i j _
  rw [p.val_zero]
  exact bot_le

private lemma routes_id (ht : t ∈ Set.Icc 0 1) [Nonempty X] {s : ℝ} {q : Knot}
    (hq : (q = L ∧ vol X * length ≤ s) ∨ (q = R ∧ vol X * length ≤ -s))
    {site : Knot → S} {h η : ℝ} (hn : Near p.dist site t length h η)
    {A : ℝ} (ha : 0 ≤ A) (hx : vol X ≤ A * (1+|h|)) :
    Routes p (tmul (wire X K) (wire Unit K)) site t s (6 * A * η) q := by
  have hu : vol Unit = 0 := by simp [vol]
  apply by_charge p ht (r:=vol X) (q':=if q = L then R else L) _ hn ha hx
    (by rw [hu]; positivity) (vol_nonneg _) hx
  · intro x y
    rw [p.val_tmul, p.val_wire, p.val_wire, ← WithBot.coe_add, WithBot.coe_le_coe]
    unfold charge
    change p.dist _ _ * vol X + _ * vol Unit ≤ _
    rw [hu]
    linarith only [mul_nonneg (vol_nonneg X) (add_nonneg (p.dist_nonneg x x) (p.dist_nonneg y y))]
  · rcases hq with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [hu,h]

end

/-- Four-terminal decomposition. Error coefficient uniform as absolute
target slope grows, provided the input leg log-size stays within the
same scale plus a constant. -/
lemma splice (ht : t ∈ Set.Icc 0 1) (hl : 0 ≤ length) {C : ℝ} (hc : 0 ≤ C) (c : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
      {na : Bool} {k : ℝ} (p : QPrice S v na k) [Fintype X] [Nonempty X]
      {site : Knot → S} {h η : ℝ}, Near p.dist site t length h η → vol X ≤ C + |h| →
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → K),
        V + V' = tmul (wire X K) (wire Y K) ∧
        Routes p V site t (length*h + c) (D * η) L ∧
        Routes p V' site t (length*h + c) (D * η) R := by
  let b := c / length
  let A := (1 + exp (C + |b|)) * (C+1)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨6*A, by positivity, ?_⟩
  intro S K X _ v na k p _ _ site h η hn hx
  have hb : vol X + exp (C + |b|) * vol X ≤ A * (1 + |h|) := by
    rw [← one_add_mul]
    unfold A
    rw [mul_assoc _ (C+1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hx, mul_nonneg hc (abs_nonneg h)]
  have hX : vol X ≤ A * (1 + |h|) :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (vol_nonneg X))) hb
  rcases le_or_gt (vol X * length) (length*h+c) with he|he
  · exact ⟨Unit, inferInstance, inferInstance, _,0, add_zero _,
      routes_id p ht (.inl ⟨rfl,he⟩) hn ha hX, routes_zero p _ _ _ _ _⟩
  rcases le_or_gt (vol X * length) (-(length*h+c)) with he'|he'
  · exact ⟨Unit, inferInstance, inferInstance, 0,_, zero_add _, routes_zero p _ _ _ _ _,
      routes_id p ht (.inr ⟨rfl,he'⟩) hn ha hX⟩
  have hpos : 0 < length :=
    hl.lt_of_ne (by intro h0; rw [← h0] at he he'; linarith only [he,he'])
  have heq : (h+b)*length = length*h+c := by
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', mul_comm h]
  rw [← heq] at he he' ⊢
  rw [← neg_mul] at he'
  have hs := lt_of_mul_lt_mul_right he hl
  have hs' := lt_of_mul_lt_mul_right he' hl
  obtain ⟨Y,I,J,_,_,_,_,_,_,f,g,hy,hi,hj,he⟩ := slant v (max_lt hs hs')
  have hfee : vol X + vol Y ≤ A * (1 + |h|) := by
    refine le_trans (add_le_add le_rfl (le_trans hy (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ?_) (vol_nonneg _)))) hb
    have ht : |h| ≤ |h+b| + |b| := by simpa using abs_add_le (h+b) (-b)
    linarith only [hx,ht]
  have hY : vol Y ≤ A * (1 + |h|) :=
    le_trans (le_add_of_nonneg_left (vol_nonneg _)) hfee
  refine ⟨Y, inferInstance, inferInstance, _,_, he, ?_, ?_⟩
  · apply by_charge p ht (r:=vol I) (.inl ⟨rfl,rfl,?_⟩) hn ha hX hY
      (vol_nonneg _) (by linarith only [hi,hfee,hs]) (fun x y => estimate p f ..)
    apply mul_le_mul_of_nonneg_right _ hl
    linarith only [hi]
  · apply by_charge p ht (r:=vol J) (.inr ⟨rfl,rfl,?_⟩) hn ha hX hY
      (vol_nonneg _) (by linarith only [hj,hfee,hs']) (fun x y => estimate_flip p g ..)
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ hl
    linarith only [hj]

end OAI.NumberTheory.RankCircuits.Geo
