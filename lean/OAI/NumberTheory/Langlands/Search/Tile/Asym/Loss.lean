module

public import OAI.NumberTheory.Langlands.Search.Tile.Asym.Quality

/-!
# Packing losses are negligible

Two exponential estimates. The extremely rare residual cost beats even
the total number of leaves: its exponent magnitude grows like T^10,
while we can bound the leaf count even with a very rough exponent
estimate O(T^6). The other estimate needs the dependence on the
spike threshold; there we use the much smaller tag count.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile.Asym
open Filter Topology Wald Packing

private lemma leaf_bound {g n k : ℕ} (r : Run g n k)
    (hw : (Fintype.card (Win g n) : ℝ) ≤ (T g n : ℝ)^3)
    (hl : (Fintype.card (Lane g n k) : ℝ) ≤ (T g n : ℝ)^2)
    (hp : ∀ a, r.L a + 1 ≤ (T g n : ℝ)^2) :
    (Fintype.card r.Leaf : ℝ) ≤
      Real.exp ((T g n : ℝ)^3 + (g+1) * (T g n : ℝ)^4 + (g+1) * (T g n : ℝ)^6) := by
  let t : ℝ := T g n
  have cap (a : ℝ) : a ≤ Real.exp a := (lt_add_one a).le.trans (Real.add_one_le_exp a)
  have e (x : ℝ) : Real.exp ((g+1)*x) = ∏ _ : Ax g, Real.exp x := by
    rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  have win : (Fintype.card r.Winners : ℝ) ≤ Real.exp ((g+1) * t^4) := by
    rw [Fintype.card_pi, Nat.cast_prod, e]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => ?_
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]
    refine le_trans ?_ (cap _)
    rw [show t^4 = t^2 * t^2 by ring]
    exact mul_le_mul hl ((lt_add_one _).le.trans (hp a)) (by positivity) (sq_nonneg _)
  have traj : (Fintype.card r.Traj : ℝ) ≤ Real.exp ((g+1) * t^6) := by
    rw [Fintype.card_pi, Nat.cast_prod, e]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => ?_
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    push_cast
    refine (pow_le_pow_left₀ (by positivity) ((hp a).trans (cap _)) _).trans ?_
    rw [← Real.exp_nat_mul, turns]
    push_cast
    apply Real.exp_le_exp.mpr
    rw [show t^6 = t^2 * t^2 * t^2 by ring]
    unfold t
    gcongr
  have c : Fintype.card r.Leaf =
      Fintype.card (Win g n) * Fintype.card r.Winners * Fintype.card r.Traj := by
    simp only [Run.Leaf, Run.Batch, Run.Record, Win, Fintype.card_prod]; ring
  rw [c, Nat.cast_mul, Nat.cast_mul, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul (hw.trans (cap _)) win (by positivity) (by positivity))
    traj (by positivity) (by positivity)

variable {I : Type} (d : Setup I)
local notation "limF" => d.W.f
local notation "g" => d.g
local notation "N[" w "]" => d.n (w).2
local notation "b[" w "]" => (B N[w] : ℝ)
local notation "t[" w "]" => (T g N[w] : ℝ)
local notation "m[" w "]" => (M g N[w] : ℝ)

private lemma degTags : ∃ a, d.Deg (fun w => Fintype.card (Tag g N[w])) a := by
  refine ⟨_, ((d.degProd Finset.univ (fun a _ => d.degLab a)).mul d.degWin).congr
    (.of_forall fun w => ?_)⟩
  simp only [Tag, Labels, Fintype.card_prod, Fintype.card_pi, Nat.cast_mul, Nat.cast_prod]

private lemma leaves (k : ℕ) (hk : 0 < k) (z : ℝ) :
    ∀ᶠ w in limF, (Fintype.card (dry (d.cfg w) z k).Leaf : ℝ) ≤
      Real.exp (eps k^2 / 2 * t[w]^10 - (t[w]^2 / 2 + b[w]^2)) := by
  have ds (a) := ((d.degConst (factor_pos k)).mul (degBank d a)).add d.degOne
  have ng : (0:ℝ) ≤ g := by positivity
  have dg := d.degConst (show (0:ℝ) < g+1 by linarith)
  have dx := (((d.degT.pow 3).add (dg.mul (d.degT.pow 4))).add (dg.mul (d.degT.pow 6))).add
    (((d.degT.pow 2).div d.degTwo).add (d.degB.pow 2))
  have dy := (((d.degConst (eps_pos k)).pow 2).div d.degTwo).mul (d.degT.pow 10)
  filter_upwards [d.degWin.le (d.degT.pow 3) (by push_cast; linarith only [ng]),
    (degLane d k hk).le (d.degT.pow 2) (by push_cast; linarith only [ng]),
    eventually_all.mpr (fun a => (ds a).le (d.degT.pow 2) (by
      push_cast
      rw [max_lt_iff]
      split <;> constructor <;> linarith only [ng])),
    dx.le dy (by
      push_cast
      simp only [max_lt_iff]
      exact ⟨⟨⟨by linarith only [ng], by linarith only [ng]⟩, by linarith only [ng]⟩,
        by linarith only [ng], by linarith only [ng]⟩)]
    with w hw hl hs h
  refine (leaf_bound _ hw hl (fun a =>
    (add_le_add (stack_le d.c_pos _ _) le_rfl).trans (hs a))).trans ?_
  exact Real.exp_le_exp.mpr (le_sub_iff_add_le.mpr h)

private lemma cap_bound (c : Caps) (m n : ℕ) {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (rate : c.rate ≤ -a - b - 2) (rare : c.rare = Real.exp (-r))
    (leaf : m ≤ Real.exp (r - (a + b))) :
    c.loss m n ∈ Set.Icc 0 ((2 + n) * Real.exp (-b) * Real.exp (-a)) := by
  rw [Caps.loss, rare]
  constructor
  · positivity
  have t : Real.exp c.rate ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ (1+1) * Real.exp (-r) * Real.exp (r - (a + b)) +
        Real.exp (-a - b - 2) * Real.exp 2 * n := by
          gcongr
    _ = _ := by
      rw [mul_assoc _ (Real.exp (-r)), ← Real.exp_add, ← Real.exp_add,
        mul_assoc (2 + _) (Real.exp (-b)), ← Real.exp_add]
      ring_nf

public lemma loss_lim (z l u : ℝ) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun w => loss (dry (d.cfg w) z k) (d.cfg w) z l u / (d.cfg w).mass)
      limF (𝓝 0) := by
  obtain ⟨_,dt⟩ := degTags d
  have tx := decay d (d.degTwo.add dt) zero_lt_one
  simp_rw [div_one] at tx
  let C := |z| + costCap l u / 2 + 2
  have dx := ((d.degB.pow 2).add (d.degConst (show 0 < C by unfold C costCap; positivity))).le
    ((d.degConst (eps_pos k)).mul d.degΛ) (by
      have ng : (0:ℝ) ≤ g := by positivity
      rw [max_lt_iff]
      constructor <;> linarith only [ng])
  have key : ∀ᶠ w in limF,
      loss (dry (d.cfg w) z k) (d.cfg w) z l u / (d.cfg w).mass ∈
        Set.Icc 0 ((2 + Fintype.card (Tag g N[w])) * Real.exp (-(b[w]^2))) := by
    filter_upwards [leaves d k hk z, dx, tail_mass d] with w hw hc ht
    let c := caps (d.cfg w) z l u (eps k)
    have rate : c.rate ≤ -(t[w]^2/2) - b[w]^2 - 2 := by
      dsimp only [Caps.rate, c, caps]
      unfold C at hc
      linarith only [hc, neg_le_abs z]
    have rare : c.rare = Real.exp (-(eps k^2 / 2 * t[w]^10)) := by
      dsimp only [Caps.rare, c, caps]
      congr 1
      field_simp
    have bnd := cap_bound c _ (Fintype.card (Tag g N[w]))
      (by positivity) (by positivity) rate rare hw
    have hp := (tailBase_pos ..).trans_le ht
    rw [tailBase, neg_div] at ht
    exact ⟨div_nonneg bnd.1 hp.le, (div_le_iff₀ hp).mpr
      (bnd.2.trans (mul_le_mul_of_nonneg_left ht (by positivity)))⟩
  exact squeeze_zero' (key.mono fun _ h => h.1) (key.mono fun _ h => h.2) tx

end OAI.NumberTheory.Langlands.Search.Tile.Asym
