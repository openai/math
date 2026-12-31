module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Soot
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Path
import Mathlib.Tactic.Ring

/-!
# Ignition

On singleton packets: taking a year beam to a flame for
the effective mask kernel.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Supply Iris Bench Sweep Filter
open scoped Ac Topology

variable {I C : Type} {M : Machine I} {U : UFrame I} {l q : Lamps M}

abbrev filament (q : Lamps M) := ∀ i, Source (q i).H

/-- Read a wide beam test in the actual (narrow) step. -/
structure Lights (U : UFrame I) (k : BeamTest l C) (o : C → ℝ → Plate q)
    (d : ℝ) (r : filament q) : Prop where
  positive : 0 < d
  le : d ≤ k.W
  actual : ∀ᶠ i in U.f, (q i).factor = 1 ∧ (q i).Compatible (r i)
  shaded : ∀ (cs : Finset C) (N : ℝ), ∀ᶠ i in U.f, ∃ S : Lamp.Shade (l i) (q i),
    S.Sound ∧
    (∀ X, S.Reduces (slit (l i).eye (k.τ i (k.W-d)) X) (slit (q i).eye (r i) X)) ∧
    (∀ c ∈ cs, ∀ A, S.Reduces ((k.plate c N).cut i A) ((o c N).cut i A))

variable {x y : Batch M.N} {o : C → ℝ → Plate q}
    {h : Hearth U q} {hx : Fits U q x} {hy : Fits U q y}
    {hz : Fits U q (x.mul y)}
    {A B : I → Tokens}

def penny (M : Machine I) (x : Batch M.N) : Receipts M x :=
  fun i j => Slip.penny M i (word ((x i).term j))


private def raw (M : Machine I) (x y : Batch M.N) {q : Lamps M}
    (o : C → ℝ → Plate q) (cs : Finset C) (N : ℝ) (i : I) :
    (q i).Cut (M.value x i ⊗ₒ M.value y i) :=
  ((q i).eval.map (M.mult i _ _)).pull
    (cs.inf fun c => (o c N).claim (penny M (x.mul y)) i)

section
variable [Serre.Available.{0}] (h hx hy hz o)

private lemma fuse_single (J : ∀ i, Sb (glow q (x.mul y) i)) :
    (fuse h hx hy hz).pull (plateSub hz J) =
      h.setting.plan.sub _ (fun i => ((q i).eval.map (M.mult i _ _)).pull (J i)) := by
  unfold plateSub fuse
  erw [peek, ← Mor.seq_pull, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  exact ((plan U q).sub_pull _ _ _ _).symm

private lemma inf_coupon (cs : Finset C) (N : ℝ) (R : Receipts M (x.mul y)) :
    (cs.inf fun c => coupon hz R o c N) =
      plateSub hz (fun i => cs.inf fun c => (o c N).claim R i) := by
  classical
  induction cs using Finset.induction_on with
  | empty => simp [plateSub]
  | insert _ _ _ ih =>
      simp only [Finset.inf_insert, ih]
      rw [coupon, plateSub, plateSub, plateSub, (plan U q).sub_inf, Mor.pull_inf]

private lemma fuse_raw (cs : Finset C) (N : ℝ) :
    (fuse h hx hy hz).pull (cs.inf fun c => coupon hz (penny M _) o c N) =
      h.setting.plan.sub _ (raw M x y o cs N) := by
  rw [inf_coupon]
  exact fuse_single ..

end

variable (w : h.setting.Watts)
    {d : ℝ} {k : BeamTest l C} {r : filament q}
    (v : Lights U k o d r)

include v in
private lemma stable_year : ∀ᶠ i in U.f, Stable (w i) (r i) :=
  v.actual.mono fun _ vi => stable _ _ fun X Y => (vi.2 X Y).symm

variable (a : Labels M A x) (b : Labels M B y)
    {g : Beam M B} {p : Bulb (wick h hy)} (hp : Superposes b g p)
    (fresh : ∀ᶠ i in U.f, Disjoint (A i) (B i))
    [ShadeTools]

include v a hp fresh

private lemma annual (cs : Finset C) (N : ℝ) :
    ∀ᶠ i in U.f, yard (w i) (r i) (fil p i) (raw M x y o cs N i) =
      g.score k i (A i) cs N d * (M.bench i).rank (a i).aux := by
  filter_upwards [hp, fresh, stable_year w v, v.actual, v.shaded cs N] with i pp f t e s
  obtain ⟨S,hs,hr,u⟩ := s
  let j := (a i).join (b i) f
  have eq : penny M (x.mul y) i = fun _ => Slip.penny M i (A i ∪ B i) := by
    funext m
    refine congrArg (Slip.penny M i) ?_
    rw [j.only m]
    exact j.word_eq
  rw [score k g i (A i) cs N d hs (w i) (r i) hr (fun c => (o c N).cut i _)
    (fun c hc => u c hc _), e.1, one_mul]
  unfold raw Plate.claim
  erw [eq, (a i).joint (b i) hs.narrow (w i) f (fun c => o c N)]
  exact pp _ _ t _ _

variable [Serre.Available.{0}] [GeneralizedBooleanAlgebra C] {Ω : C}

/-- The step flame from a normalized beam. The tester `p` and
superposition depend only on the satellite (see `superpose`);
the flame holds for every eligible root and slit. -/
theorem spark (K : Sb (dish U q (x.mul y))) {m δ c : ℝ} {n : I → ℝ}
    (lampWt : Thread.wt p.lamp = 1)
    (hm : 0 ≤ m) (hn : ∀ᶠ i in U.f, 0 < n i)
    (ha : Tendsto (fun i => n i * (M.bench i).rank (a i).aux) U.f (𝓝 m))
    (price : rk (panel (s := h.setting) (wick h hx) r) = (d / k.W) * (m * c))
    (light : g.Shines k U n A Ω ((1-δ)*c))
    (hk : Dwindles Ω K (coupon hz (penny M _) o)) :
    p.Flame w.stage δ (panel (s := h.setting) (wick h hx) r) ((path h hx hy hz w).pull K) := by
  rw [path, Mor.seq_pull]
  apply flame w p _ r _ (stable_year w v) lampWt
  intro ε pos
  obtain ⟨π,hπ⟩ := hk ε pos
  have s : 0 < m + 1 := add_pos_of_nonneg_of_pos hm zero_lt_one
  obtain ⟨N,hN,z⟩ := (hπ.and (light d v.positive v.le _ (div_pos pos s))).exists
  refine ⟨raw M x y o π.parts N, ?_, ?_⟩
  · rw [← fuse_raw o h hx hy hz]
    exact (Mor.gap_pull ..).trans hN
  · have t : (1-δ) * (d/k.W * (m*c)) - ε <
        m * (d/k.W * ((1-δ)*c) - ε/(m+1)) := by
      rw [mul_sub]
      rw [show (1-δ) * (d/k.W * (m*c)) = m * (d/k.W * ((1-δ)*c)) by ring]
      apply sub_lt_sub_left
      exact (mul_lt_mul_of_pos_right (lt_add_one m) (div_pos pos s)).trans_eq
        (mul_div_cancel₀ _ s.ne')
    filter_upwards [z π, annual w v a b hp fresh π.parts N, hn,
      (ha.mul_const _).eventually_const_le t] with i shine yr hi hi'
    rw [yr, price]
    apply hi'.trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hi).mp shine) ((M.bench i).rank_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
