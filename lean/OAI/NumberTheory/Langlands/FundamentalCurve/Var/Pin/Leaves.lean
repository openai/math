module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Coarse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench.Dict
public import OAI.NumberTheory.Langlands.FlagChain.FlagFlatten

/-!
Flattening and covariance.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {M : ModeAlg} {ι L : Type} [Fintype ι]
variable [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}

variable {G : FlagChain L n} {m : Fin n → ℕ} (F : ∀ i, FlagChain (G.Cell i) (m i))

local notation "H" => G.flatten F
local notation "idx(" i ", " j ")" => finSigmaFinEquiv (n := m) ⟨i, j⟩

def openLeaf (i j) : (F i).Cell j ≃o (H).Cell idx(i,j) where
  toFun x := ⟨x.val.val, by rw [G.flatten_lo]; exact x.lower,
    by rw [G.flatten_hi]; exact x.upper⟩
  invFun x :=
    have l := (G.flatten_lo F i j).ge.trans x.lower
    have u := x.upper.trans (G.flatten_hi F i j).le
    ⟨⟨x.val, (F i |>.lo j).lower.trans l, u.trans (F i |>.hi j).upper⟩, l, u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma val_leaf (i j) (x) : (openLeaf F i j x).val = x.val.val := rfl

lemma rk_leaf (i j) (x) : rk (openLeaf F i j x) = rk x := by
  rw [RankIcc.rk_eq, val_leaf, G.flatten_lo, RankIcc.rk_eq x, RankIcc.rk_eq, RankIcc.rk_eq,
    sub_sub_sub_cancel_right]

def leaves (V : ∀ i, G.Cell i) : ∀ k, (H).Cell k :=
  Equiv.piCongrLeft (H).Cell finSigmaFinEquiv
    (fun z => openLeaf F z.1 z.2 (project (F z.1) z.2 (V z.1)))

lemma leaves_at (V) (i j) :
    leaves F V idx(i,j) = openLeaf F i j (project (F i) j (V i)) := by
  rw [leaves, Equiv.piCongrLeft_apply_apply]

namespace Room

variable (r : Room M ι L)

lemma v_rate (i j) (hp : 0 < (F i).mass j) (Y) :
    rate (F i) (r.bench G Y i).v j =
      M.eval (r.mean H idx(i,j) - r.mean G i) Y := by
  have e := r.eval_mean H idx(i,j) Y
  rw [G.flatten_mass, G.flatten_lo, G.flatten_hi] at e
  rw [rate, div_eq_iff hp.ne', M.sub_eval, LinearMap.sub_apply, sub_mul, e]
  simp only [inc, bench, FlagChain.mass]
  ring

variable {F r}

namespace Valid

variable (h : r.Valid) (hg : r.regular G)
variable (hf : ∀ i k, r.reg ((F i).cut k).val) (hp : ∀ i j, 0 < (F i).mass j)

include hg hf in
omit [Fintype ι] in
lemma regular_leaves : r.regular H :=
  G.flatten_all F (by simpa using hg 0) hf

include h hg hf hp

lemma h_rate (i j) (Y) :
    rate (F i) (r.bench G Y i).h j =
      M.eval (r.mean H idx(i,j) - r.mean G i) r.X := by
  change rate _ (r.bench G r.X i).h _ = _
  rw [← r.v_rate F i j (hp i j), rate, rate, inc, inc,
    h.bench_agree hg i (x := (F i).hi j) (hf i _),
    h.bench_agree hg i (x := (F i).lo j) (hf i _)]

lemma dict (i j) (Y) :
    ((r.bench G Y i).branch (F i) j).Dict (r.bench H Y idx(i,j)) (openLeaf F i j) where
  reg _ := Iff.rfl
  rank := rk_leaf F i j
  h x := by
    change _ = trim _ _ _ _
    rw [trim, h.h_rate hg hf hp, M.sub_eval]
    simp only [bench, cellD, rk_leaf, val_leaf, LinearMap.sub_apply, G.flatten_lo]
    rw [RankIcc.rk_eq x]
    ring
  v x := by
    change _ = trim _ _ _ _
    rw [trim, r.v_rate F i j (hp i j), M.sub_eval]
    simp only [bench, cellD, rk_leaf, val_leaf, LinearMap.sub_apply, G.flatten_lo]
    rw [RankIcc.rk_eq x]
    ring

lemma residual_leaves {Y} (hy : M.PSD (Y-r.X)) :
    r.residualEuler G Y + ∑ i, ∑ j, (r.bench G Y i).loss (F i) r.D j ≤
      r.residualEuler H Y := by
  unfold residualEuler
  rw [show ∀ a b c : ℝ, a-b+c=a-(b-c) by intros; ring]
  apply sub_le_sub_left
  rw [FlagChain.sum_finSigma, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp_rw [G.flatten_mass, Bench.loss, h.h_rate hg hf hp, fun j => r.v_rate F i j (hp i j)]
  have mz : ∑ j, (F i).mass j • (r.mean H idx(i,j) - r.mean G i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, (F i).sum_mass, G.rk_top_cell, r.mass_mean]
    simp_rw [← G.flatten_mass F i, r.mass_mean, G.flatten_hi, G.flatten_lo]
    exact sub_eq_zero.mpr ((F i).sum_sub fun x => r.g x.val)
  have herm (j) : (r.mean H idx(i,j) - r.mean G i).IsHermitian :=
    (h.herm_mean (regular_leaves hg hf) _).sub (h.herm_mean hg _)
  simpa only [FlagChain.sum_mass, G.rk_top_cell] using!
    covar h.D_ge hy _ (F i).mass_nonneg _ _ herm mz

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Room.Valid
