module
public import OAI.NumberTheory.RankCircuits.Glaze.Diffraction
public import OAI.NumberTheory.RankCircuits.Freeze.Bow
public import OAI.NumberTheory.RankCircuits.Spectral.Kernel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real EC Spectral

variable {E : Env} {J : Job E} {m c : ℕ}

/-- Push spectrum grid to a subgroup. -/
def compressGrid (e : J.d = m*c) (x : Grid J.d) : Grid m :=
  ⟨c • (x:Pt), mem_grid.mpr (by rw [←mul_smul, ←e, Grid.val_killed])⟩

def subBow (h : m ∣ J.d) : Bichar (Grid m) J.K where
  toFun x y := ⟨_,J.chi_mem (h.trans (J.d_dvd.trans J.main_dvd)) x y⟩
  nz x y e := (Grid.chi m).nz x y (congrArg J.incl e)
  left _ _ _ := J.incl.injective ((Grid.chi m).left ..)
  right _ _ _ := J.incl.injective ((Grid.chi m).right ..)

lemma incl_subBow (h : m ∣ J.d) (x y : Grid m) :
    J.incl (subBow h x y) = Grid.chi m x y := rfl

variable [NeZero m]

lemma subBow_perfect (h : m ∣ J.d) : (subBow h).Perfect where
  self x := J.incl.injective ((Grid.perfect _).self x)
  detect x p := (Grid.perfect _).detect x fun y => congrArg J.incl (p y)

omit [NeZero m] in
lemma subBow_compress (e : J.d = m*c) (h : m ∣ J.d) (x : Grid J.d) (y : Grid m) :
    subBow h (compressGrid e x) y = J.bow x (Grid.inc h y) := by
  apply J.incl.injective
  have g : pr (c • (x:Pt).up) = (compressGrid e x : Pt) := by rw [map_nsmul,pr_up]; rfl
  rw [incl_subBow,J.incl_bow, Grid.chi_eq g (pr_up y), Grid.chi_def, phase.nsmul_right, ←pow_mul,
    show c*(m*2)=J.d*2 by rw [e]; ring]
  rfl

lemma kernel_axis (h : m ∣ J.d) (g : Arch J.K) (f : Grid m → J.K) (x y : Grid m) :
    g (kern (subBow h) f (y-x)) =
      (Fintype.card (Grid m) : ℂ)⁻¹ * J.arch g (EC.fourier (fun p => J.incl (f p)) (x-y)) := by
  rw [kern,map_div₀,map_natCast,← inv_mul_eq_div, ←J.arch_incl g,
    map_sum]
  simp only [map_mul, incl_subBow]
  have mirror p : Grid.chi m (y-x) p = Grid.chi m p (x-y) := by
    rw [←neg_sub x y,Bichar.neg_left, Grid.chi_swap, inv_inv]
  simp only [mirror,EC.fourier]


def beam (h : m ∣ J.d) (g : Arch J.K) (f : Grid m → J.K) :
    Matrix (Grid m) (Grid m) ℂ :=
  Matrix.of fun x y => g (kern (subBow h) f (y-x))

lemma beam_lantern [DecidableEq (Grid m)] (h : m ∣ J.d) (g : Arch J.K) (f : Grid m → J.K)
    {N d : ℕ} (np : 100 ≤ N) (gap : 2*(E.Cgeo:ℝ)^3 < N)
    (loc : E.T.Localizes d (fun p => J.incl (f p))) (dlo : d ≤ 4)
    {u : ℝ} (up : 1 ≤ u) (size : (m:ℝ)^2 ≤ exp u) (bd : ∀ p, ‖g (f p)‖ ≤ exp u)
    (k : ℕ) (klo : k ≤ N) (tiny : 4*(k+1)*(u+u) ≤ (N:ℝ)^2) :
    Lantern (20*(k+1)*(u+u)) (1/(N:ℝ)) (-((N:ℝ)^2)/4)
      (fun i j => square N (E.auto (J.arch g)) i = square N (E.auto (J.arch g)) j)
      (beam h g f ^ k) := by
  refine diffraction _ _ np gap loc dlo _ (kernel_axis h g f) (by linarith) ?_
    (size.trans (exp_le_exp.mpr (by linarith))) k klo tiny
  refine Guard.dense (fun i j => ?_) (by linarith) ?_
  swap
  · rw [Nat.card_eq_fintype_card,Grid.card,Nat.cast_pow]; exact size
  exact kern_arch (subBow h) (NumberField.place g) (by intro n; change ‖g n‖ = _; simp) bd _

end OAI.NumberTheory.RankCircuits.Glaze
