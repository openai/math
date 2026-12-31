module

public import OAI.Optimization.Langlands.Thermal.Budget

/-!
# Posterior pricing of a cell
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

namespace Votes

variable {ι : Type*} [Fintype ι]

theorem one (v : Votes ι) (i) : v.w i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => v.nn j) (Finset.mem_univ i)).trans_eq v.sum

theorem normalize [Nonempty ι] (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    ∃ v : Votes ι, ∀ i, (∑ j, f j) * v.w i = f i := by
  classical
  rcases (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => h i)).eq_or_lt with e|e
  · let k : ι := Classical.ofNonempty
    refine ⟨⟨(fun i => if i=k then 1 else 0), fun i => by split <;> norm_num,
      by simp⟩, fun i => ?_⟩
    rw [← e, zero_mul]
    exact (h i).antisymm ((Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)).trans_eq
      e.symm)
  · refine ⟨⟨_, fun i => div_nonneg (h i) e.le, ?_⟩, fun i => mul_div_cancel₀ _ e.ne'⟩
    rw [← Finset.sum_div, div_self e.ne']

end Votes

/-- One cell of a chain, with its posterior on indices. -/
@[ext] structure Cell (W : Lens C) where
  a : W.K
  b : W.K
  ok : a ≤ b

namespace Cell

variable (I : Cell W)

def sub := {x : W.K // I.a ≤ x ∧ x ≤ I.b}

def lo (x : I.sub) : Cell W := ⟨I.a, x.1, x.2.1⟩
def hi (x : I.sub) : Cell W := ⟨x.1, I.b, x.2.2⟩

def mass := rk I.b - rk I.a

theorem nn : 0 ≤ I.mass := sub_nonneg.mpr (rk_mono I.ok)

def w (i : C.Index) := (W.ν (some i) I.b - W.ν (some i) I.a) / C.N

theorem w_nn (i) : 0 ≤ I.w i :=
  div_nonneg (sub_nonneg.mpr (W.mono _ I.ok)) C.Npos.le

theorem sum_w : ∑ i, I.w i = I.mass := by
  simp [w, ← av_eq, Finset.expect_sub_distrib, W.balance, mass]

def post : Votes C.Index := (Votes.normalize I.w I.w_nn).choose

theorem law (i) : I.mass * I.post.w i = I.w i :=
  (congrArg (· * I.post.w i) I.sum_w.symm).trans ((Votes.normalize I.w I.w_nn).choose_spec i)

def score := I.mass * I.post.av I.post.w

def gain (x : I.sub) := (I.lo x).score + (I.hi x).score - I.score

/-- Signed deviation of index-`i` mass on a subcell from
the posterior-times-rank approximation. -/
def error (x : I.sub) (i) := (I.lo x).w i - (I.lo x).mass * I.post.w i

theorem post_eq {W' : Lens C} {I' : Cell W'} (e : I.w = I'.w) :
    I.post = I'.post := by
  have aux (f g : C.Index → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (eq : f = g) :
      (Votes.normalize f hf).choose = (Votes.normalize g hg).choose := by subst g; rfl
  exact aux _ _ I.w_nn I'.w_nn e

theorem score_eq {W' : Lens C} {I' : Cell W'} (e : I.w = I'.w) :
    I.score = I'.score := by
  unfold score
  rw [← I.sum_w, ← I'.sum_w, e, I.post_eq e]

theorem mass_add (x : I.sub) : (I.lo x).mass + (I.hi x).mass = I.mass := by
  simp only [mass, lo, hi]
  ring

theorem w_add (x : I.sub) (i) : (I.lo x).w i + (I.hi x).w i = I.w i := by
  simp only [w, lo, hi]
  ring

theorem parts (x : I.sub) :
    I.gain x = ∑ i, ((I.lo x).mass * ((I.lo x).post.w i - I.post.w i)^2 +
      (I.hi x).mass * ((I.hi x).post.w i - I.post.w i)^2) := by
  simp only [gain, score, Votes.av, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e := I.w_add x i
  rw [← I.law, ← (I.lo x).law, ← (I.hi x).law] at e
  linarith [congrArg (· * I.post.w i) e,
    congrArg (· * (I.post.w i)^2) (I.mass_add x)]

theorem score_le : I.score ≤ I.mass :=
  mul_le_of_le_one_right I.nn (I.post.le I.post.one)

theorem error_bound (x : I.sub) (i) {t : ℝ} (ht : 0 < t) :
    |I.error x i| ≤ t*I.mass + I.gain x / t := by
  let d := (I.lo x).post.w i - I.post.w i
  have k : (I.lo x).mass * d^2 ≤ I.gain x := by
    rw [I.parts]
    refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ i))
    · exact le_add_of_nonneg_right (mul_nonneg (I.hi x).nn (sq_nonneg _))
    · exact fun j _ => add_nonneg (mul_nonneg (I.lo x).nn (sq_nonneg _))
        (mul_nonneg (I.hi x).nn (sq_nonneg _))
  have b : |d| * t ≤ t^2 + d^2 := by nlinarith [sq_abs d, sq_nonneg (|d|-t)]
  rw [error, ← (I.lo x).law, ← mul_sub, abs_mul, abs_of_nonneg (I.lo x).nn,
    ← sub_le_iff_le_add', le_div_iff₀ ht]
  have l := mul_le_mul_of_nonneg_left b (I.lo x).nn
  rw [← I.mass_add x]
  linarith [mul_nonneg (sq_nonneg t) (I.hi x).nn]

def Stable (δ : ℝ) : Prop := ∀ (x : I.sub) (i), |I.error x i| ≤ δ

instance : Nonempty I.sub := ⟨⟨I.a, le_rfl, I.ok⟩⟩

/-- Choose a split whose gain prices all deviations (`u` slack). -/
theorem price {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ∃ x : I.sub, I.Stable (t*I.mass + (I.gain x + u)/t) := by
  have b : BddAbove (Set.range I.gain) := by
    refine ⟨I.mass-I.score, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact sub_le_sub ((add_le_add (I.lo x).score_le (I.hi x).score_le).trans_eq
      (I.mass_add x)) le_rfl
  obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ x, I.gain x) hu)
  refine ⟨x, fun y i => (I.error_bound y i ht).trans ?_⟩
  gcongr
  linarith [le_ciSup b y]

end Cell

/-- Observation chain. -/
structure Band (W : Lens C) where
  n : ℕ
  u : Fin (n+1) → W.K
  mono : Monotone u
  bot : u 0 = ⊥
  top : u (Fin.last n) = ⊤

namespace Band

variable (B : Band W)

instance : Nonempty (Band W) :=
  ⟨⟨1, fun i => if i=0 then ⊥ else ⊤, by
    rw [Fin.monotone_iff_le_succ]
    intro i
    simp, by simp, by simp⟩⟩

def cell (j : Fin B.n) : Cell W :=
  ⟨B.u j.castSucc, B.u j.succ, Fin.monotone_iff_le_succ.mp B.mono j⟩

theorem telescope (f : W.K → ℝ) :
    ∑ j, (f (B.cell j).b - f (B.cell j).a) = f ⊤ - f ⊥ := by
  have e := (Fin.sum_univ_castSucc (f ∘ B.u)).symm.trans (Fin.sum_univ_succ _)
  simp only [Function.comp_apply, B.bot, B.top] at e
  simp only [cell, Finset.sum_sub_distrib]
  linarith

theorem normalized : ∑ j, (B.cell j).mass = 1 :=
  (B.telescope rk).trans (by simp [W.norm])

def m : Votes (Fin B.n) := ⟨_, fun j => (B.cell j).nn, B.normalized⟩

def v (j : Fin B.n) := (B.cell j).post

def score := ∑ j, (B.cell j).score

theorem score_le : B.score ≤ 1 :=
  (Finset.sum_le_sum (fun j _ => (B.cell j).score_le)).trans_eq B.normalized

theorem total (f) : B.m.av (fun j => (B.v j).av f) = W.v.av f := by
  simp only [m, v, Votes.av, Finset.mul_sum, ← mul_assoc, Cell.law]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  congr 1
  unfold Cell.w
  rw [← Finset.sum_div, B.telescope, W.bot, sub_zero]
  rfl

theorem mixed (h : W.Mixed) :
    B.m.av (fun j => (B.v j).av (B.v j).w) ≤ 1/2 := by
  choose i _ hi using fun j => Finset.exists_max_image Finset.univ (B.v j).w
    Finset.univ_nonempty
  apply (B.m.mono fun j => (B.v j).le (fun k => hi j k (Finset.mem_univ _))).trans
  simp only [Votes.av, m, v, Cell.law, Cell.w, ← Finset.sum_div]
  rw [div_le_iff₀ C.Npos, one_div_mul_eq_div]
  exact h _ _ i B.mono B.bot B.top

private theorem double (x : (j : Fin B.n) → (B.cell j).sub) :
    ∃ B' : Band W, B'.score = B.score + ∑ j, (B.cell j).gain (x j) := by
  let v (j : Fin (B.n*2+1)) : W.K :=
    if h : j.val%2 = 0 then B.u ⟨j.val/2, by omega⟩
    else (x ⟨j.val/2, by omega⟩).1
  let p : Fin B.n × Fin 2 ≃ Fin (B.n*2) := finProdFinEquiv
  -- Values at even and odd points
  have cast0 (j) : v (p (j, 0)).castSucc = (B.cell j).a := by
    simp [v, p, finProdFinEquiv, cell]
    rfl
  have cast1 (j) : v (p (j, 1)).castSucc = (x j).1 := by
    simp [v, p, finProdFinEquiv]
    exact congrArg (fun k => (x k).1) (Fin.ext (by simp; omega))
  have succ0 (j) : v (p (j, 0)).succ = (x j).1 := by
    rw [← cast1]
    congr 1
    ext
    simp [p, finProdFinEquiv]
    omega
  have succ1 (j) : v (p (j, 1)).succ = (B.cell j).b := by
    simp [v, p, finProdFinEquiv, cell]
    rw [dite_eq_left (by omega)]
    congr 1
    ext
    simp; omega
  have mv : Monotone v := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    obtain ⟨⟨j, k⟩, rfl⟩ := p.surjective i
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · rw [cast0, succ0]; exact (x j).2.1
    · rw [cast1, succ1]; exact (x j).2.2
  let D : Band W := ⟨_, v, mv, by simpa [v] using B.bot, by simp [v]; exact B.top⟩
  refine ⟨D, ?_⟩
  unfold score
  rw [← p.sum_comp, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two, Cell.gain, add_sub_cancel]
  exact congrArg₂ (fun i k : Cell W => i.score + k.score)
    (Cell.ext (cast0 j) (succ0 j)) (Cell.ext (cast1 j) (succ1 j))

def Stable (δ : ℝ) :=
  ∃ f : Fin B.n → ℝ, (∑ j, f j) ≤ δ ∧ ∀ j, (B.cell j).Stable (f j)

theorem stable {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ D : Band W, D.score ≤ B.score + (δ/3)^2) :
    B.Stable δ := by
  let t := δ/3
  have ht : 0 < t := by unfold t; positivity
  let u := t^2/(B.n + 1 : ℝ)
  have hu : 0 < u := by unfold u; positivity
  choose x hx using fun j => (B.cell j).price ht hu
  refine ⟨_, ?_, hx⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, B.normalized,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← le_sub_iff_add_le', div_le_iff₀ ht]
  obtain ⟨D, e⟩ := B.double x
  have k : ((B.n:ℝ)+1)*u = t^2 := mul_div_cancel₀ _ (by positivity)
  dsimp [t] at k ⊢
  linarith [h D]

end Band

/-- Independence of chain cut and probe (for rank). -/
def Pulse.Rect (s : Pulse P W) (x : W.K) : Prop :=
  ∀ y, rk (x ⊓ s.e y) = rk x * rk y

namespace Advance

variable {V : Lens C} (A : Advance P V W)

def map (B : Band V) : Band W where
  n := B.n
  u := A.left ∘ B.u
  mono := A.left.monotone.comp B.mono
  bot := (congrArg (fun x => A.left x) B.bot).trans (by simp)
  top := (congrArg (fun x => A.left x) B.top).trans (by simp)

theorem ν (l x) : W.ν l (A.left x) = V.ν l x := by
  simpa [P.norm] using A.rect l x ⊤

theorem score (B : Band V) : (A.map B).score = B.score := by
  apply Finset.sum_congr rfl
  intro j _
  apply Cell.score_eq
  ext i
  simp only [Cell.w, map, Band.cell, Function.comp_apply, A.ν]

theorem border (x) : A.s.Rect (A.left x) := by
  intro y
  simpa [← A.ν, W.root] using A.rect none x y

end Advance

/-- Maximize score before taking the fresh probe. The mapped observation
is still near-maximal, hence posterior-stable even for the enlarged lattice. -/
theorem Probe.stableBand {P : Probe.{u} C} (g : P.Dynamics) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (W : Lens.{u} C) (s : Pulse P W) (B : Band W),
      W.Mixed ∧ s.Good ∧ B.Stable δ ∧ ∀ j, s.Rect (B.u j) := by
  obtain ⟨S, n, m, h⟩ := g
  obtain ⟨U, p⟩ := n
  have : Nonempty ((V : S) × Band V.val) := ⟨⟨⟨U, p⟩, Classical.ofNonempty⟩⟩
  let f (j : (V : S) × Band V.val) := j.2.score
  have b : BddAbove (Set.range f) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact j.2.score_le
  have k : (0:ℝ) < (δ/3)^2 := by positivity
  obtain ⟨⟨V, D⟩, e⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ j, f j) k)
  obtain ⟨W, w, ⟨A⟩⟩ := h V.val V.property
  refine ⟨W, A.s, A.map D, m W w, A.good, (A.map D).stable hδ (fun B => ?_),
    fun j => A.border (D.u j)⟩
  rw [A.score]
  exact (le_ciSup b ⟨⟨W, w⟩, B⟩).trans (sub_le_iff_le_add.mp e.le)

end OAI.Optimization.Langlands.Thermal

