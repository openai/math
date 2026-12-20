module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Knife

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Knife

open Stage Filter
variable {K : Type} [Field K] {R : Stage K}

/-- Binning one slot already scattered to a sign choice.
The bins are specified for every integer (use zero out of range). -/
structure Range (d : Knife) (n : ℕ) (l : Line) (x : R.A) (f : ℤ → R.A) : Prop where
  pos k : R.Pos (f k)
  root k : R.Rooted (f k)
  cut k : R.Matches (R.box l (d.g k) (d.g (k+1))) x (f k)
  off k : k ∉ board n → f k = 0
  sum : ∑ k ∈ board n, f k = x

structure Scatter (l : Line) (x : R.A) (f : Bool → R.A) : Prop where
  cut u : R.Matches (R.high (l.turn u) 0) x (f u)
  sum : ∑ u, f u = x

variable {n : ℕ} {d : Knife}

namespace Range

variable {l : Line} {x : R.A} {f : ℤ → R.A} {a : ℝ} {i : R.I}

lemma low (h : d.Range n l x f) (hi : R.At i a) (ha : 0 ≤ a) (k) :
    R.Mark l (d.g k*a) (R.slice i (f k)) :=
  ((h.cut k).low (d.g_step k)).slice (h.root k) hi ha

lemma upper (h : d.Range n l x f) (hi : R.At i a) (ha : 0 ≤ a) (k) :
    R.Mark (-l) (-d.g (k+1)*a) (R.slice i (f k)) :=
  ((h.cut k).upper (d.g_step k)).slice (h.root k) hi ha

end Range

/-- A scatter and range recipe for selector. -/
structure Prep (d : Knife) (n : ℕ) (x y : R.A) where
  X : Bool → R.A
  Y : Bool → Bool → R.A
  F : Bool → Bool → ℤ → R.A
  G : Bool → Bool → ℤ → R.A
  xs : Scatter (Line.base spindle) x X
  ys u : Scatter (north u).other y (Y u)
  xb u v : d.Range n (line u v) (X u) (F u v)
  yb u v : d.Range n (-line u v) (Y u v) (G u v)

variable {x y : R.A}

namespace Prep

variable (w : d.Prep n x y)

lemma xcut (p : R.Point) (u v k) :
    p.e (w.F u v k) = d.partX R u v k (p.e x) :=
  (w.xs.cut u).trans ((w.xb u v).cut k) p

lemma ycut (p : R.Point) (u v k) :
    p.e (w.G u v k) = d.partY R u v k (p.e y) :=
  ((w.ys u).cut v).trans ((w.yb u v).cut k) p

lemma raw_sum (i j : R.I) :
    (∑ u, ∑ v, ∑ k ∈ board n, ∑ m ∈ board n,
      R.slice i (w.F u v k) * R.slice j (w.G u v m)) =
    R.slice i x * R.slice j y := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, (w.xb _ _).sum, (w.yb _ _).sum,
    w.xs.sum,(w.ys _).sum]

def ideal :=
  ∑ u, ∑ v, ∑ k ∈ board n, ∑ m ∈ board n,
    d.gate R u v k m (w.F u v k) (w.G u v m)

def pairTerm (i j : R.I) :=
  ∑ u, ∑ v, ∑ k ∈ board n, ∑ m ∈ board n,
    d.gate R u v k m (R.slice i (w.F u v k)) (R.slice j (w.G u v m))

lemma double (p : R.Point) :
    R.Double p.r (fun i j => p.e (w.pairTerm i j)) (p.e w.ideal) := by
  simp only [pairTerm,ideal,map_sum]
  apply Double.sum; intro u
  apply Double.sum; intro v
  apply Double.sum; intro k
  apply Double.sum; intro m
  exact ((d.gate_form ..).post (.slice p.i)).double (fun _ _ => p.loc _)
    ((w.xb u v).pos k) ((w.yb u v).pos m)

variable {i j : R.I} {a b r : ℝ}

lemma top (h : R.Join i j a b r) (hr : 0 < r) (ha : d.hi r ≤ a) :
    w.pairTerm i j = R.slice i x * R.slice j y := by
  unfold pairTerm
  rw [← w.raw_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  have yhi := (w.yb u v).upper h.right h.nn2 m
  rw [neg_neg] at yhi
  exact ((h.left _).mul (h.right _)).high_eq
    (mark_prod ((w.xb u v).low h.left h.nn1 k) yhi)
    (by rw [h.eq]; exact d.threshold_lt hr h.nn1 h.nn2 h.eq ha k m)

lemma bottom (h : R.Join i j a b r) (hr : 0 < r) (ha : a ≤ d.lo r) :
    w.pairTerm i j = 0 := by
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => ?_
  exact ((h.left _).mul (h.right _)).high_zero
    (mark_prod ((w.xb u v).upper h.left h.nn1 k) ((w.yb u v).low h.right h.nn2 m))
    (by rw [h.eq]; exact d.threshold_gt hr h.nn1 h.nn2 h.eq ha k m)

lemma middle (i j : R.Point) (N : ℕ) (hn : n ≤ N) :
    w.pairTerm i.i j.i = d.geo R N (i.e x) (j.e y) := by
  unfold geo pairTerm
  simp only [← w.xcut i, ← w.ycut j]
  change (∑ u, ∑ v, ∑ k ∈ board n, ∑ m ∈ board n,
    d.gate R u v k m (i.e (w.F u v k)) (j.e (w.G u v m))) = _
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_subset_zero_on_sdiff (board_mono hn) ?_ ?_
  · intro k hk
    exact Finset.sum_eq_zero fun m _ => by
      rw [(w.xb u v).off k (Finset.mem_sdiff.mp hk).2, map_zero,(d.gate_form ..).zero1]
  · intro k _
    exact Finset.sum_subset (board_mono hn) fun m _ hm => by
      rw [(w.yb u v).off m hm, map_zero,(d.gate_form ..).zero2]

/-- The recipe expression realizes the selector. -/
theorem cuts_ideal (hx : R.Pos x) (hy : R.Pos y) : d.Cuts x y w.ideal := by
  filter_upwards [eventually_ge_atTop n] with N hn
  intro p
  refine (w.double p).eq_of (d.double N p hx hy) ?_
  intro i j a b h
  rcases d.cases_slice N p h.left x (R.slice j y) with
    ⟨ha,e⟩ | ⟨ha,e⟩ | ⟨alo,ahi,e⟩
  · rw [e,w.top h p.pos ha]
  · rw [e,w.bottom h p.pos ha,map_zero]
  · rw [e]
    exact congrArg p.e (w.middle
      ⟨i,a,(d.lo_pos p.pos).trans_le alo,h.left⟩
      ⟨j,b,by cash [h.eq,d.room p.pos],h.right⟩ N hn)

/-- Realization from output slope cuts. -/
theorem cuts (hx : R.Pos x) (hy : R.Pos y) (z : Bool → Bool → ℤ → ℤ → R.A)
    (hz : ∀ u v, ∀ k ∈ board n, ∀ m ∈ board n,
      R.Matches (R.high (line u v) (d.threshold k m)) (w.F u v k * w.G u v m) (z u v k m)) :
    d.Cuts x y (∑ u, ∑ v, ∑ k ∈ board n, ∑ m ∈ board n, z u v k m) := by
  filter_upwards [w.cuts_ideal hx hy] with N h
  intro p
  rw [← h p]
  simp only [ideal,map_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm =>
      (hz u v k hk m hm p).trans (R.high_slice ..)

end Prep

/-- Bilinear digit combination. -/
theorem Cuts.sum {I J : Type} [Fintype I] [Fintype J] {x : I → R.A} {y : J → R.A}
    {z : I → J → R.A} (h : ∀ i j, d.Cuts (x i) (y j) (z i j)) (a : I → K) (b : J → K) :
    d.Cuts (∑ i, a i • x i) (∑ j, b j • y j) (∑ i, ∑ j, (a i * b j) • z i j) := by
  unfold Cuts at *
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with n hn
  intro p
  simp only [map_sum,map_smul,(d.form n p).sum1,(d.form n p).sum2,
    (d.form n p).smul1,(d.form n p).smul2,hn,smul_smul]

end Knife

end OAI.NumberTheory.RankCircuits.Sharp
