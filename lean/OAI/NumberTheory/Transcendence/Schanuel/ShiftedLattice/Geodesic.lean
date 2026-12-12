module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Midpoints

/-!
# ShiftedLattice geometry: geodesics

Every complete priced Book is CAT(0) (`ShiftedLattice.isCAT`).

For the midpoint CN inequality, our argument is to collapse the endpoint
pair while monotonically decreasing the whole RHS (as a function of the test
point). Sorting the pair decreases it; opposite translation keeps it
unchanged. Thus we can squeeze a pair at bounded strip distance by mixing
the two operations. As both are nonexpanding on pairs, the construction
works for finite L² distance.

We also deduce monotonicity of chords, convexity of gaps, call scaling,
and a mesh formula expressing chords as limits of finite lattice and shift
expressions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology

open CAT
open scoped unitInterval

variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
variable {x y z w : X} {r s : ℝ}

section cat

theorem dist_shift_shift_sq (x y : X) (r s : ℝ) :
    dist (shift x r) (shift y s) ^ 2 =
    dist x y ^ 2 + 2 * (r-s) * (vol x - vol y) + (r-s)^2 := by
  rw [← dist_shift _ _ (-s), shift_neg_cancel, shift_shift, dist_shift_sq, sub_eq_add_neg r]

omit [MetricSpace X] [Priced X] in
theorem Strip.sort (h : Strip x y r) : x ⊔ y ≤ shift (x ⊓ y) r := by
  rw [shift_inf]
  exact le_inf (sup_le (le_shift _ h.nonneg) h.2) (sup_le h.1 (le_shift _ h.nonneg))

private def Φ {X : Type*} [MetricSpace X] (x y z : X) :=
  dist x z ^ 2 + dist y z ^ 2 - dist x y ^ 2 / 2

private theorem Φ_sort (x y : X) : Φ (x ⊓ y) (x ⊔ y) ≤ Φ x y := by
  intro z
  unfold Φ
  rw [dist_inf_sup, add_comm]
  exact sub_le_sub_right (by simpa only [sup_idem, inf_idem] using dist_sup_inf_le x y z z) _

private theorem Φ_shift (x y : X) (r : ℝ) : Φ (shift x r) (shift y (-r)) = Φ x y := by
  funext z
  unfold Φ
  rw [dist_shift_shift_sq, dist_shift_sq, dist_shift_sq]
  ring

omit [MetricSpace X] [Priced X] in
private theorem half_strip (h : Strip x y r) :
    Strip (shift (x ⊓ y) (r/4)) (shift (x ⊔ y) (-(r/4))) (r/2) := by
  constructor
  · rw [shift_shift, show -(r/4)+r/2 = r/4 by ring, shift_le_shift_iff]
    exact inf_le_left.trans le_sup_left
  · rw [shift_neg_le_iff, shift_shift, shift_shift, show r/4+(r/2+r/4) = r by ring]
    exact h.sort

private theorem fold_pairs (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : Strip z w r) (he : dist x z ^ 2 + dist y w ^ 2 ≤ δ ^ 2) :
    ∃ a b, Φ a b ≤ Φ x y ∧ dist a b ≤ 2 * δ + (1/2)^n * r := by
  induction n generalizing x y z w r with
  | zero =>
    have hx := le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans he) hδ
    have hy := le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans he) hδ
    refine ⟨x, y, le_rfl, ?_⟩
    linarith only [dist_triangle x z y, dist_triangle_right z y w, h.dist_le, hx, hy]
  | succ n ih =>
    obtain ⟨a, b, hΦ, hab⟩ := ih (x := shift (x ⊓ y) (r/4))
      (y := shift (x ⊔ y) (-(r/4))) (half_strip h) (by
        rw [dist_shift, dist_shift, add_comm]
        exact (dist_sup_inf_le ..).trans he)
    rw [Φ_shift] at hΦ
    refine ⟨a, b, hΦ.trans (Φ_sort x y), ?_⟩
    rw [pow_succ, mul_assoc, one_div_mul_eq_div]
    exact hab

omit [Lattice X] [Book X] [Priced X] in
private theorem fold_diff {a b a' b' : X}
    (h : Φ a b ≤ Φ x y) (h' : Φ a' b' ≤ Φ x y) :
    dist a' a ^ 2 ≤ dist a b ^ 2 + dist a' b' ^ 2 := by
  have h1 : Φ x y a + Φ x y b ≤ dist a b ^ 2 := by
    have hx := h x
    have hy := h y
    unfold Φ at hx hy ⊢
    rw [dist_comm a x, dist_comm b x, dist_self, dist_comm y x] at hx
    rw [dist_comm a y, dist_comm b y, dist_self] at hy
    linear_combination hx + hy
  replace h1 := (add_le_add (h' a) (h' b)).trans h1
  unfold Φ at h1
  linear_combination h1 + sq_nonneg (dist b' a) + sq_nonneg (dist a' b) +
    sq_nonneg (dist b' b)

/-- Every complete priced Book is a CAT(0) metric space. -/
theorem isCAT [CompleteSpace X] : CAT.Space X := by
  apply of_midpoints
  intro x y
  choose a b hΦ he using fun n : ℕ =>
    fold_pairs (x := x) (y := y) (δ := dist x (clip x y n)) n dist_nonneg
      (clip_strip x y (Nat.cast_nonneg n)) (by simp)
  have hab : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) he ?_
    simpa [Function.comp_def, mul_comm] using
      ((tendsto_const_nhds (x := x)).dist ((tendsto_clip x y).comp
        tendsto_natCast_atTop_atTop) |>.const_mul 2).add
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := 1/2) (by norm_num))
  have hc : CauchySeq a := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun p => Real.le_sqrt_of_sq_le (fold_diff (hΦ p.2) (hΦ p.1))) ?_
    simpa [Function.comp_def] using (((hab.pow 2).comp tendsto_snd).add
      ((hab.pow 2).comp tendsto_fst)).sqrt
  obtain ⟨m, ha⟩ := cauchySeq_tendsto_of_complete hc
  have hb := ha.congr_dist hab
  refine ⟨m, fun z => ?_⟩
  have h : Φ m m z ≤ Φ x y z := le_of_tendsto'
    ((((ha.dist tendsto_const_nhds).pow 2).add ((hb.dist tendsto_const_nhds).pow 2)).sub
      (((ha.dist hb).pow 2).div_const 2)) (fun n => hΦ n z)
  unfold Φ at h
  rw [dist_self, dist_comm m z, dist_comm x z, dist_comm y z] at h
  linear_combination h / 2

end cat

variable [CAT.Space X]

theorem vol_chord (x y : X) (t : I) :
    vol (chord x y t) = (1 - (t : ℝ)) * vol x + t * vol y := by
  have h (r : ℝ) := cn x y t (shift (chord x y t) r)
  simp only [dist_shift_sq, dist_self, dist_chord_left, dist_chord_right] at h
  linarith only [h 1, h (-1)]

theorem chord_shift (x y : X) (r s : ℝ) (t : I) :
    chord (shift x r) (shift y s) t = shift (chord x y t) ((1 - (t : ℝ)) * r + t * s) := by
  symm
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn ..).trans ?_) le_rfl
  rw [dist_shift_shift_sq, dist_shift_shift_sq, dist_shift_shift_sq,
      dist_chord_left, dist_chord_right, vol_chord]
  exact le_of_eq (by ring)

theorem chord_mono (h : x ≤ z) (h' : y ≤ w) (t : I) :
    chord x y t ≤ chord z w t := by
  apply inf_eq_left.mp
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn ..).trans ?_) le_rfl
  let u := chord x y t
  let v := chord z w t
  have hc := (sq_nonneg _).trans (cn z w t (u ⊔ v))
  have h1 := dist_sup_inf_le u v x z
  have h2 := dist_sup_inf_le u v y w
  unfold u v at h1 h2 hc
  rw [sup_eq_right.mpr h, inf_eq_left.mpr h, dist_chord_left, dist_chord_left] at h1
  rw [sup_eq_right.mpr h', inf_eq_left.mpr h', dist_chord_right, dist_chord_right] at h2
  have h0 := unitInterval.nonneg t
  have h3 := unitInterval.one_minus_nonneg t
  linear_combination hc + (1 - (t : ℝ)) * h1 + (t : ℝ) * h2

theorem Strip.chord (h : Strip x z r) (h' : Strip y w s) (t : I) :
    Strip (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) := by
  constructor
  · rw [← chord_shift]
    exact chord_mono h.1 h'.1 t
  · rw [← chord_shift]
    exact chord_mono h.2 h'.2 t

theorem chord_sup_le (x y z w : X) (t : I) :
    chord x y t ⊔ chord z w t ≤ chord (x ⊔ z) (y ⊔ w) t :=
  sup_le (chord_mono le_sup_left le_sup_left _) (chord_mono le_sup_right le_sup_right _)

theorem gap_chord_le (x y z w : X) (t : I) :
    gap (chord x y t) (chord z w t) ≤ (1 - (t : ℝ)) * gap x z + t * gap y w := by
  have h := vol_mono (chord_sup_le x y z w t)
  rw [vol_chord] at h
  rw [gap, gap, gap, vol_chord]
  linear_combination h

theorem call_chord_le (x y z w : X) (r s : ℝ) (t : I) :
    call (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) ≤
    (1 - (t : ℝ)) * call x z r + t * call y w s := by
  rw [call, ← chord_shift]
  exact gap_chord_le ..

section
omit [CAT.Space X] [MetricSpace X] [Priced X]
variable [Light X]

theorem tail_anti_left (h : x ≤ y) (z : X) (s : ℝ) :
    tail y z s ≤ tail x z s := by
  simpa only [zero_add, tail_zero_of_le h] using tail_triangle y x z 0 s

theorem tail_mono_right (x : X) (h : y ≤ z) (s : ℝ) :
    tail x y s ≤ tail x z s := by
  simpa only [add_zero, tail_zero_of_le h] using tail_triangle x z y s 0

theorem tail_anti (x y : X) : Antitone (tail x y) := by
  intro r s hrs
  simpa only [tail_shift_left, zero_add] using tail_anti_left (shift_mono_right x hrs) y 0

end

theorem tail_zero_chord_le (x y z w : X) (t : I) :
    tail (chord x y t) (chord z w t) 0 ≤
    (1 - (t : ℝ)) * tail x z 0 + t * tail y w 0 := by
  rw [tail_zero_eq_dist_sup x, tail_zero_eq_dist_sup y]
  exact (tail_mono_right _ (chord_mono le_sup_right le_sup_right t) _).trans
    ((tail_le_dist ..).trans (dist_chord_le ..))

theorem tail_chord_le (x y z w : X) (r s : ℝ) (t : I) :
    tail (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) ≤
    (1 - (t : ℝ)) * tail x z r + t * tail y w s := by
  simpa only [chord_shift, tail_shift_left, zero_add] using
    tail_zero_chord_le (shift x r) (shift y s) z w t

omit [Lattice X] [Book X] [Priced X] in
private theorem scale (F : X → X → ℝ → ℝ) (hz : ∀ x, F x x 0 = 0)
    (htri : ∀ x y z r s, F x z (r+s) ≤ F x y r + F y z s)
    (hc : ∀ x y z w r s (t : I),
      F (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) ≤
      (1 - (t : ℝ)) * F x z r + t * F y w s)
    (x y : X) (r : ℝ) (t : I) :
    F x (chord x y t) (t * r) = t * F x y r ∧
    F (chord x y t) x (t * r) = t * F y x r := by
  constructor
  · have h := hc x x x y 0 r t
    have h' := hc x y y y r 0 t
    simp only [chord_same, hz, mul_zero, zero_add, add_zero] at h h'
    have ht := htri x (chord x y t) y (t * r) ((1 - (t:ℝ)) * r)
    rw [← add_mul, add_sub_cancel, one_mul] at ht
    linarith only [h, h', ht]
  · have h := hc x y x x 0 r t
    have h' := hc y y x y r 0 t
    simp only [chord_same, hz, mul_zero, zero_add, add_zero] at h h'
    have ht := htri y (chord x y t) x ((1 - (t:ℝ)) * r) (t * r)
    rw [← add_mul, sub_add_cancel, one_mul] at ht
    linarith only [h, h', ht]

theorem call_to_chord (x y : X) (r : ℝ) (t : I) :
    call x (chord x y t) (t * r) = t * call x y r :=
  (scale call (by simp) call_triangle call_chord_le x y r t).1

theorem call_from_chord (x y : X) (r : ℝ) (t : I) :
    call (chord x y t) x (t * r) = t * call y x r :=
  (scale call (by simp) call_triangle call_chord_le x y r t).2

theorem tail_to_chord (x y : X) (r : ℝ) (t : I) :
    tail x (chord x y t) (t * r) = t * tail x y r :=
  (scale tail (fun _ => tail_zero_of_le le_rfl) tail_triangle tail_chord_le x y r t).1

theorem tail_from_chord (x y : X) (r : ℝ) (t : I) :
    tail (chord x y t) x (t * r) = t * tail y x r :=
  (scale tail (fun _ => tail_zero_of_le le_rfl) tail_triangle tail_chord_le x y r t).2

theorem gap_to_chord (x y : X) (t : I) :
    gap x (chord x y t) = t * gap x y := by
  simpa only [mul_zero, call_zero] using call_from_chord x y 0 t

theorem gap_from_chord (x y : X) (t : I) :
    gap (chord x y t) x = t * gap y x := by
  simpa only [mul_zero, call_zero] using call_to_chord x y 0 t

section mesh

theorem isModularLattice {Y H : Type*} [Lattice Y] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Ledger Y H] : IsModularLattice Y := by
  constructor
  intro x y z h
  set u := (x ⊔ y) ⊓ z
  set v := x ⊔ (y ⊓ z)
  have hvu : v ≤ u := le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right))
    (sup_le h inf_le_right)
  have hg : gap y v ≤ gap y u :=
    (gap_anti_right y le_sup_right).trans (by rw [gap_inf]; exact gap_anti_right y inf_le_right)
  have he : y ⊔ v = y ⊔ u := le_antisymm (sup_le_sup_left hvu _)
    (sup_le le_sup_left (inf_le_left.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left)))
  rw [gap, gap, he, sub_le_sub_iff_left] at hg
  exact (eq_of_le_of_vol hvu hg).ge

private theorem staircase {Y : Type*} [Lattice Y] [IsModularLattice Y] (n : ℕ)
    (a b : ℕ → Y) {L U : Y} (ha : Monotone a) (hb : Antitone b)
    (hU : ∀ i ≤ n, a i ⊓ b i ≤ U)
    (hL : ∀ i < n, L ≤ a i ⊔ b (i+1)) (hL0 : L ≤ b 0) (hn : b n ≤ a n) :
    L ≤ U := by
  have h (i : ℕ) (hi : i ≤ n) : L ≤ (U ⊓ a i) ⊔ b i := by
    induction i with
    | zero => exact hL0.trans le_sup_right
    | succ i ih =>
      refine (le_inf (ih (by omega)) (hL i hi)).trans ?_
      rw [sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_left),
          ← inf_sup_assoc_of_le _ (hb (Nat.le_succ i)), inf_comm (b i) (a i), ← sup_assoc]
      have h := ha (Nat.le_succ i)
      exact sup_le_sup (sup_le (inf_le_inf le_rfl h)
        (le_inf (hU _ (by omega)) (inf_le_left.trans h))) le_rfl
  exact (h n le_rfl).trans (sup_le inf_le_left ((le_inf hn le_rfl).trans (hU n le_rfl)))

/-- Lattice approximation to geodesic, `2p+1` points. Also defined on Ledgers. -/
def mesh {Y H : Type*} [Lattice Y] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Ledger Y H] (p : ℕ) (δ : ℝ) (x y : Y) (t : I) : Y :=
  (Finset.range (2*p+1)).sup' (by simp) fun i =>
    shift x (t * (((i:ℝ) - p) * δ)) ⊓ shift y (((t:ℝ)-1) * (((i:ℝ) - p) * δ))

theorem chord_opposite_shift (x y : X) (r : ℝ) (t : I) :
    chord (shift x (t * r)) (shift y (((t : ℝ)-1) * r)) t = chord x y t := by
  rw [chord_shift, show (1-(t:ℝ))*(t*r) + t*(((t:ℝ)-1)*r) = 0 by ring, shift_zero]

theorem inf_le_chord (x y : X) (t : I) : x ⊓ y ≤ chord x y t :=
  (chord_same _ t).ge.trans (chord_mono inf_le_left inf_le_right _)

theorem chord_le_sup (x y : X) (t : I) : chord x y t ≤ x ⊔ y :=
  (chord_mono le_sup_left le_sup_right _).trans (chord_same _ t).le

theorem mesh_le_chord (p : ℕ) (δ : ℝ) (x y : X) (t : I) :
    mesh p δ x y t ≤ chord x y t :=
  Finset.sup'_le _ _ fun _ _ =>
    (inf_le_chord _ _ t).trans (chord_opposite_shift ..).le

theorem strip_mesh {p : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (h : Strip x y (p * δ)) (t : I) :
    Strip (mesh p δ x y t) (chord x y t) δ := by
  refine ⟨(mesh_le_chord ..).trans (le_shift _ hδ), shift_neg_le_iff.mp ?_⟩
  let : IsModularLattice X := isModularLattice
  have ht := unitInterval.nonneg t
  have ht' : (t : ℝ) - 1 ≤ 0 := sub_nonpos.mpr t.2.2
  let f (i : ℕ) := ((i:ℝ) - p) * δ
  let a (i : ℕ) := shift x (t * f i)
  let b (i : ℕ) := shift y (((t:ℝ)-1) * f i)
  have hf : Monotone f := by intro i j hij; unfold f; gcongr
  have ha : Monotone a := fun _ _ hij =>
    shift_mono_right _ (mul_le_mul_of_nonneg_left (hf hij) ht)
  have hb : Antitone b := fun _ _ hij =>
    shift_mono_right _ (mul_le_mul_of_nonpos_left (hf hij) ht')
  have hj (i : ℕ) : chord x y t ≤ a i ⊔ b i := by
    rw [← chord_opposite_shift x y (f i) t]
    exact chord_le_sup ..
  apply staircase (2*p) a b ha hb
  · intro i hi
    exact Finset.le_sup' (fun i => a i ⊓ b i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · intro i _
    rw [shift_neg_le_iff, shift_sup]
    refine (hj i).trans (sup_le_sup (le_shift _ hδ) ?_)
    unfold b f
    rw [shift_shift]
    apply shift_mono_right
    push_cast
    linear_combination mul_nonneg ht hδ
  · refine (shift_le _ (neg_nonpos.mpr hδ)).trans ((hj 0).trans (sup_le ?_ le_rfl))
    refine (shift_mono_left (t * f 0) h.1).trans ?_
    unfold b f
    dsimp only
    rw [shift_shift, Nat.cast_zero]
    exact shift_mono_right _ (by linear_combination)
  · refine (shift_mono_left _ h.2).trans ?_
    unfold a f
    dsimp only
    rw [shift_shift, Nat.cast_mul, Nat.cast_ofNat]
    exact shift_mono_right _ (by linear_combination)

end mesh

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
