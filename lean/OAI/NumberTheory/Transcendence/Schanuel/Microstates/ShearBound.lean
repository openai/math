module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Tightness
public import OAI.NumberTheory.Transcendence.Schanuel.Register.CarryEntropy
public import OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Tangent

/-!
# Upper bound on shear displacement by peeling the high block

Given a target spliced from low and high digit bands, one may implement
controlled subtraction into the target by subtracting into each band and
then adjusting for the borrow/carry. Under caps hypotheses, the correction
costs $O(T\sqrt{m})$ in m wires. This bound iterates over several spliced
bands; note the one-sided temperature assumptions, so we don't need upper
caps on spliced states.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped Topology unitInterval

namespace Microstates
open StateSpace

section Gate

variable {A : StateSpace} {X Y L H : Type}
  [AddCommGroup Y] [AddCommGroup L] [AddCommGroup H]
  (x : A X) (y : A L) (z : A H)

private lemma peel_aux (f : X → Y) (g : X → L × H)
    (e : L × H ≃ Y) (c : X × L → H)
    (hf : ∀ i j k, e (j, k - c (i,j)) + f i = e ((j,k) + g i)) :
    displacement f x (run e (y ⊠ z)) ≤
      displacement g x (y ⊠ z) + displacement c (x ⊠ y) z := by
  let corr : X ◇ L ◇ H ⇝ X ◇ L ◇ H := invG assocG ⨟ shear c ⨟ assocG
  have hg : (idG ⨷ e ⨟ shear f : X ◇ L ◇ H ⇝ X ◇ Y) =
      shear g ⨟ corr ⨟ idG ⨷ e := by
    apply Equiv.ext
    rintro ⟨i,p⟩
    obtain ⟨j,k⟩ := p
    apply Prod.ext
    · rfl
    · let q := (j,k) - g i
      change e (j,k) - f i = e (q.1, q.2 - c (i,q.1))
      rw [sub_eq_iff_eq_add, hf, Prod.mk.eta, sub_add_cancel]
  have hc : dist (run corr (x ⊠ y ⊠ z)) (x ⊠ y ⊠ z) = displacement c (x ⊠ y) z := by
    unfold corr
    rw [← run_assoc, run_seq, run_seq, run_inv, dist_run]
    rfl
  unfold displacement
  rw [show x ⊠ run e (y ⊠ z) =
      run (idG ⨷ e) (x ⊠ y ⊠ z) by rw [run_par, run_id],
    ← run_seq, hg, run_seq, run_seq, dist_run]
  exact (dist_triangle _ (run corr (x ⊠ y ⊠ z)) _).trans_eq (by rw [dist_run, hc]; rfl)

private lemma peel_pair (g : X → L × H) :
    displacement g x (y ⊠ z) ≤
      displacement (fun i => (g i).1) x y + displacement (fun i => (g i).2) x z := by
  rw [show g = (fun i => ((g i).1, 0) + (0, (g i).2)) by ext <;> simp]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  refine (displacement_add (fun i => ((g i).1, 0)) (fun i => (0, (g i).2)) x (y ⊠ z)).trans ?_
  rw [displacement_weaken_target₁, displacement_weaken_target₂]
end Gate

variable (d : Microstates) [StateSpace.Facts] {X Y : Type}

lemma disp_bound [Alphabet X] [AddCommGroup Y] {x : d.A X} {y : d.A Y}
    (hx : Lower d.lo x) (hy : Upper d.hi y)
    (f : X → Y) (N : ℝ) (hN : shannon f ≤ 2 * N) :
    displacement f x y ≤ 6 * (d.hi - d.lo) * √N := by
  have hT := sub_nonneg.mpr d.ok
  have hn : 0 ≤ N := by linarith only [hN, shannon_nonneg f]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hn]
  calc
    _ ≤ _ := displacement_sq_le f hx hy d.ok
    _ ≤ 2*(d.hi-d.lo) * (8*(d.hi-d.lo) * (2*N)) :=
      mul_le_mul_of_nonneg_left
        ((defect_le f hx hy d.ok).trans (mul_le_mul_of_nonneg_left hN (by positivity)))
        (by positivity)
    _ ≤ _ := by
      linear_combination 4*(d.hi-d.lo)^2*hn

variable {ι : Type} [Finite ι] {a b n : ℕ}

lemma displacement_splice [Alphabet X] {x : d.A X}
    {y : d.A (ComplexDigits a ι)} {z : d.A (ComplexDigits b ι)}
    (hx : Lower d.lo x) (hy : Lower d.lo y) (hz : Upper d.hi z)
    (h : n = a+b) (f : X → ComplexDigits n ι) :
    displacement f x (d.splice h y z) ≤
      displacement (fun i => (ComplexDigits.chart a b h ι (f i)).1) x y +
      displacement (fun i => (ComplexDigits.chart a b h ι (f i)).2) x z +
      6 * (d.hi - d.lo) * √(Nat.card ι) := by
  let e := ComplexDigits.chart a b h ι
  let g := fun i => e (f i)
  let c := fun p : X × ComplexDigits a ι => ComplexDigits.loadCarry b (ComplexDigits.carry p.2 (g p.1).1)
  have hc : shannon c ≤ 2 * Nat.card ι :=
    le_trans (shannon_mono (.of_comp (g := ComplexDigits.loadCarry b))) (ComplexDigits.carry_shannon_le ..)
  refine (peel_aux x y z f g e.symm c ?_).trans
    (add_le_add (peel_pair ..) (d.disp_bound (hx.pack hy) hz _ _ hc))
  intro i j k
  have : f i = e.symm ((g i).1, (g i).2) := (e.symm_apply_apply _).symm
  rw [this, ComplexDigits.chart_symm_add]
  apply congrArg _
  change (_, k - c (i,j) + (g i).2 + c (i,j)) = _
  rw [add_right_comm, sub_add_cancel]
  rfl

lemma caps_cold (Y : Type) [Alphabet Y] [AddCommGroup Y] : d.Capped (d.cold Y) :=
  caps_anchor d.A le_rfl d.ok

lemma caps_hot (Y : Type) [Alphabet Y] [AddCommGroup Y] : d.Capped (d.hot Y) :=
  caps_anchor d.A d.ok le_rfl

lemma free {x : d.A X} [AddCommGroup Y] {y : d.A Y} {t : ℝ}
    (hx : Lower t x) (hy : Upper t y) (f : X → Y) :
    displacement f x y = 0 :=
  dist_eq_zero.mpr (fix_shear f hx hy)

omit [Finite ι] in
lemma lower_splice {y : d.A (ComplexDigits a ι)} {z : d.A (ComplexDigits b ι)}
    (h : n = a+b) (hy : Lower d.lo y) (hz : Lower d.lo z) :
    Lower d.lo (d.splice h y z) :=
  Lower.run (hy.pack hz) _

variable {p q r : ℕ}

lemma lower_extendDigits (h : n = p+r+q) {y : d.A (ComplexDigits r ι)}
    (hy : Lower d.lo y) :
    Lower d.lo (d.extendDigits p q h y) :=
  d.lower_splice h (d.lower_splice rfl (d.caps_cold _).lower hy) (d.caps_hot _).lower

omit [StateSpace.Facts] [Finite ι] in
private lemma core (h : n = p+r+q) (x : ComplexDigits n ι) :
    (ComplexDigits.chart p r rfl ι (ComplexDigits.chart (p+r) q h ι x).1).2 =
      ComplexDigits.cut p r x := by
  have m (z : Bits n) :
      Bits.cut p r (Bits.low (by omega : p+r ≤ n) z) = Bits.cut p r z := by
    rw [← Bits.cut_zero_eq_low, Bits.cut_cut _ _ _ le_rfl, zero_add]
  exact funext fun i => Prod.ext (m (x i).1) (m (x i).2)

lemma displacement_extendDigits [Alphabet X] {x : d.A X} {y : d.A (ComplexDigits r ι)}
    (hx : Lower d.lo x) (hy : d.Capped y)
    (h : n = p+r+q) (f : X → ComplexDigits n ι) :
    displacement f x (d.extendDigits p q h y) ≤
      displacement (fun i => ComplexDigits.cut p r (f i)) x y +
      displacement (fun i => ComplexDigits.cut (p+r) q (f i)) x (d.hot _) +
      12 * (d.hi - d.lo) * √(Nat.card ι) := by
  refine (d.displacement_splice hx
    (d.lower_splice rfl (d.caps_cold _).lower hy.lower) (d.caps_hot _).upper h f).trans
    ((add_le_add (add_le_add
      (d.displacement_splice hx (d.caps_cold _).lower hy.upper rfl _) le_rfl) le_rfl).trans ?_)
  rw [d.free hx (upper_anchor d.A _)]
  simp only [core]
  rw [show (fun i => (ComplexDigits.chart _ _ h ι (f i)).2) = (fun i => ComplexDigits.cut (p+r) q (f i)) from rfl]
  exact le_of_eq (by ring)

lemma hot_to_extendDigits (h : n = p+r+q) {y : d.A (ComplexDigits r ι)} (hy : d.Capped y) :
    displacement id (d.hot _) (d.extendDigits p q h y) ≤
      12 * (d.hi - d.lo) * √(Nat.card ι) := by
  refine (d.displacement_extendDigits (d.caps_hot _).lower hy h id).trans ?_
  rw [d.free (lower_anchor d.A _) hy.upper,
    d.free (lower_anchor d.A _) (upper_anchor d.A _), zero_add, zero_add]

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
