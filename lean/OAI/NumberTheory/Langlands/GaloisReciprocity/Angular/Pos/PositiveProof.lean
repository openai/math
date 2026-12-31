module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos.CMPositive
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Budget
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Direction

/-!
# The positive shift comparisons

The key observation is that pushing through the high slot a digit computed
in a matched low slot incurs the *same* multiplier in the residue and
archimedean coordinates. No division of rounded values is needed.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos

variable {N n J d r : ℕ}

private def dot (ω : Tone d r) (x : Vec r) (l : Fin d) : ℂ :=
  ∑ i, ω l i * x i

private def a (ω : Tone d r) (θ : Fin J → ℝ) (p : Packet N d) (x : Vec r)
    (l : Fin d) (j : Fin J) : ℂ :=
  ((N : ℂ) * θ j) * p.α l * dot ω x l

private def round (z : ℂ) : GaussianInt :=
  ⟨⌊z.re⌋, ⌊z.im⌋⟩

private lemma err_round (L : ℝ) [Tall L] (z : ℂ) :
    BD L 1 ((round z : ℂ) - z) := by
  apply BD.of_re_im (i := 0)
  · rw [Complex.sub_re, round, GaussianInt.re_toComplex]
    exact BD.floor ..
  · rw [Complex.sub_im, round, GaussianInt.im_toComplex]
    exact BD.floor ..

private lemma sum_re (ω : Tone d r) (θ : Fin J → ℝ) (p : Packet N d) (x : Vec r) (j) :
    ∑ l, (a ω θ p x l j).re = N * θ j * (p.A ω ⬝ᵥ x) := by
  simp only [a, dot, Packet.A, dotProduct, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma paint_low (K : YKit r) (ω : Tone d r) (θ : Fin J → ℝ)
    (p q : Packet N d) (y : K.Y n) (l : Fin d) (j : Fin J)
    (g : GaussianInt) (he : (q.β l : Tint N) = reduceTint N g * p.β l) :
    q.paint (push K ω θ p y) l j =
      reduceTint N (g * round (a ω θ p (K.point y) l j)) := by
  rw [Packet.paint, push, he, mul_assoc, ← mul_assoc (p.β l : Tint N),
    Units.mul_inv, one_mul, map_mul]
  rfl

variable {L : ℝ} [Tall L] [Huge L n]
    {K : YKit r} (hk : K.Fine L n)
    {ω : Tone d r} {θ : Fin J → ℝ}
    (hd : (d : ℝ) ≤ Real.exp L) (hr : (r : ℝ) ≤ Real.exp L)
    (hω : ω.Bounded L)
    (hθ : ∀ j, BD L (-100) (N * θ j / n))

include hk hr hω hθ

private lemma pushed {p q : Packet N d} (hm : p.Match q L n)
    (y : K.Y n) (l : Fin d) (j : Fin J) :
    ∃ w : GaussianInt, BD L 3 (a ω θ q (K.point y) l j - (w : ℂ)) ∧
      q.paint (push K ω θ p y) l j = reduceTint N w := by
  obtain ⟨g, hg, hm, he⟩ := hm.2.2 l
  refine ⟨_, ?_, paint_low _ _ _ _ _ _ _ _ g he⟩
  have hyi (i) : BD L 100 (K.point y i) := hk.bound ..
  have hd' : BD L 102 (dot ω (K.point y) l) :=
    BD.sum_fin hr (fun i => (hω.bd l i).mul (hyi i).ofReal)
  have hg' := cost_of_exp hg
  refine (((((hθ j).ofReal.mul (bd_unit_inv' L hm)).mul hd').sub
    (hg'.mul (err_round L (a ω θ p (K.point y) l j))))).imp ?_
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (huge_pos L n).ne'
  rw [map_mul]
  unfold a
  push_cast
  field_simp
  ring

include hd

private lemma spun {p : Packet N d} (hp : p.Bounded L)
    {U b} (hu : Rotates n U (p.A ω) b) (y : K.Y n)
    (hy : ∀ i, n * |K.point (K.rot U y) i - U (K.point y) i| ≤ Real.exp L) :
    SmallZ L (literal N K θ (p.A ω) y - literal N K θ b (K.rot U y)) := by
  let v := p.A ω
  let x := K.point y
  let z := K.point (K.rot U y)
  have hzi (i) : BD L 100 (z i) := hk.bound ..
  have hv (i) : BD L 4 (U v i) := (abs_le_len _ _).trans (by
    rw [hu.orth.len_eq]
    exact len_bd hr (hp.bdA hd hω))
  have hn := huge_pos L n
  have hzx (i) : BD L 1 (n * (U x i - z i)) := by
    rw [BD, Real.norm_eq_abs, cost_one, abs_mul, abs_of_pos hn, abs_sub_comm]
    exact hy i
  have hs : BD L 7 (n * (v ⬝ᵥ x - b ⬝ᵥ z)) := by
    rw [← hu.orth, dotProduct, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply BD.sum_fin (i := 6) hr
    intro i
    refine (((hv i).mul (hzx i)).add
      ((bd_unit_inv L (hu.approx i)).mul (hzi i))).imp ?_
    change _ = _ + n * (U v i - b i) * _
    ring
  intro j
  let f := N * θ j * (v ⬝ᵥ x)
  let g := N * θ j * (b ⬝ᵥ z)
  refine ⟨⌊f⌋-⌊g⌋, ?_, (Int.cast_sub ..).symm⟩
  change BD L 20 (_ : ℝ)
  rw [Int.cast_sub]
  refine ((((hθ j).mul hs).add ((BD.floor L f).sub (BD.floor L g))).relax
    (by decide)).imp ?_
  unfold f g
  field_simp
  ring

theorem estimates : Estimates N n K L ω θ where
  activate {p q} hm y l j := by
    obtain ⟨w, hw, ew⟩ := pushed hk hr hω hθ hm y l j
    let z := a ω θ q (K.point y) l j
    refine ⟨round z - w, ?_, ?_⟩
    · change BD L 20 (_ : ℂ)
      rw [map_sub]
      refine (((err_round L z).add hw).relax (by decide)).imp ?_
      rw [← sub_add_sub_cancel _ z]
    · rw [Pi.sub_apply, Pi.sub_apply, ew, paint_low K ω θ q q y l j 1 (by simp), one_mul,
        map_sub]
  replace {p q} hm y j := by
    choose w hw ew using fun l => pushed hk hr hω hθ hm y l j
    let z := N * θ j * (q.A ω ⬝ᵥ K.point y)
    refine ⟨⌊z⌋ - ∑ l, (w l).re, ?_, ?_⟩
    · change BD L 20 (_ : ℝ)
      refine (((BD.floor L z).add (BD.sum_fin hd fun l => (hw l).re)).relax (by decide)).imp ?_
      simp only [Complex.sub_re, Finset.sum_sub_distrib, sum_re, Int.cast_sub,
        Int.cast_sum, GaussianInt.intCast_re]
      abel
    · simp only [Pi.sub_apply, literal, trace, ew, re_reduceTint, Int.cast_sub, Int.cast_sum]
      rfl
  rotate := by
    intro _ hp U _ hu
    have := huge_neZero L n
    rw [← Usual.equiv_iff (K.rot U)]
    simpa only [Equiv.symm_apply_apply] using
      (hk.rot_ok hu.orth).imp (fun y => spun hk hd hr hω hθ hp hu y)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos
