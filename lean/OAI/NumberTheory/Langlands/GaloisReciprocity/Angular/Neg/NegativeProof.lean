module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Quiet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg.Bins
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg.Variation
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Direction

/-!
# Negative comparisons
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg

variable {L : ℝ} [Tall L] {r n : ℕ} {K : YKit r} (hr : (r : ℝ) ≤ Real.exp L)
    (hk : K.Quiet L)

/-- Negative floor shift, in mesh units. -/
private def step (n : ℕ) (x : Vec r) : Disp r :=
  fun i => -⌊n * x i⌋

omit [Tall L] in
include hr in
private lemma step_err (n : ℕ) (x : Vec r) :
    len (real (step n x) + (n:ℝ) • x) ≤ cost L 1 := by
  apply len_bd (k := 0) hr
  intro i
  change BD _ _ (((-⌊_⌋ : ℤ) : ℝ) + n * x i)
  exact (BD.floor L (n * x i)).neg.imp (by rw [Int.cast_neg]; ring)

include hr hk

private lemma close_vary {A R : Type} [Finite A] (a : A → R)
    (y : A → K.Y n) (u v : A → Vec r)
    {P : A → Prop} (hp : Usual (cost L (-40)) P)
    (hv : ∀ x z, P z → a x = a z → ∀ i,
      BD L (-3) (n * ((v x i - v z i) - (u x i - u z i)))) :
    Close (err L)
      (fun x t => (a x, K.read (K.shift (reduce n (step n (u x))) (y x)) t))
      (fun x t => (a x, K.read (K.shift (reduce n (step n (v x))) (y x)) t)) := by
  classical
  have hd (c : R) : ∃ d : Disp r, c ∈ Set.range a →
      ∃ x, a x = c ∧ d = step n (v x) - step n (u x) := by
    by_cases hc : c ∈ Set.range a
    · obtain ⟨x,rfl⟩ := hc
      exact ⟨_, fun _ => ⟨x,rfl,rfl⟩⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose d hd using hd
  let e : Equiv.Perm (R × K.Y n) := {
    toFun p := (p.1, K.shift (reduce n (d p.1)) p.2)
    invFun p := (p.1, K.shift (-reduce n (d p.1)) p.2)
    left_inv := by intro; simp [YKit.shift]
    right_inv := by intro; simp [YKit.shift] }
  rw [← cost_neg_ten]
  refine ⟨e, ((hp.fst.meet hk.absorb.snd).relax (by decide)).imp ?_⟩
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  obtain ⟨x,hx,hd⟩ := hd (a z) ⟨z,rfl⟩
  let δ := step n (u z) + d (a z) - step n (v z)
  have hδ : len (real δ) ≤ cost L 10 := by
    apply len_bd (k := 9) hr
    intro i
    have hs (w : Vec r) :
        BD L 0 (((step n w i) : ℝ) + n * w i) :=
      (BD.floor L (n * w i)).neg.imp (by rw [step, Int.cast_neg]; ring)
    have htot := (((hs (u z)).add ((hs (v x)).sub (hs (u x)))).sub (hs (v z))).sub
      (hv x z hz hx i)
    refine (htot.relax (by decide)).imp ?_
    simp only [δ, real, hd, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
    ring
  obtain ⟨t', ht'⟩ := ht δ hδ
  refine ⟨t', Prod.ext rfl (Prod.ext rfl ?_)⟩
  simp only [e, Equiv.coe_fn_mk, YKit.read, YKit.shift]
  funext i
  simp only [reduce, ← ht', δ, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
  abel

omit hk

variable [Huge L n]

private lemma spin_bounds {U : Vec r → Vec r} {a b : Vec r} (hu : Rotates n U a b)
    (ha : ∀ i, BD L 3 (a i)) (c : ℝ) (hc : BD L (-100) c) :
    len (real (step n (c • a))) ≤ n * cost L (-40) ∧
    len (U (real (step n (c • a))) - real (step n (c • b))) ≤ cost L 10 := by
  constructor
  · have hsm : len (c • a) ≤ cost L (-96) :=
      (len_bd (x := c • a) (k := -97) hr (fun i => (hc.mul (ha i)).relax (by decide))).trans
        (cost_le (by decide))
    let u := real (step n (c • a))
    have hn := huge_pos L n
    calc
      len u ≤ len (u + (n:ℝ) • (c • a)) + len ((n:ℝ) • (c • a)) := by
        simpa using len_sub (u + (n:ℝ) • (c • a)) ((n:ℝ) • (c • a))
      _ ≤ n * cost L (-96) + n * cost L (-96) := by
        apply add_le_add
        · refine (step_err hr n _).trans ?_
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (Huge.huge (L := L)) (cost_pos ..).le)
          rw [← cost_add]
          exact cost_le (by decide)
        · rw [len_smul, abs_of_pos hn]
          exact mul_le_mul_of_nonneg_left hsm hn.le
      _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left ((add_cost_le ..).trans (cost_le (by decide))) hn.le
  · let e (x : Vec r) := real (step n (c • x)) + (n : ℝ) • (c • x)
    have hrot : len ((n : ℝ) • (c • (U a - b))) ≤ cost L 1 := by
      apply len_bd (k := 0) hr
      intro i
      change BD L 0 (n * (c * (U a i - b i)))
      rw [mul_left_comm]
      exact (hc.mul (bd_unit_inv L (hu.approx i))).relax (by decide)
    rw [show U (real (step n (c • a))) - real (step n (c • b)) =
      (U (e a) - e b) - (n:ℝ) • (c • (U a - b)) by
        unfold e
        rw [hu.orth.map_add, hu.orth.map_smul, hu.orth.map_smul, smul_sub, smul_sub]
        abel]
    have h₀ := step_err hr n (c • a)
    rw [← hu.orth.len_eq] at h₀
    have h₁ := (len_sub (U (e a)) (e b)).trans
      ((add_le_add h₀ (step_err hr n _)).trans (add_cost_le ..))
    exact (len_sub _ _).trans ((add_le_add h₁ hrot).trans
      ((add_cost_le ..).trans (cost_le (by decide))))

omit hr

variable {N d J : ℕ} {B : BinKit N} {ω : Tone d r} {γ : Fin J → ℝ}

omit [Tall L] [Huge L n] in
private lemma shear_step (p : Packet N d) (w) :
    shear (n := n) K ω γ p w =
      K.shift (reduce n (step n (amount ω γ p w))) := by
  unfold shear reduce step
  simp

omit [Tall L] [Huge L n] in
private lemma literal_step (b) (v) :
    literal (n := n) K γ b v =
      K.shift (reduce n (step n ((∑ j, γ j * v j) • b))) := by
  unfold literal reduce step
  simp [mul_comm]

include hr hk

theorem estimates [Huge L N]
    (hd : (d : ℝ) ≤ Real.exp L) (hJ : (J : ℝ) ≤ Real.exp L)
    (hb : BinFine B L) (hω : ω.Bounded L)
    (hγ : ∀ j, BD L (-100) (N * γ j)) :
    Estimates K n B L ω γ where
  activate {p q} hm := by
    have := huge_neZero L n
    have := huge_neZero L N
    simp only [shear_step]
    exact close_vary hr hk (fun x : W N d J × K.Y n => bin B p x.1) Prod.snd
      (fun x => amount ω γ p x.1) (fun x => amount ω γ q x.1)
      (usual_safe q (Huge.huge (L := L)) hd hJ).fst
      (fun _ _ hz he i => vary_bin hd hJ hm hω hγ hb hz he i)
  replace := by
    intro p q hm V _ v hv
    have := huge_neZero L n
    have := huge_neZero L N
    have hv' x j : |(v x j : ℝ)| ≤ N * cost L (-100) := by
      rw [cost_neg L 100, ← div_eq_mul_inv]
      exact hv x j
    simp only [shear_step, literal_step]
    refine close_vary hr hk
      (fun x : V × W N d J × K.Y n => mask p x.2.1 (v x.1)) (fun x => x.2.2)
      (fun x => amount ω γ q x.2.1) (fun x => (∑ j, γ j * v x.1 j) • p.B ω)
      (usual_safe q (Huge.huge (L := L)) hd hJ).fst.snd ?_
    intro x z hz he i
    refine (vary_mask hd hJ hm hω hγ hz (hv' x.1) (hv' z.1) he i).neg.imp ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_neg, neg_sub, mul_comm (p.B ω i), mul_comm (p.B ω i)]
  rotate := by
    intro p hp U b hu V S _ a v hv
    have := huge_neZero L n
    simp only [literal_step]
    let c x := ∑ j, γ j * (v x j : ℝ)
    have hc x : BD L (-100) (c x) := by
      have hn := huge_pos L N
      apply BD.sum_fin (i := -101) hJ
      intro j
      have hv' : BD L (-100) ((v x j : ℝ) / N) := by
        rw [BD, Real.norm_eq_abs, abs_div, abs_of_pos hn, div_le_iff₀ hn,
          mul_comm, cost_neg L 100, ← div_eq_mul_inv]
        exact hv x j
      refine (((hγ j).mul hv').relax (by decide)).imp ?_
      field_simp
    let e := K.rot (n := n) U
    refine ⟨(Equiv.refl S).prodCongr e, ?_⟩
    apply (Usual.equiv_iff (Equiv.prodAssoc ..).symm).mp
    apply Usual.fiber
    intro x
    apply (Usual.equiv_iff (e.prodCongr (Equiv.refl _))).mp
    obtain ⟨h1,h2⟩ := spin_bounds hr hu (hp.bdB hd hω) (c x) (hc x)
    refine (hk.spin hu.orth _ _ h1 h2).imp ?_
    intro s hs
    obtain ⟨t,ht⟩ := hs
    refine ⟨t, Prod.ext rfl ?_⟩
    simpa only [Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply, e,
      Equiv.symm_apply_apply, Equiv.refl_apply, Prod.map, c, YKit.report] using ht

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg
