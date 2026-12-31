module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Beam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotPrism
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Gain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Pay for intersections along the rotor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed Price

variable {p : Nat.Primes} {K : GField} {b : ℝ}
variable {R : Arith} [R.Coherent] {X : R.Bundle}
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {o : Z}
variable {v : FinPlace K} {w : ℝ} {Q : Prism X.Cut o} {P : Profile K.G → X.Cut}

private lemma rk_strip_inf (h : SlotPrism 1 w P Q v) (D : PosReal)
    {u z : Profile K.G} (hu : (u ⊓ z).mass = 0) (hm : (z + u).mass ≤ w) :
    rk (Q.strip 0 D (P u) ⊓ Q.strip 0 D (P z)) - rk o ≤ overlap v u z := by
  have hh := (h.lengths D).upper (f := 0) hu (by rwa [zero_add,add_comm])
  simp only [zero_add,one_mul,Profile.mass_zero,mul_zero,BTWin.len_eq] at hh
  rw [Q.strip_zero,Q.strip_zero]
  exact hh

private lemma gain_lower (h : SlotPrism 1 w P Q v)
    (D : PosReal) (y : ℕ → Z) (u : ℕ → Profile K.G)
    {β M κ a : ℝ} {t : ℕ → ℝ}
    (hs : ∀ i, y i ≤ Q.strip 0 D (P (u i)))
    (hg : ∀ i, gap (y i) o = β * M)
    (pair : ∀ i j, j < i →
      (u i ⊓ u j).mass = 0 ∧ overlap v (u i) (u j) ≤ β*κ*a^2*t i)
    {n} (hw : (∑ i ∈ Finset.range n, u i).mass ≤ w) :
    β * (n * M - κ * tax t a n) ≤ gain o y n := by
  induction n with
  | zero => simp [tax_zero,gain_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ] at hw
    have ih := ih ((Profile.mass_le_mass (le_add_of_nonneg_right bot_le)).trans hw)
    let z := ∑ i ∈ Finset.range n, u i
    have hd : (u n ⊓ z).mass = 0 := by
      rw [inf_comm]
      exact FitsTuple.null_sum _ _ _ fun i hi => by
        rw [inf_comm]
        exact (pair n i (Finset.mem_range.mp hi)).1
    have hl b : o ≤ Q.strip 0 D (P b) := by simpa using Q.le_strip 0 D (P b)
    have h₁ := sup_le (hs n) (hl _)
    have h₂ : stack o y n ≤ Q.strip 0 D (P z) := by
      refine stack_le _ _ (hl _) fun i hi => (hs i).trans (Q.strip_mono _ _ (h.mono ?_))
      exact Finset.single_le_sum (f := u) (fun _ _ => bot_le) (Finset.mem_range.mpr hi)
    have cost : rk ((y n ⊔ o) ⊓ stack o y n) - rk o ≤ n*(β*κ*a^2*t n) := by
      apply (sub_le_sub_right (rk_mono (inf_le_inf h₁ h₂)) _).trans
      apply (rk_strip_inf h D hd hw).trans
      unfold z
      rw [overlap_sum_right]
      exact (Finset.sum_le_sum fun i hi => (pair n i (Finset.mem_range.mp hi)).2).trans
        (by simp)
    have gap_eqn : gap (y n) (stack o y n) = gap (y n ⊔ o) (stack o y n) := by
      rw [gap_eq,gap_eq,sup_assoc,sup_eq_right.mpr (stack_ge _ _ _)]
    have solo := hg n
    rw [gap_eq] at solo
    rw [gain_succ,tax_succ,Nat.cast_succ,gap_eqn,gap]
    linarith only [ih,cost,solo]

private lemma pennon_pair {J : FBand b} (hs : J.len ≤ logPrime v.p)
    {m n} (hn : n < m) (i i' : K.G) {a c d t : ℝ} (hsz : 0 ≤ 2*c*a)
    (ht : d*t = logPrime v.p / (v.ramIdx ℚ) * (v.p.val : ℝ)^period m) :
    let u := pennon v.p J (period m) i (2*c*a)
    let z := pennon v.p J (period n) i' (2*c*a)
    (u ⊓ z).mass = 0 ∧ overlap v u z ≤ cash K J d c * Real.exp J.len * a^2 * t := by
  let k := period n - period m
  have hk : 0 < k := sub_pos.mpr (period_anti hn)
  have hc : coeff v k i i' ≤ logPrime v.p / (v.ramIdx ℚ) := by
    by_cases h : Matched v k i i'
    · exact (h.coeff_pos_shift hk).le
    rw [coeff_off h]; exact div_nonneg (logPrime_pos v.p).le (Nat.cast_nonneg _)
  have hp : (0:ℝ) < v.p.val := by exact_mod_cast v.p.2.pos
  have hl := J.len_pos
  simp only [pennon]
  let x := J.lo + period m * logPrime v.p
  rw [show J.lo + period n * logPrime v.p = x + k * logPrime v.p by
    unfold k x; rw [Int.cast_sub]; ring]
  constructor
  · rw [aligned_leg_inf hs (.inl hk.ne'),Profile.mass_zero]
  apply (aligned_overlap_bounds hl.le hs k i i' hsz hsz).2.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg hsz hsz) (by positivity))).trans
  apply le_of_eq
  have he : Real.exp (period m * logPrime v.p) = (v.p.val : ℝ)^period m := by
    rw [← Real.rpow_intCast,Real.rpow_def_of_pos hp,mul_comm,logPrime]
  rw [Real.exp_add,Real.exp_add,he,K.card_G,cash,volts,FBand.lower]
  linear_combination
    - (2*c*a)^2 * (J.len / K.d) * Real.exp J.lo * Real.exp J.len * ht

variable {J : FBand b} {c d : ℝ} {f : Fan p} {j : ℕ → K.G} {C : Crown p K.G}
    {I : Ink p Z} {r : K.G → ℝ → Z} {g : AinfC p → ℝ → Z}

lemma Beam.spread (hp : v.p = p) {i ι π}
    (hr : Rotor d C i ι π (v.ramIdx ℚ) f j)
    (h : SlotPrism 1 w P Q v) (hf : Fits p K w J c) {δ} (he : Real.exp J.len ≤ 1+δ)
    (hb : Beam Q P C I J c d f j r g) :
    Spread f o (fun y t => g y (d*t)) (volts J d c) (cash K J d c) δ := by
  subst p
  have hd := hr.pos
  have hc := hf.pos
  have hcsh := cash_pos K J hd hc
  refine ⟨hcsh,fun hy => hb.hinge hy,?_⟩
  intro n hn M a hM ha
  have hn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 < a := pos_of_mul_pos_right (ha.symm ▸ zero_lt_one) (by linarith)
  have ha2 : a ≤ 1/2 := by nlinarith
  have hsz : 0 ≤ 2*c*a := by positivity
  let D : PosReal := ⟨volts J d c * (a*M),mul_pos (volts_pos J hd hc) (by positivity)⟩
  let u k := pennon v.p J (period k) (j k) (2*c*a)
  apply gain_lower h D _ u
  · intro k
    refine (hb.tip k _ (mul_pos hd hM)).le_strip hsz (by nlinarith) ?_
    unfold volts
    ring
  · intro k
    have ht := hb.hinge (hr.tip k) le_rfl hM.le (show a ∈ Set.Icc (0:ℝ) 1 from
      ⟨ha0.le,by linarith⟩)
    simpa [hb.zero (hr.tip k)] using ht
  · intro k l hl
    obtain ⟨ha,hb⟩ := pennon_pair hf.short hl (j k) (j l) hsz (hr.time k)
    refine ⟨ha,hb.trans ?_⟩
    have ht := (hr.bounds k).1
    gcongr
  · rw [Profile.mass_sum]
    simp only [u,pennon,mass_leg _ _ J.len_pos.le hsz,K.card_G,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    apply le_of_eq_of_le _ hf.slack.le
    linear_combination 2*c * (J.len / K.d) * ha

lemma Sheet.launch [BoxBranchAPI] (hp : v.p = p) {i ι π}
    (s : Sheet C i ι π (v.ramIdx ℚ)) (hw : 0 < w) (h : SlotPrism 1 w P Q v)
    (play : ∀ {d f j} {J : FBand b} {c}, Rotor d C i ι π (v.ramIdx ℚ) f j →
      Fits p K w J c → ∃ r g, Beam Q P C I J c d f j r g)
    (A : FBand b) :
    Launches C I X Q P A i := by
  intro u
  obtain ⟨d,f,j,hd,hr⟩ := s.rotor u
  refine ⟨d,f,hd,hr.toOK,?_⟩
  intro c δ hc hδ
  filter_upwards [mesh_fits p K A hw hc hδ] with J hJ
  obtain ⟨r,g,hb⟩ := play hr hJ.1
  exact ⟨r,g,hb.fronts,hb.toRoll,hb.spread hp hr h hJ.1 hJ.2⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
