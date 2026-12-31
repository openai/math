module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Lens

/-!
# Infinitesimal rotations: asking matrix coefficients

Using a lens against the reference cluster, approximate by finite
market rules (U12.2 Eq28).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor

open Set Filter Topology

private lemma abs_combo {X : Type} {t : Finset X} {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (one : ∑ x ∈ t, p x = 1) {f : X → ℝ} {c : ℝ} (h : ∀ x, p x ≠ 0 → |f x| ≤ c) :
    |∑ x ∈ t, p x * f x| ≤ c := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ x ∈ t, p x * c := Finset.sum_le_sum fun x _ => by
      by_cases e : p x = 0
      · simp [e]
      rw [abs_mul, abs_of_nonneg (hp x)]
      exact mul_le_mul_of_nonneg_left (h x e) (hp x)
    _ = c := by rw [← Finset.sum_mul,one,one_mul]

lemma quadrature {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (m : Mean X) (F : X → Y → ℝ)
    (cf : Continuous (Function.uncurry F)) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : Finset X) (p : X → ℝ), (∀ x, 0 ≤ p x) ∧ (∑ x ∈ t, p x = 1) ∧
      ∀ y, |(∑ x ∈ t, p x * F x y) - m.expect (fun x => F x y)| ≤ ε := by
  let g := ContinuousMap.curry ⟨_,cf⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z => {x | dist (g z) (g x) < ε})
    (fun z => isOpen_lt (continuous_const.dist g.continuous) continuous_const)
    (fun x _ => mem_iUnion.mpr ⟨x,(dist_self (g x)).trans_lt he⟩)
  let a z x := max (ε - dist (g z) (g x)) 0
  let b x := ∑ z ∈ t, a z x
  have hb x : 0 < b x := by
    obtain ⟨z,hz,d⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact Finset.sum_pos' (fun _ _ => le_max_right ..)
      ⟨z,hz,lt_max_of_lt_left (sub_pos.mpr d)⟩
  let p z x := a z x / b x
  have hp z x : 0 ≤ p z x := div_nonneg (le_max_right ..) (hb x).le
  have cp z : Continuous (p z) := by
    have c i : Continuous (a i) := by unfold a; fun_prop
    exact (c z).div (continuous_finsetSum _ fun i _ => c i) (fun x => (hb x).ne')
  have one x : ∑ z ∈ t, p z x = 1 := by
    unfold p
    rw [← Finset.sum_div]
    exact div_self (hb x).ne'
  refine ⟨t,fun z => m.expect (p z), fun z => m.nonneg (cp z) (hp z), ?_, fun y => ?_⟩
  · rw [← Mean.expect_sum,funext one,Mean.expect_const]
  simp only [← Mean.expect_mul_const,← Mean.expect_sum,← Mean.expect_sub]
  apply m.abs_le ((continuous_finsetSum _ fun z _ => (cp z).mul continuous_const).sub
    (cf.comp (continuous_id.prodMk continuous_const)))
  intro x
  have d z (hne : p z x ≠ 0) : |F z y - F x y| ≤ ε := by
    change dist (g z y) (g x y) ≤ ε
    apply (ContinuousMap.dist_apply_le_dist _).trans
    by_contra! hi
    exact hne (by simp [p,a,max_eq_right (sub_nonpos.mpr hi.le)])
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul] using!
    abs_combo (fun z => hp z x) (one x) d

open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local irreducible] Kernel.score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {K : Kernel D G} {E : Experiments D} {n : ℕ}
variable {S : UDual G → Prop} {d : UDual G → ℝ} {X : UDual G}

variable [IsTopologicalGroup G] [CompactSpace G]

private theorem Lens.ask (L : Lens K d X) (T : X.Mat →L[ℝ] ℝ) :
    ∃ c, 0 < c ∧ ∀ {ε}, 0 < ε → ∀ {n} (i j ref : Fin n), j < i → ref < i →
      ∃ R : Rule K i, ∀ s (g : Gauges G n), g ref = unit →
        |1 - R.ask s (screen K g) - c * T (A X (1+d X) (g j))| ≤ ε := by
  let W : X.Mat →ₗ[ℝ] ℝ :=
    { toFun := fun a => T (star a)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  let F w (z : Slot G × Slot G) :=
    W (L.weight w) * (quoteAt K L.f z.1 z.2 w - quoteAt K L.f unit unit w)
  have cf : Continuous (Function.uncurry F) :=
    (W.continuous_of_finiteDimensional.comp (L.continuous.comp continuous_fst)).mul
      ((L.cont_q continuous_snd.fst continuous_snd.snd continuous_fst).sub
        (L.cont_q continuous_const continuous_const continuous_fst))
  have read x : (haarPair G).expect (fun w => F w (x,unit)) = T (A X (1+d X) x) := by
    have e y := congrArg W (L.read y unit)
    simp only [Mean.dual_cen,map_smul,smul_eq_mul] at e
    have h w : F w (x,unit) = quoteAt K L.f x unit w * W (L.weight w) -
        quoteAt K L.f unit unit w * W (L.weight w) := by unfold F; dsimp; ring
    rw [funext h,Mean.expect_sub,e,e,← map_sub]
    simp [bid,W]
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image cf.abs.continuousOn
  let c := 1 / (4*(1+|b|))
  have hc : 0 < c := by unfold c; positivity
  have cb : c * b < 1/2 := by
    rw [show c * b = b / (4*(1+|b|)) by unfold c; ring, div_lt_iff₀ (by positivity)]
    linarith [le_abs_self b, abs_nonneg b]
  refine ⟨c,hc,?_⟩
  intro ε hε n i j ref hj hr
  obtain ⟨t,p,hp,one,approx⟩ := quadrature (haarPair G) F cf (div_pos hε hc)
  let Z (v : Tape D G n) w :=
    W (L.weight w) * (v.2 (L.tag j ref w) - quoteAt K L.f unit unit w)
  let val v := ∑ w ∈ t, p w * Z v w
  let R (_ : ℝ) v := 1 + -c * val v
  have al : Allowed i R := by
    apply Allowed.add (.const _)
    unfold val
    simp_rw [Finset.mul_sum]
    refine Allowed.sum (F := fun w _ v => -c * (p w * Z v w)) t (fun w _ => ?_)
    let a := -c * (p w * W (L.weight w))
    have e v : -c * (p w * Z v w) = a * v.2 (L.tag j ref w) +
        - (a * quoteAt K L.f unit unit w) := by unfold Z a; ring
    simp_rw [e]
    exact .add (.score a (L.tag j ref w) hj hr) (.const _)
  refine ⟨⟨R,al,?_,?_⟩,?_⟩
  · intro s _ q hq x
    have h : |val (tape K q x)| ≤ b := by
      refine abs_combo hp one (fun w _ => ?_)
      let k := L.tag j ref w
      let u : Slot G := (⟨q j,hq j⟩,x k.i * w.1⁻¹)
      let v : Slot G := (⟨q ref,hq ref⟩,x k.j * w.2⁻¹)
      have e : (tape K q x).2 (L.tag j ref w) = quoteAt K L.f u v w := by
        unfold quoteAt u v
        simp only [inv_mul_cancel_right]
        rfl
      unfold Z
      rw [e]
      exact hb ⟨(w,u,v), trivial,rfl⟩
    have l := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hc.le
    have r := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hc.le
    unfold R
    constructor <;> linarith
  · simp [R,val,Z,L.center]
  · intro s g hg
    change |1 - (1 + -c * _) - _| ≤ ε
    have a := approx (g j, g ref)
    change |val (screen K g) - (haarPair G).expect _| ≤ ε / c at a
    rw [hg,read, le_div_iff₀ hc] at a
    rw [neg_mul,← sub_eq_add_neg,sub_sub_cancel,← mul_sub, abs_mul, abs_of_pos hc,
      mul_comm]
    exact a

variable (K d) in
/-- Realizability of child-price rules to arbitrary accuracy. -/
def CanAsk (η : Key S → ℝ) : Prop :=
  ∀ {ε}, 0 < ε → ∀ {n} (i j ref : Fin n), j < i → ref < i →
    ∀ k, ∃ R : Rule K i, ∀ s (g : Gauges G n), g ref = unit →
      |1 - R.ask s (screen K g) - child d η k (g j)| ≤ ε

lemma Lenses.ask (h : Lenses K S d) :
    ∃ η : Key S → ℝ, (∀ k, 0 < η k) ∧ CanAsk K d η := by
  choose η pos hη using fun k : Key S => (h k.X k.active).some.ask k.L
  refine ⟨η,pos,?_⟩
  rintro ε he n i j ref hj hr (_|k)
  · refine ⟨⟨fun _ t => 1/2 + (1/2)*t.1 j,.add (.const _) (.price _ j hj),?_,?_⟩, ?_⟩
    · intro s _ p hp x
      change 1/2 + (1/2)*p j ∈ _
      constructor <;> linarith [(hp j).1,(hp j).2]
    · norm_num [tape]
    · intro s g _
      change |1 - (1/2 + (1/2)*price (g j)) - (1/2)*(1-price (g j))| ≤ ε
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact hη k he i j ref hj hr

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor
