module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.HeightSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.D.DistanceSpec
public import OAI.NumberTheory.Transcendence.Geo.SA.QE
import OAI.NumberTheory.Transcendence.Geo.SA.Points
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-!
# Semialgebraic separation over periods

P1 cor:D-distance. By quantifier elimination a frontier point is
a root of one of finitely many polynomial tests in the parameters,
nonzero after specialization. Each of its coefficients, if nonzero,
is bounded from above and below by applying the height result with
algebraic parameters adjoined as branches.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Arith Geo

attribute [local instance] realStructure


section Language

open FirstOrder.Language

variable {α X : Type} [SACoord X] {n : ℕ}

private lemma term_sa (t : orderedRing.Term α)
    (f : X → α → ℝ) (hf : ∀ i, SA ∅ (fun x ↦ f x i)) :
    SA ∅ (fun x ↦ t.realize (f x)) := by
  induction t with
  | var i => exact hf i
  | func F ts ih =>
    rcases F with F|F
    · cases F
      · exact (ih 0).add (ih 1)
      · exact (ih 0).mul (ih 1)
      · exact (ih 0).neg
      · change SA ∅ (fun _ : X ↦ (0:ℝ)); sadef
      · change SA ∅ (fun _ : X ↦ (1:ℝ)); sadef
    · cases F

private lemma formula_sa_aux (φ : orderedRing.BoundedFormula α n)
    (f : X → α → ℝ) (g : X → Fin n → ℝ)
    (h : ∀ i, SA ∅ (fun x ↦ Sum.elim (f x) (g x) i)) :
    SA ∅ (fun x ↦ φ.Realize (f x) (g x)) := by
  induction φ generalizing X with
  | falsum =>
    simp only [BoundedFormula.Realize]
    sadef
  | equal t u =>
    simp only [BoundedFormula.Realize]
    exact (term_sa t _ h).eq (term_sa u _ h)
  | rel R ts =>
    simp only [BoundedFormula.Realize]
    rcases R with R|R
    · cases R
    · cases R
      exact (term_sa (ts 0) _ h).le (term_sa (ts 1) _ h)
  | imp _ _ ih jh =>
    simp only [BoundedFormula.Realize]
    exact (ih f g h).imp (jh f g h)
  | all _ ih =>
    simp only [BoundedFormula.Realize]
    refine SA.all (ih _ _ ?_)
    have fst : SA ∅ (fun x : X × ℝ ↦ x.1) := by sadef
    rintro (i | j)
    · exact (h (.inl i)).comp fst
    · simp only [Sum.elim_inr]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.snoc_last]
        sadef
      · simp only [Fin.snoc_castSucc]
        exact (h (.inr i)).comp fst

private lemma formula_sa (φ : orderedRing.Formula α)
    (f : X → α → ℝ) (hf : ∀ i, SA ∅ (fun x ↦ f x i)) :
    SA ∅ (fun x ↦ φ.Realize (f x)) := by
  unfold Formula.Realize
  apply formula_sa_aux
  rintro (i | i)
  · exact hf i
  · exact Fin.elim0 i

end Language

variable {P : IntermediateField qbar ℂ}
variable {ι κ : Type}

open Real Set

private def small (D : ℕ) (B : ℝ) (z : qbar) : Prop :=
  (minpoly ℚ z).natDegree ≤ D ∧ height z ≤ B

private lemma lift_small {e B} {y : ℝ} (ha : IsAlgebraic ℚ y)
    (hd : (minpoly ℚ y).natDegree ≤ e) (hh : height y ≤ B) :
    ∃ z : qbar, (z : ℂ) = (y : ℂ) ∧ small e B z := by
  let f := Complex.ofRealHom.toRatAlgHom
  let z : qbar := ⟨f y, mem_algebraicClosure_iff.mpr (ha.algHom f)⟩
  refine ⟨z,rfl,?_,?_⟩
  · rw [← minpoly.algHom_eq qbar.val.toRingHom.toRatAlgHom qbar.val.injective z,
      show qbar.val.toRingHom.toRatAlgHom z = f y from rfl, minpoly.algHom_eq f f.injective]
    exact hd
  · rw [← height_map qbar.val, show qbar.val z = f y from rfl, height_map]
    exact hh

open MvPolynomial

private lemma linear_root (x : ι → ℂ) {d D : ℕ} {B : ℝ}
    (hd : 1 ≤ d) (h0 : small D B 0) (hneg : small D B (-1))
    {z : qbar} (hz : small D B z) :
    ∃ p, InBox d D B p ∧ RootChoice x p z := by
  classical
  refine ⟨C z - X none, ⟨(totalDegree_sub _ _).trans ?_, fun i ↦ ?_⟩, ?_⟩
  · rw [totalDegree_C, totalDegree_X, sup_eq_right.mpr (Nat.zero_le _)]
    exact hd
  · change small D B _
    rw [coeff_sub]
    by_cases h : i = 0
    · subst i
      simpa [coeff_X] using hz
    · rw [coeff_C, ite_eq_right (Ne.symm h), coeff_X, zero_sub]
      split
      · exact hneg
      · rwa [neg_zero]
  · have he : evalLast x (C z - X none) = Polynomial.C (z : ℂ) - Polynomial.X := by
      rw [evalLast, map_sub, aeval_C, aeval_X]
      rfl
    rw [RootChoice, he]
    exact ⟨sub_ne_zero.mpr (sub_ne_zero.mp (Polynomial.X_sub_C_ne_zero _)).symm,
      by simp [Polynomial.IsRoot]⟩

private lemma uniform_caps {s : Set (MvPolynomial ι qbar)} (hs : s.Finite) (e : ℕ) :
    ∃ (d D : ℕ) (c : ℝ), 1 ≤ d ∧ e ≤ D ∧ 1 ≤ c ∧ ∀ B, 1 ≤ B →
      small D (c * B) 0 ∧ small D (c * B) (-1) ∧ ∀ p ∈ s, InBox d D (c * B) p := by
  let t := insert (0 : qbar) (insert (-1) (⋃ p ∈ s, Set.range p.coeff))
  have ht : t.Finite := ((hs.biUnion (fun p _ ↦ (AddMonoidAlgebra.coeff p).finite_range)).insert _).insert _
  obtain ⟨d,hd⟩ := (hs.image totalDegree).bddAbove
  obtain ⟨D,hD⟩ := (ht.image fun z ↦ (minpoly ℚ z).natDegree).bddAbove
  obtain ⟨c,hc⟩ := (ht.image height).bddAbove
  refine ⟨max 1 d, max e D, max 1 c, le_max_left .., le_max_left .., le_max_left ..,
    fun B hB ↦ ?_⟩
  have hsmall (z) (hz : z ∈ t) : small (max e D) (max 1 c * B) z :=
    ⟨le_trans (hD (mem_image_of_mem _ hz)) (le_max_right ..),
      le_trans (hc (mem_image_of_mem _ hz)) ((le_max_right ..).trans
        (le_mul_of_one_le_right (by positivity) hB))⟩
  exact ⟨hsmall _ (.inl rfl), hsmall _ (.inr (.inl rfl)), fun p hp ↦
    ⟨le_trans (hd (mem_image_of_mem _ hp)) (le_max_right ..), fun i ↦
      hsmall _ (.inr (.inr (mem_biUnion hp (mem_range_self _))))⟩⟩

private def point (x : ι → ℝ) (a : κ → ℝ) :
    MvPolynomial (ι ⊕ κ) ℤ →+* ℝ :=
  eval₂Hom (algebraMap ℤ ℝ) (Sum.elim x a)

variable [Finite ι] [Finite κ] {x : ι → ℝ}

private lemma test_values (h : HeightResults P) (hx : ∀ i, IsAlgebraic P (x i : ℂ))
    (e : ℕ) {t : Set (MvPolynomial (ι ⊕ κ) ℤ)} (ht : t.Finite) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ (a : κ → ℝ), ParamBound e B a →
      ∀ p ∈ t, point x a p ≠ 0 → |log ‖point x a p‖| ≤ C * B := by
  obtain ⟨s,⟨g⟩⟩ := Finite.exists_equiv_fin κ
  let r : ι ⊕ κ → ι ⊕ Fin s := Sum.map id g
  let q := fun p ↦ rename r (MvPolynomial.map (algebraMap ℤ qbar) p)
  obtain ⟨d,D,c,hd,he,hc,hcap⟩ := uniform_caps (ht.image q) e
  let X (i) := (x i : ℂ)
  obtain ⟨K,hK,hbound⟩ := h.branches _ X hx d D s
  refine ⟨K*c, mul_pos hK (zero_lt_one.trans_le hc), fun B hB a ha p hp hne ↦ ?_⟩

  let y (i : Fin s) := (a (g.symm i) : ℂ)
  have hscale : B ≤ c*B := le_mul_of_one_le_left (zero_le_one.trans hB) hc
  obtain ⟨h0,hneg,hq⟩ := hcap B hB
  have box : BoxBound (Sum.elim X y) d D (c*B) K := by
    apply hbound _ (hB.trans hscale)
    intro i
    obtain ⟨ha,hd',hh⟩ := ha (g.symm i)
    obtain ⟨z,hz,hs⟩ := lift_small ha (hd'.trans he) (hh.trans hscale)
    rw [← show (z:ℂ) = y i from hz]
    exact linear_root _ hd h0 hneg hs

  have hv : aeval (Sum.elim X y) (q p) = Complex.ofRealHom (point x a p) := by
    change _ = Complex.ofRealHom (eval₂ _ _ _)
    unfold q
    rw [aeval_def, eval₂_rename, eval₂_map, eval₂_comp_left]
    congr 1
    · funext i
      cases i with
      | inl => rfl
      | inr j => exact congrArg (fun i ↦ (a i : ℂ)) (g.symm_apply_apply j)
  have b := box (q p) (hq _ (mem_image_of_mem _ hp))
  rw [hv, Complex.ofRealHom_eq_coe, Ne, Complex.ofReal_eq_zero, Complex.norm_real,
    neg_mul] at b

  have hn := norm_pos_iff.mpr hne
  rw [abs_le, mul_assoc, Real.le_log_iff_exp_le hn, Real.log_le_iff_le_exp hn]
  exact b hne

private abbrev input (t : ℝ) (x : ι → ℝ) (a : κ → ℝ) :=
  Sum.elim (fun _ : Unit ↦ t) (Sum.elim x a)

open Filter Topology

private lemma boundary_sa [SA.QE]
    (h : HeightResults P) (hx : ∀ i, IsAlgebraic P (x i : ℂ)) (e : ℕ)
    {p : (Unit ⊕ ι ⊕ κ → ℝ) → Prop} (hp : SA ∅ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ (a : κ → ℝ), ParamBound e B a →
      ∀ t ∈ frontier {u | p (input u x a)},
        t ≠ 0 → exp (-C * B) ≤ |t| ∧ |t| ≤ exp (C * B) := by
  let b : Unit ⊕ ι ⊕ κ → Polynomial (MvPolynomial (ι ⊕ κ) ℤ) :=
    Sum.elim (fun _ ↦ Polynomial.X) (fun i ↦ Polynomial.C (X i))
  obtain ⟨tests,hp⟩ := (hp.qf_empty (algebraMap ℤ ℝ)).curve C b
  obtain ⟨K,hK,hcoeff⟩ := test_values h hx e (tests.finite_toSet.biUnion
    (fun f _ ↦ Polynomial.finite_range_coeff f))

  have hlog : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2*K + log 2, by positivity, fun B hB a ha t ht hne ↦ ?_⟩
  rcases hp (point x a) (fun _ ↦ eval₂_C ..) t with hbad | ⟨f,hf,hmap,hroot⟩
  · have eq (u) : (fun i ↦ (b i).eval₂ (point x a) u) = input u x a := by
      funext i
      cases i with
      | inl => exact Polynomial.eval₂_X ..
      | inr => simp [b, point, input]
    simp only [eq] at hbad
    rw [frontier_eq_closure_inter_closure] at ht
    obtain ⟨_, h₁, h₂⟩ := ((mem_closure_iff_frequently.mp ht.1).and_eventually hbad).exists
    obtain ⟨_, h₃, h₄⟩ := ((mem_closure_iff_frequently.mp ht.2).and_eventually hbad).exists
    exact (h₃ (h₄.mp (h₂.mpr h₁))).elim
  · have hn := abs_pos.mpr hne
    rw [neg_mul, ← le_log_iff_exp_le hn, ← log_le_iff_le_exp hn,
      ← abs_le, add_mul, mul_assoc]
    rw [← Polynomial.eval_map] at hroot
    refine (abs_log_norm_root_le (a := K*B) hmap hroot hne (fun i ↦ ?_)).trans
      (add_le_add le_rfl (le_mul_of_one_le_right hlog.le hB))
    rw [Polynomial.coeff_map]
    exact hcoeff B hB a ha _ (mem_biUnion hf (mem_range_self _))

public theorem HeightResults.distance [SA.QE] (h : HeightResults P) :
    DistanceResults P where
  boundary _ _ _ _ x hx e φ :=
    boundary_sa h hx e (formula_sa φ (fun z ↦ z) (fun _ ↦ by sadef))
  distance i k _ _ x hx e φ := by
    let p (z : Unit ⊕ i ⊕ k → ℝ) := ∃ y : i → ℝ,
      φ.Realize (Sum.elim y (Sum.elim (fun j ↦ z (.inr (.inl j))) (fun j ↦ z (.inr (.inr j))))) ∧
      dist (fun j ↦ z (.inr (.inl j))) y < z (.inl ())
    have hp : SA ∅ p := by
      refine SA.ex (SA.and (formula_sa φ _ ?_) ?_)
      · rintro (_ | (_ | _)) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> sadef
      · sadef

    obtain ⟨c,hc,K⟩ := boundary_sa h hx e hp
    refine ⟨c,hc,fun B hB a ha ↦ ?_⟩
    intro s hclosed hxs y hy
    have hs : s.Nonempty := ⟨_,hy⟩
    have hd := (hclosed.notMem_iff_infDist_pos hs).mp hxs
    have hf : Metric.infDist x s ∈ frontier {u | p (input u x a)} := by
      have he : {u | p (input u x a)} = Ioi (Metric.infDist x s) :=
        Set.ext fun _ ↦ (Metric.infDist_lt_iff hs).symm
      rw [he, frontier_Ioi]
      exact mem_singleton _
    have hl := (K B hB a ha _ hf hd.ne').1
    rw [abs_of_pos hd] at hl
    exact hl.trans (Metric.infDist_le_dist_of_mem hy)

public theorem KZDistance.assemblyStep [SA.QE] : KZHeight → KZDistance :=
  HeightResults.distance

end OAI.NumberTheory.Transcendence.MumfordTate.D
