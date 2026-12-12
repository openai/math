module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Plan
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.NoetherNormalization
import OAI.NumberTheory.Transcendence.Shared.AffineDimension
import Mathlib.Order.Filter.Germ.Basic

/-!
# Approximation for a form

We pass to germs along an ultrafilter. A too-good approximation
implies, by applying the subspace property degree by degree, an
impossible scaling inequality on the dimensions of graded pieces
of an auxiliary algebra.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form

open Filter Module

section Growth

open MvPolynomial

variable {k A ι : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι]

lemma finrank_box (d n : ℕ) :
    finrank k (restrictTotalDegree (Fin d) k n) ≤ (n+1)^d := by
  refine (Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree _ _ n)).trans ?_
  unfold restrictDegree
  rw [finrank_eq_nat_card_basis (basisRestrictSupport _ _)]
  rw [← show Nat.card (Fin d → Fin (n+1)) = (n+1)^d by simp [Nat.card_eq_fintype_card]]
  exact Nat.card_le_card_of_injective (fun x i ↦ ⟨x.val i, Nat.lt_succ_of_le (x.property i)⟩)
    fun _ _ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))

lemma growth (g : ι → A) {D : ℕ} (hdim : ringKrullDim A ≤ D) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ U : Submodule k A, Module.Finite k U ∧
      finrank k U ≤ C * (n+1)^D ∧
      ∀ t ≤ n, ∀ w : Fin t → ι, (∏ i, g (w i)) ∈ U := by
  obtain ⟨d,f,hf,hm⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨p,hp⟩ := Ideal.exists_maximal A
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun _ ↦ (f.commutes _).symm
  have : Module.Finite R A := hm
  rw [(AffineDimension.dimension_of_normalization p d f hf
    (Algebra.IsIntegral.isIntegral (R := R))).2] at hdim
  have hd : d ≤ D := by exact_mod_cast hdim
  obtain ⟨r,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := A)
  have gen (x : A) : ∃ c : Fin r → R, ∑ i, c i • v i = x :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (hv.symm ▸ Submodule.mem_top)
  obtain ⟨c,hc⟩ := gen 1
  choose a ha using fun i j ↦ gen (g i * v j)
  obtain ⟨b,hb⟩ := ((Set.finite_range fun i ↦ totalDegree (c i)).union
    (Set.finite_range fun t : ι × Fin r × Fin r ↦ totalDegree (a t.1 t.2.1 t.2.2))).bddAbove
  have repr (t) (w : Fin t → ι) : ∃ e : Fin r → R,
      ∑ i, e i • v i = ∏ i, g (w i) ∧ ∀ i, totalDegree (e i) ≤ b*(t+1) := by
    induction t with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.reduceAdd, mul_one]
      exact ⟨c,hc,fun i ↦ hb (Or.inl ⟨i,rfl⟩)⟩
    | succ t ih =>
      obtain ⟨e,he,hle⟩ := ih (fun i ↦ w i.succ)
      refine ⟨fun i ↦ ∑ j, e j * a (w 0) j i, ?_, fun i ↦ totalDegree_finsetSum_le fun j _ ↦ ?_⟩
      · rw [Fin.prod_univ_succ, ← he]
        dsimp only
        simp_rw [Finset.sum_smul (R := R), mul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.smul_sum, ha, ← mul_smul_comm, ← Finset.mul_sum]
      · rw [Nat.mul_add, mul_one]
        exact totalDegree_mul _ _ |>.trans <| add_le_add (hle _)
          (hb (Or.inr ⟨⟨w 0,j,i⟩,rfl⟩))
  refine ⟨r * (b+1)^d, fun n ↦ ?_⟩
  let U := restrictTotalDegree (Fin d) k (b*(n+1))
  let L : (Fin r → U) →ₗ[k] A := {
    toFun x := ∑ i, ((x i).val : R) • v i
    map_add' x y := by simp [add_smul, Finset.sum_add_distrib, R]
    map_smul' z x := by simp [smul_assoc, Finset.smul_sum, R]
  }
  refine ⟨L.range, inferInstance, L.finrank_range_le.trans ?_, fun t ht w ↦ ?_⟩
  · rw [finrank_pi_fintype, mul_assoc]
    simpa using Nat.mul_le_mul_left r (show finrank k U ≤ (b+1)^d * (n+1)^D from
      (finrank_box _ _).trans (calc
        _ ≤ ((b+1)*(n+1))^d := Nat.pow_le_pow_left (by rw [add_mul]; omega) _
        _ ≤ _ := by rw [mul_pow]; gcongr))
  · obtain ⟨e,he,h⟩ := repr t w
    exact ⟨fun i ↦ ⟨e i,(mem_restrictTotalDegree _ _ _).mpr ((h i).trans (by gcongr))⟩,he⟩

end Growth

/-- A recurrence contradictory to polynomial growth. -/
lemma growth_false (D : ℕ) (q C : ℝ) (F : ℕ → ℝ) (hq : D < q) (hq' : 1 < q)
    (h₁ : 1 ≤ F 1)
    (recurrence : ∀ n : ℕ, (n+q)*F n ≤ n*F (n+1))
    (bd : ∀ n : ℕ, F (n+1) ≤ C * (n+1 : ℝ)^D) : False := by
  have hq0 : 0 < q := by linarith
  have lo (n : ℕ) : (n+q)^q ≤ q^q * F (n+1) := by
    induction n with
    | zero => simpa using le_mul_of_one_le_right (show 0 ≤ q^q by positivity) h₁
    | succ n ih =>
      have ber := one_add_mul_self_le_rpow_one_add
        (show -1 ≤ -1/(n.succ+q) by rw [le_div_iff₀ (by positivity)]; push_cast; linarith) hq'.le
      rw [show 1 + _ = (n.succ:ℝ)/(n.succ+q) from
        show 1 + q*(-1/(n.succ+q)) = _ by field_simp; ring,
        show 1 + -1/(n.succ+q) = (n+q)/(n.succ+q) by field_simp; push_cast; ring,
        Real.div_rpow (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)] at ber
      apply le_of_mul_le_mul_left _ (show 0 < (n.succ:ℝ) by positivity)
      exact ber.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans (by
        rw [mul_assoc, mul_comm (F _), mul_left_comm (n.succ:ℝ)]
        exact mul_le_mul_of_nonneg_left (recurrence _) (by positivity)))
  have ht : Tendsto (fun n : ℕ ↦ (n+1:ℝ) ^ (q-D)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hq)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop (q^q*C))).exists
  refine hn.not_ge ?_
  change (n+1 : ℝ) ^ _ ≤ _
  rw [Real.rpow_sub (by positivity), Real.rpow_natCast, div_le_iff₀ (by positivity), mul_assoc]
  exact (Real.rpow_le_rpow (by positivity) (show (n+1 : ℝ) ≤ n+q by linarith) hq0.le).trans
    ((lo n).trans (by gcongr; exact bd n))

variable {α : Type} {l : Ultrafilter α} {E : IntermediateField ℚ ℂ}

local notation "G(" L ")" => Germ (Ultrafilter.toFilter L) ℂ

noncomputable section

local instance : NoZeroDivisors (G(l)) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := Germ.inductionOn₂ a b fun f g h ↦ by
    have h' : ∀ᶠ i in l.toFilter, f i * g i = 0 :=
      (Germ.coe_eq (f := fun i ↦ f i * g i) (g := fun _ ↦ 0)).mp h
    simp only [mul_eq_zero, Ultrafilter.eventually_or] at h'
    exact h'.imp (fun hf ↦ (Germ.coe_eq (g := fun _ ↦ 0)).mpr hf)
      (fun hg ↦ (Germ.coe_eq (g := fun _ ↦ 0)).mpr hg)

local instance : IsDomain (G(l)) := NoZeroDivisors.to_isDomain _

abbrev germAlg (R : Type) [CommSemiring R] [Algebra R ℂ] : Algebra R (G(l)) :=
  let h (z : R) (x : G(l)) : z • 1 * x = z • x := Germ.inductionOn x fun f ↦
    (Germ.coe_eq (f := fun i ↦ z • 1 * f i) (g := fun i ↦ z • f i)).mpr
      (Eventually.of_forall fun i ↦ by dsimp only; rw [smul_mul_assoc, one_mul])
  Algebra.ofModule' h (fun z x ↦ by rw [mul_comm, h])

local instance : Algebra ℂ (G(l)) := germAlg ℂ
local instance : Algebra ℚ (G(l)) := germAlg ℚ

def toG (L : Ultrafilter α) : (α → ℂ) →ₐ[ℂ] G(L) :=
  { Germ.coeRingHom _ with
    commutes' := fun z ↦
      (Germ.coe_eq (f := fun _ ↦ z) (g := fun _ ↦ z * 1)).mpr (by simp) }

lemma toG_eq {f g} : toG l f = toG l g ↔ ∀ᶠ i in l.toFilter, f i = g i := Germ.coe_eq

/-! An independent basis of integer germs avoids proper rational subspaces. -/

variable {d : Type} [Fintype d]

lemma avoid (x : d → α → ℤ)
    (hx : LinearIndependent ℚ (fun j ↦ toG l (fun i ↦ x j i)))
    {W : Submodule ℚ (d → ℚ)} (hW : W ≠ ⊤) :
    ∀ᶠ i in l.toFilter, (fun j ↦ (x j i : ℚ)) ∉ W := by
  obtain ⟨f, hf, h⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  let b := Pi.basisFun ℚ d
  rw [Ultrafilter.eventually_not]
  intro he
  have dep : ∑ j, f (b j) • toG l (fun i ↦ x j i) = 0 := by
    simp_rw [← map_rat_smul, ← map_sum]
    rw [← map_zero (toG l), toG_eq]
    filter_upwards [he] with i hi
    have hi' : f (fun j ↦ x j i) = 0 := h hi
    rw [← b.sum_repr (fun j ↦ x j i), map_sum] at hi'
    simp only [map_smul, b, Pi.basisFun_repr, smul_eq_mul] at hi'
    simpa [Finset.sum_apply, b, Rat.smul_def, mul_comm] using congrArg (fun z : ℚ ↦ (z:ℂ)) hi'
  exact hf (b.ext (Fintype.linearIndependent_iff.mp hx (fun j ↦ f (b j)) dep))

lemma prod_bound [Nonempty d] (hE : ArchProperty E) (A : Matrix d d ℂ)
    (hA : LinearIndependent ℂ A.row) (ha : ∀ i j, A i j ∈ E)
    (x : d → α → ℤ) (hx : LinearIndependent ℚ (fun j ↦ toG l (fun i ↦ x j i)))
    (H : α → ℝ) (ht : Tendsto H l.toFilter atTop) (a b : ℝ)
    (hi : ∀ᶠ i in l.toFilter,
      (∀ j, ‖x j i‖ ≤ H i ^ a) ∧
      ∏ j, ‖A.mulVec (fun k ↦ x k i) j‖ ≤ H i ^ b) :
    0 ≤ b := by
  by_contra! hb
  have nz : ∀ᶠ i in l.toFilter, (fun j ↦ x j i) ≠ 0 := by
    filter_upwards [avoid x hx (W := ⊥) bot_ne_top] with i h hi
    exact h (by simp [show ∀ j, x j i = 0 from congrFun hi, funext_iff])
  cases subsingleton_or_nontrivial d
  · let := uniqueOfSubsingleton (Classical.ofNonempty : d)
    have hne : A default default ≠ 0 := fun h ↦ hA.ne_zero default
      (funext fun j ↦ (Subsingleton.elim (default : d) j) ▸ h)
    have ev := ((tendsto_rpow_neg_atTop (neg_pos.mpr hb)).comp ht).eventually
      (gt_mem_nhds (norm_pos_iff.mpr hne))
    obtain ⟨i,hx,hb,hi⟩ := (nz.and (ev.and hi)).exists
    simp only [Function.comp_apply, neg_neg] at hb
    apply hb.not_ge
    refine le_trans ?_ hi.2
    simp only [Fintype.prod_unique, Matrix.mulVec, dotProduct, Fintype.sum_unique, norm_mul]
    apply le_mul_of_one_le_right (norm_nonneg _)
    have h : x default i ≠ 0 := fun h ↦ hx (funext fun j ↦ by rw [Unique.eq_default j]; exact h)
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h
  · let c := max a 1
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    have hp : 0 < -b/c := div_pos (neg_pos.mpr hb) hc
    obtain ⟨W, hW, hw⟩ := hE d (Fintype.one_lt_card) A 0 hA (fun p ↦ isEmptyElim p) ha
      (fun p ↦ isEmptyElim p) _ hp
    have av := eventually_all.mpr (fun w : W ↦ avoid x hx (hW w w.property))
    obtain ⟨i,hH,hn,hav,hj,hb⟩ := ((ht.eventually (eventually_ge_atTop 1)).and
      (nz.and (av.and hi))).exists
    apply (show ¬∃ w ∈ W, (fun j ↦ (x j i : ℚ)) ∈ w from
      fun ⟨w,h,hw⟩ ↦ hav ⟨w,h⟩ hw)
    apply hw _ hn
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    refine hb.trans ?_
    have eq : c * -(-b/c) = b := by field_simp
    calc
      H i ^ b = ((H i)^c) ^ (-(-b/c)) := by rw [← Real.rpow_mul (by linarith), eq]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hn)
        ((pi_norm_le_iff_of_nonneg ?_).mpr hj |>.trans ?_) (by linarith)
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_le_rpow_of_exponent_le hH (le_max_left ..)

/-- Product lower bound for a basis over E, if the space
also has an integral-growth basis. -/
lemma basis_bound [Nonempty d] (hE : ArchProperty E) {V : Submodule E (G(l))}
    (B D : Basis d E V) (x : d → α → ℤ) (y : d → α → ℂ)
    (hx : ∀ j, toG l (fun i ↦ x j i) = B j) (hy : ∀ j, toG l (y j) = D j)
    (H : α → ℝ) (ht : Tendsto H l.toFilter atTop) (a b : ℝ)
    (hxa : ∀ᶠ i in l.toFilter, ∀ j, ‖x j i‖ ≤ H i ^ a)
    (hyb : ∀ᶠ i in l.toFilter, ∏ j, ‖y j i‖ ≤ H i ^ b) :
    0 ≤ b := by
  classical
  let A := (algebraMap E ℂ).mapMatrix (B.toMatrix D).transpose
  apply prod_bound hE A _ (fun j k ↦ (B.toMatrix D k j).property) x _ H ht a
  · have eq (j) : ∀ᶠ i in l.toFilter, A.mulVec (fun k ↦ x k i) j = y j i := by
      suffices he : toG l (∑ k, B.toMatrix D k j • (fun i ↦ (x k i : ℂ))) = toG l (y j) by
        filter_upwards [toG_eq.mp he] with i h
        rw [← h, Finset.sum_apply]
        rfl
      rw [hy, map_sum]
      simp_rw [AlgHom.map_smul_of_tower, hx]
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg (Subtype.val (p := (· ∈ V))) (B.sum_toMatrix_smul_self D j)
    filter_upwards [eventually_all.mpr eq, hxa, hyb] with i h hx hy
    simpa [h, hx]
  · exact Matrix.linearIndependent_rows_of_isUnit (IsUnit.map _
      (Matrix.isUnit_transpose _ |>.mpr ⟨⟨B.toMatrix D,D.toMatrix B,
        by rw [Basis.toMatrix_mul_toMatrix]; simp,
        by rw [Basis.toMatrix_mul_toMatrix]; simp⟩,rfl⟩))
  · simp_rw [hx]
    exact (B.linearIndependent.map' V.subtype V.ker_subtype).restrict_scalars <|
      by simp [Function.Injective]

lemma extend_basis {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    {v : ι → V} (hv : LinearIndependent k v) {s : Set V} (hs : Submodule.span k s = ⊤) :
    ∃ (J : Type) (_ : Fintype J) (B : Basis (ι ⊕ J) k V),
      (∀ i, B (.inl i) = v i) ∧ ∀ j, B (.inr j) ∈ s := by
  classical
  have hi := hv.linearIndepOn_id
  have h := Set.subset_union_left (s := Set.range v) (t := s)
  let J := hi.extend h \ Set.range v
  let B := Basis.extendLe hi h (hs.ge.trans
    (Submodule.span_mono Set.subset_union_right))
  let e : ι ⊕ J ≃ _ := (Equiv.sumCongr (Equiv.ofInjective v hv.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumDiffSubset (hi.subset_extend h))
  have := Module.Finite.finite_basis (B.reindex e.symm)
  have : _root_.Finite J := .of_injective Sum.inr (Sum.inr_injective (α := ι))
  refine ⟨J,Fintype.ofFinite _, B.reindex e.symm, ?_, ?_⟩
  · intro i
    simp only [B, Basis.reindex_apply, Basis.coe_extendLe]
    rfl
  · intro j
    simp only [B, Basis.reindex_apply, Basis.coe_extendLe]
    exact (hi.extend_subset h j.property.1).resolve_left j.property.2

/-- The dimension inequality. Here H is already adjusted for
the degree s (so q is dimension plus a small ε). By induction,
we choose a basis at each level of controlled product growth:
multiply the basis by b, then extend by integer germs. -/
lemma recurrence (hE : ArchProperty E)
    (V : ℕ → Submodule E (G(l))) (H : α → ℝ) (ht : Tendsto H l.toFilter atTop)
    (ι : ℕ → Type) [∀ n, Fintype (ι n)] (B : ∀ n, Basis (ι n) E (V n))
    (x : ∀ n, ι n → α → ℤ)
    (hx : ∀ n j, toG l (fun i ↦ x n j i) = B n j)
    (hxb : ∀ n, ∀ᶠ i in l.toFilter, ∀ j, ‖x n j i‖ ≤ H i ^ n)
    (h0 : Nonempty (ι 0))
    (b : α → ℂ) (hb : toG l b ≠ 0)
    (hm : ∀ n, ∀ z ∈ V n, toG l b * z ∈ V (n+1))
    (q : ℝ) (hb' : ∀ᶠ i in l.toFilter, ‖b i‖ ≤ H i ^ (1-q))
    (n : ℕ) :
    q * ∑ t ∈ Finset.range n, (finrank E (V t) : ℝ) ≤ n * finrank E (V n) := by
  have : ∀ t, Module.Finite E (V t) := fun t ↦ .of_basis (B t)
  let F (n : ℕ) := (n:ℝ) * finrank E (V n) -
    q * ∑ t ∈ Finset.range n, (finrank E (V t) : ℝ)
  have step : ∃ (d : Type) (_ : Fintype d) (D : Basis d E (V n)) (y : d → α → ℂ),
      Nonempty d ∧ (∀ j, toG l (y j) = D j) ∧
      ∀ᶠ i in l.toFilter, ∏ j, ‖y j i‖ ≤ H i ^ F n := by
    induction n with
    | zero =>
      refine ⟨ι 0, inferInstance, B 0, fun j i ↦ x 0 j i, h0, hx 0, ?_⟩
      filter_upwards [hxb 0] with i h
      simp [F]
      exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity)
        (fun j _ ↦ by simpa [Int.norm_eq_abs] using h j)
    | succ n ih =>
      obtain ⟨d,_,D,y,hne,hy,hyi⟩ := ih
      let m : V n →ₗ[E] V (n+1) :=
        ((LinearMap.mulLeft E (toG l b)).comp (V n).subtype).codRestrict _ fun z ↦ hm n _ z.property
      have hinj : Function.Injective m := fun _ _ h ↦
        Subtype.ext (mul_left_cancel₀ hb (congrArg Subtype.val h))
      obtain ⟨J,_,D',hl,hr⟩ := extend_basis
        (D.linearIndependent.map' m (LinearMap.ker_eq_bot.mpr hinj)) (B (n+1)).span_eq
      choose u hu using hr
      refine ⟨d ⊕ J, inferInstance, D',
        Sum.elim (fun j ↦ b * y j) (fun j i ↦ x (n+1) (u j) i), by infer_instance, ?_, ?_⟩
      · rintro (j|j)
        · rw [Sum.elim_inl, map_mul, hy, hl]; rfl
        · rw [Sum.elim_inr, hx, hu]
      filter_upwards [ht.eventually (eventually_gt_atTop 0), hb', hyi, hxb (n+1)]
        with i hi hb hy hx
      have eq : F (n+1) = (1-q)*Fintype.card d + F n + (n.succ:ℝ)*Fintype.card J := by
        unfold F
        rw [Finset.sum_range_succ, finrank_eq_card_basis D', finrank_eq_card_basis D,
          Fintype.card_sum]
        push_cast
        ring
      rw [eq, Real.rpow_add hi, Real.rpow_add hi, Real.rpow_mul_natCast hi.le,
        Real.rpow_mul_natCast hi.le, Real.rpow_natCast, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.mul_apply, norm_mul,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [← Finset.card_univ (α := J), ← Finset.prod_const]
      gcongr with j
      simpa [Int.norm_eq_abs] using hx (u j)
  obtain ⟨d,_,D,y,hne,hy,hyi⟩ := step
  let e := (B n).indexEquiv D
  apply sub_nonneg.mp
  refine basis_bound hE ((B n).reindex e) D (fun j ↦ x n (e.symm j)) y
    (fun j ↦ by rw [Basis.reindex_apply,hx]) hy H ht (n:ℝ) (F n) ?_ hyi
  filter_upwards [hxb n] with i h
  intro j
  rw [Real.rpow_natCast]
  apply h

section Tag

open Polynomial

lemma ind_tag {R : Type} [CommRing R] [Algebra ℚ R] {n s : ℕ} (hs : 0 < s)
    (ι : Fin n → Type) [∀ t, Fintype (ι t)] (v : ∀ t, ι t → R)
    (h : ∀ t, LinearIndependent ℚ (v t)) :
    LinearIndependent ℚ (fun i : Sigma ι ↦ monomial (i.1.val * s) (v i.1 i.2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨t,j⟩
  apply Fintype.linearIndependent_iff.mp (h t) (fun i ↦ c ⟨t,i⟩) _ j
  rw [Fintype.sum_sigma] at hc
  replace hc := congrArg (fun p ↦ coeff p (t.val*s)) hc
  simp only [finsetSum_coeff, coeff_smul, coeff_monomial, coeff_zero] at hc
  rw [Finset.sum_eq_single t] at hc
  · simpa using hc
  · intro a _ h
    simp [show a.val*s ≠ t.val*s from fun he ↦ h (Fin.ext (Nat.eq_of_mul_eq_mul_right hs he))]
  · simp

/-- Abstract contradiction for a finite list g of monomial values
(as integral germs), with a nonzero but anomalously small germ b
in their E-span. Set V n to be the E-span of n-fold products,
extracting bases for it. The ℚ-cone algebra A with a formal
variable tagging the degree is used for upper dimension bounds via
`growth`. The recurrence yields a contradictory lower bound.
-/
lemma obstruction (hE : ArchProperty E) (H : α → ℝ) (ht : Tendsto H l.toFilter atTop)
    (g : d → G(l)) (x : d → α → ℤ) (hx : ∀ j, toG l (fun i ↦ x j i) = g j)
    (hxb : ∀ᶠ i in l.toFilter, ∀ j, ‖x j i‖ ≤ H i)
    (A : Subalgebra ℚ (Polynomial (G(l)))) [Algebra.FiniteType ℚ A] {s D : ℕ} (hs : 0 < s)
    (ha : ∀ j, monomial s (g j) ∈ A)
    (hdim : ringKrullDim A ≤ D)
    (b : α → ℂ) (hb : toG l b ≠ 0) (hbg : toG l b ∈ Submodule.span E (Set.range g))
    (q : ℝ) (hq : D < q) (hq' : 1 < q)
    (hb' : ∀ᶠ i in l.toFilter, ‖b i‖ ≤ H i ^ (1-q)) : False := by
  let z (n) (w : Fin n → d) := ∏ i, g (w i)
  choose ι w hi he hl using fun n ↦ exists_linearIndependent' E (z n)
  let fintype (n) : Fintype (ι n) := Fintype.ofInjective _ (hi n)
  let V n := Submodule.span E (Set.range (z n ∘ w n))
  let B (n) : Basis (ι n) E (V n) := Basis.span (hl n)
  have h0 : Nonempty (ι 0) := by
    by_contra! he'
    have h := Submodule.subset_span (R := E) (Set.mem_range_self (f := z 0) Fin.elim0)
    rw [← he] at h
    rw [Set.range_eq_empty, Submodule.span_empty] at h
    simp [z] at h
  let a (j) : A := ⟨_, ha j⟩
  obtain ⟨C,hC⟩ := growth (k := ℚ) a hdim
  apply growth_false D q C (fun n ↦ ∑ t ∈ Finset.range n, (finrank E (V t) : ℝ)) hq hq'
  · simpa [finrank_eq_card_basis (B 0)] using (show 1 ≤ (Fintype.card (ι 0) : ℝ) by
      exact_mod_cast Fintype.card_pos)
  · intro n
    rw [Finset.sum_range_succ, add_mul, mul_add]
    refine add_le_add le_rfl (recurrence hE V H ht ι B
      (fun n j i ↦ ∏ k, x (w n j k) i) ?_ ?_ h0 b hb ?_ q hb' n)
    · intro n j
      unfold B V
      rw [Basis.span_apply]
      simp only [Function.comp_apply, z, ← hx, ← map_prod]
      congr 1
      ext i; simp
    · intro n
      filter_upwards [hxb] with i h j
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ norm_nonneg _)
        (fun k _ ↦ h (w n j k))
    · intro n
      unfold V
      rw [he, he]
      intro y hy
      refine (show Submodule.span E (Set.range g) * Submodule.span E (Set.range (z n)) ≤
        Submodule.span E (Set.range (z (n+1))) from ?_) (Submodule.mul_mem_mul hbg hy)
      rw [Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_,⟨j,rfl⟩,_,⟨w,rfl⟩,rfl⟩
      exact ⟨Fin.cons j w, by simp [z, Fin.prod_univ_succ]⟩
  · intro n
    obtain ⟨U,hfin,hU,hu⟩ := hC n
    let r : (Σ t : Fin (n+1), ι t.val) → U :=
      fun i ↦ ⟨_,hu i.1.val (Nat.lt_succ_iff.mp i.1.isLt) (w _ i.2)⟩
    have hr : LinearIndependent ℚ r := by
      apply LinearIndependent.of_comp (A.val.toLinearMap.comp U.subtype)
      have li := ind_tag hs (fun t : Fin (n+1) ↦ ι t.val)
        (fun t ↦ z t.val ∘ w t.val) (fun t ↦ (hl _).restrict_scalars (by simp [Function.Injective]))
      convert! li using 1
      funext i
      simp [r, a, z, ← C_mul_X_pow_eq_monomial, Finset.prod_mul_distrib, pow_mul']
    simp_rw [fun t ↦ finrank_eq_card_basis (B t)]
    have le := hr.fintype_card_le_finrank.trans hU
    rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun t ↦ Fintype.card (ι t))] at le
    exact_mod_cast le

end Tag

open MvPolynomial

variable {ι : Type}

lemma deg {k : Type} [CommSemiring k] {f : MvPolynomial ι k} {s : ℕ}
    (hf : f.IsHomogeneous s) {j} (hj : j ∈ f.support) : ∑ i ∈ j.support, j i = s :=
  by simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hj)

lemma scaling {R : Type} [CommSemiring R] [Algebra ℚ R] {f : MvPolynomial ι ℚ} {s : ℕ}
    (hf : f.IsHomogeneous s) (x : ι → R) (t : R) :
    aeval (fun i ↦ x i * t) f = aeval x f * t^s := by
  rw [f.as_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [aeval_monomial, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, deg hf hj, mul_assoc]

lemma vanishing {f : MvPolynomial ι ℚ} {s : ℕ} (hf : f.IsHomogeneous s)
    (x : α → ι → ℤ)
    (hx : ∀ i, eval (fun j ↦ (x i j : ℚ)) f = 0) :
    aeval (fun j ↦ Polynomial.C (toG l (fun i ↦ x i j)) * Polynomial.X) f = 0 := by
  let y (j) (i) := (x i j : ℂ)
  have hv : aeval y f = 0 := by
    ext i
    change ((Pi.evalAlgHom ℚ _ i).comp (aeval y)) f = 0
    rw [comp_aeval]
    simpa [Function.comp_def,y, aeval_eq_eval, hx] using
      aeval_algebraMap_apply ℂ (fun j ↦ (x i j : ℚ)) f
  let F := (IsScalarTower.toAlgHom ℚ (G(l)) (Polynomial (G(l)))).comp ((toG l).restrictScalars ℚ)
  have e : aeval (fun i ↦ F (y i)) f = 0 := by
    rw [← comp_aeval, AlgHom.comp_apply, hv, map_zero]
  rw [scaling hf]
  exact mul_eq_zero_of_left e _

variable [Fintype ι]

/-- Use V to impose the bound on the dimension of the cone. -/
lemma excludes (hE : ArchProperty E)
    (V : Set (MvPolynomial ι ℚ)) (D : ℕ)
    (hom : ∀ f ∈ V, ∃ n, f.IsHomogeneous n)
    (hdim : ringKrullDim (MvPolynomial ι ℚ ⧸ (Ideal.span V)) ≤ D)
    (x : α → ι → ℤ) (ht : Tendsto (fun i ↦ ‖x i‖) l.toFilter atTop)
    (hx : ∀ i, ∀ f ∈ V, eval (fun j ↦ (x i j : ℚ)) f = 0)
    (B : MvPolynomial ι E) (s : ℕ) (hs : 0 < s) (hB : B.IsHomogeneous s)
    (q : ℝ) (hq : D < q) (hq' : 1 < q)
    (hb : ∀ i, let b := aeval (fun j ↦ (x i j : ℂ)) B; b ≠ 0 ∧ ‖b‖ ≤ (‖x i‖^s)^(1-q)) :
    False := by
  let z j := toG l (fun i ↦ x i j)
  let F := aeval (R := ℚ) (fun j ↦ Polynomial.C (z j) * Polynomial.X)
  have hk : Ideal.span V ≤ RingHom.ker F.rangeRestrict := by
    rw [Ideal.span_le]
    intro f hf
    obtain ⟨n,hn⟩ := hom f hf
    exact Subtype.ext (vanishing hn x (fun i ↦ hx i f hf))
  have hd : ringKrullDim F.range ≤ D := by
    refine (ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ F.rangeRestrict.toRingHom hk)
      ?_).trans hdim
    intro y
    obtain ⟨p,hp⟩ := F.rangeRestrict_surjective y
    exact ⟨Ideal.Quotient.mk _ p,hp⟩
  have := Algebra.FiniteType.of_surjective _ F.rangeRestrict_surjective
  let g (j : B.support) := ∏ k ∈ j.val.support, z k ^ (j.val k)
  let w (j : B.support) (i) := ∏ k ∈ j.val.support, x i k ^ (j.val k)
  let b (i) := aeval (fun j ↦ (x i j : ℂ)) B
  refine obstruction hE (fun i ↦ ‖x i‖^s) ((tendsto_pow_atTop hs.ne').comp ht) g w
    ?_ ?_ F.range hs ?_ hd b ?_ ?_ q hq hq' (Eventually.of_forall fun i ↦ (hb i).2)
  · intro j
    simp only [g,z, ← map_pow, ← map_prod]
    congr 1; ext i; simp [w]
  · exact Eventually.of_forall fun i j ↦ by
      simp only [w, norm_prod, norm_pow]
      rw [← deg hB j.property, ← Finset.prod_pow_eq_pow_sum]
      gcongr with k; exact norm_le_pi_norm _ _
  · intro j
    refine ⟨monomial j.val 1, ?_⟩
    simp [F, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, deg hB j.property, ← Polynomial.C_mul_X_pow_eq_monomial, g]
  · rw [← map_zero (toG l), Ne, toG_eq]
    exact fun h ↦ let ⟨i,hi⟩ := h.exists; (hb i).1 hi
  · have e : toG l b = aeval z B := by
      let y j i := (x i j : ℂ)
      have he : b = aeval y B := by
        ext i
        change _ = ((Pi.evalAlgHom E _ i).comp (aeval y)) B
        rw [comp_aeval]
        rfl
      rw [he]
      change (((toG l).restrictScalars E).comp (aeval y)) B = _
      rw [comp_aeval]
      rfl
    rw [e]
    conv_rhs => rw [B.as_sum, map_sum]
    refine Submodule.sum_mem _ (fun j hj ↦ ?_)
    rw [aeval_monomial, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hj⟩, rfl⟩)

public theorem assemblyStepForm : FormCore := by
  intro E hE ι _ V ℓ hom hdim B s hs hB ε hε
  dsimp only
  by_contra! bad
  choose x hx hv hn hb using fun n : ℕ ↦ bad (n+1 : ℝ)⁻¹ (by positivity)
  have ht : Tendsto (fun n ↦ ‖x n‖) atTop atTop := by
    have he (y) : ∀ᶠ n in atTop, x n ≠ y := by
      by_cases hy : aeval (fun j ↦ (y j : ℂ)) B = 0
      · exact Eventually.of_forall fun n e ↦ hn n (e.symm ▸ hy)
      have hz : Tendsto (fun n : ℕ ↦ (n+1:ℝ)⁻¹ * ‖y‖^(-(s:ℝ)*ℓ-ε)) atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
          (‖y‖^(-(s:ℝ)*ℓ-ε))
      filter_upwards [hz.eventually (gt_mem_nhds (norm_pos_iff.mpr hy))] with n h e
      subst y
      exact (hb n).not_gt h
    refine tendsto_atTop.2 fun b ↦ ?_
    have hf := (isCompact_closedBall (0 : ι → ℤ) b).finite_of_discrete
    filter_upwards [(eventually_all_finite hf).mpr (fun y _ ↦ he y)] with n h
    exact le_of_not_gt fun h' ↦ h _ (by simpa using h'.le) rfl
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hpos := div_pos hε hs'
  refine excludes hE V (ℓ+1) hom (by simpa using hdim) x
    (ht.mono_left (Ultrafilter.of_le _)) hv B s hs hB
    (ℓ+1+ε/s) (by push_cast; linarith) (by linarith) (fun i ↦ ⟨hn i,(hb i).le.trans ?_⟩)
  rw [← Real.rpow_natCast_mul (norm_nonneg _),
    show (s:ℝ)*(1-(ℓ+1+ε/s)) = -(s:ℝ)*ℓ-ε by field_simp; ring]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))

end

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form
