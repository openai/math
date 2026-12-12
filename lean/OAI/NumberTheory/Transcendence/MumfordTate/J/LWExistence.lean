module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LWDefs
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
import OAI.NumberTheory.Transcendence.MumfordTate.J.LWDirection
import OAI.NumberTheory.Transcendence.MumfordTate.J.LWOsculate
import OAI.NumberTheory.Transcendence.Shared.LinearNormalization
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Existence of a certificate

Starting with Noether normalization over ℚ, shear to arrange good
direction, choose primitive element, invoke the dual Wronskian construction
and specialize from the generic point.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J.LW

open MvPolynomial IntermediateField Set Filter

variable {K F ι : Type} [Field K] [Field F] [Algebra K F] {d : ℕ}

section Monic

def packet {α : Type} (x : Fin d → α) (y : α) : Var d → α
  | some i => x i
  | none => y

open scoped IntermediateField.algebraAdjoinAdjoin

theorem rep_poly {α : Type} {x : α → F} {z : F} (hz : z ∈ Algebra.adjoin K (range x)) :
    ∃ f : MvPolynomial α K, aeval x f = z := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hz
  exact hz

theorem relation (x : Fin d → F) (y : F)
    [IsIntegrallyClosed (Algebra.adjoin K (range x))]
    (hy : IsIntegral (Algebra.adjoin K (range x)) y) :
    ∃ r > 0, (LinearIndependent (adjoin K (range x)) (fun j : Fin r => y ^ j.val)) ∧
      ∃ f : Fin r → Base d K, aeval (packet x y) (relPoly f) = 0 := by
  let P := minpoly (Algebra.adjoin K (range x)) y
  have hm : P.Monic := minpoly.monic hy
  have hp : Polynomial.aeval y P = 0 := minpoly.aeval _ _
  refine ⟨P.natDegree, minpoly.natDegree_pos hy, ?_, ?_⟩
  · have h := linearIndependent_pow (K := adjoin K (range x)) y
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' _ hy, hm.natDegree_map] at h
    exact h
  · choose f hf using fun j : Fin P.natDegree =>
      rep_poly ((Algebra.adjoin K (range x)).neg_mem (P.coeff j).prop)
    refine ⟨f, ?_⟩
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree,
      one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at hp
    simp only [relPoly, map_sub, map_pow, aeval_X, packet, map_sum, map_mul, aeval_rename,
      show packet x y ∘ some = x from rfl, hf, neg_mul, Finset.sum_neg_distrib,
      sub_neg_eq_add]
    exact hp

theorem relation_roots (x : Fin d → K) {r : ℕ} (f : Fin r → Base d K) :
    ∃ s : Finset K, s.card ≤ r ∧
      ∀ y, eval (packet x y) (relPoly f) = 0 → y ∈ s := by
  classical
  let p : Polynomial K := Polynomial.X ^ r - ∑ i, Polynomial.monomial i.val (eval x (f i))
  have hd : p.natDegree ≤ r := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_X_pow ..).le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (Polynomial.natDegree_monomial_le _).trans i.isLt.le))
  have hp : p ≠ 0 := by
    have h : p.coeff r = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.finsetSum_coeff, Finset.sum_eq_zero, sub_zero]
      exact fun i _ => by rw [Polynomial.coeff_monomial, ite_eq_right i.isLt.ne]
    intro he
    rw [he, Polynomial.coeff_zero] at h
    exact zero_ne_one h
  refine ⟨_, (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hd), ?_⟩
  intro y hy
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  simpa [p, Polynomial.eval_finsetSum, relPoly, packet, eval_rename] using! hy

end Monic

section Specialize

/-- We use partial specialization graphs to transfer identities from the
generic point. -/
def Faithful (G : Subalgebra K (F × K)) : Prop :=
  ∀ ⦃x x' : F⦄ ⦃w w' : K⦄, (x,w) ∈ G → (x',w') ∈ G → x = x' → w = w'

theorem poly_mem {G : Subalgebra K (F × K)} {x : ι → F} {w : ι → K}
    (h : ∀ i, (x i, w i) ∈ G) (p : MvPolynomial ι K) :
    (aeval x p, eval w p) ∈ G := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C]
    exact G.algebraMap_mem a
  | add p q hp hq => rw [map_add,map_add]; exact G.add_mem hp hq
  | mul_X p i hp => rw [map_mul,aeval_X,map_mul,eval_X]; exact G.mul_mem hp (h i)

variable [Fintype ι]

def Specializes (Y : Set (ι → K)) (u : ι → F) (w : Var d → F)
    (a : Var d → ι → K) : Prop :=
  ∀ z ∈ Y, ∃ G, Faithful G ∧ (∀ i, (u i, z i) ∈ G) ∧
    (∀ j, (w j, project a z j) ∈ G)

variable {Y : Set (ι → K)} {u : ι → F} {x : Fin d → F} {y : F}
  {a : Var d → ι → K} (hs : Specializes Y u (packet x y) a)
include hs

theorem Specializes.small [IsIntegrallyClosed (Algebra.adjoin K (range x))]
    (hu : ∀ i, IsIntegral (Algebra.adjoin K (range x)) (u i)) :
    ∀ᶠ b in atTop, SmallFibres Y a b := by
  classical
  choose r _ _ f hf using fun i => relation x (u i) (hu i)
  filter_upwards [eventually_ge_atTop (∏ i, r i)] with b hb
  intro v
  choose s hs₁ hs₂ using fun i => relation_roots v (f i)
  have hcard : Fintype.card (Fintype.piFinset s) ≤ Fintype.card (Fin b) := by
    rw [Fintype.card_coe, Fintype.card_piFinset, Fintype.card_fin]
    exact (Finset.prod_le_prod fun i _ => hs₁ i).trans hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Function.extend e Subtype.val (fun _ => 0), ?_⟩
  rintro z hz rfl
  suffices h : z ∈ Fintype.piFinset s from
    ⟨e ⟨z,h⟩, e.injective.extend_apply _ _ ⟨z,h⟩⟩
  obtain ⟨G,hG,h₁,h₂⟩ := hs z hz
  rw [Fintype.mem_piFinset]
  intro i
  apply hs₂
  exact hG (poly_mem (by rintro (_|j); exact h₁ i; exact h₂ (some j)) _) G.zero_mem (hf i)

/-- Build an exceptional locus from the field-generation hypothesis.
We can avoid any prescribed hypersurface too. -/
theorem Specializes.exc [FiniteDimensional (adjoin K (range x)) F]
    (hy : adjoin (adjoin K (range x)) {y} = ⊤)
    (P : Poly d K) (hp : aeval (packet x y) P ≠ 0) :
    ∃ exc : Base d K, exc ≠ 0 ∧ Separates Y a exc ∧
      ∀ z ∈ Y, Good a exc z → eval (project a z) P ≠ 0 := by
  let w := packet x y
  have hclear (v : F) :
      ∃ (q : Base d K) (f : Poly d K), q ≠ 0 ∧ aeval x q * v = aeval w f := by
    have hv : v ∈ adjoin (adjoin K (range x)) {y} := by rw [hy]; trivial
    obtain ⟨p,hp',hp0,hv'⟩ := clear_base (Algebra.adjoin K (range w))
      (by rintro _ ⟨i,rfl⟩; exact Algebra.subset_adjoin ⟨some i,rfl⟩)
      (singleton_subset_iff.mpr (Algebra.subset_adjoin ⟨none,rfl⟩)) hv
    obtain ⟨q,rfl⟩ := rep_poly hp'
    obtain ⟨f,hf⟩ := rep_poly hv'
    exact ⟨q,f,fun h => hp0 (by rw [h,map_zero]),hf.symm⟩
  obtain ⟨p₀,g,h₀,hg⟩ := hclear (aeval w P)⁻¹
  choose p f hne hf using fun i => hclear (u i)
  refine ⟨p₀ * ∏ i, p i, mul_ne_zero h₀ (Finset.prod_ne_zero_iff.mpr fun i _ => hne i), ?_, ?_⟩
  · intro z z' hz hz' hgood he
    rw [Good, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hgood
    funext i
    have heq (z : ι → K) (hz : z ∈ Y) :
        eval (xproj (project a z)) (p i) * z i = eval (project a z) (f i) := by
      obtain ⟨G,hG,h₁,h₂⟩ := hs z hz
      exact hG (G.mul_mem (poly_mem (fun j => h₂ (some j)) _) (h₁ i)) (poly_mem h₂ _) (hf i)
    apply mul_left_cancel₀ (hgood.2 i (Finset.mem_univ i))
    rw [heq z hz, he, heq z' hz']
  · intro z hz hgood
    obtain ⟨G,hG,_,h₂⟩ := hs z hz
    rw [Good, map_mul, mul_ne_zero_iff] at hgood
    have he : eval (xproj (project a z)) p₀ = eval (project a z) g * eval (project a z) P :=
      hG (poly_mem (fun j => h₂ (some j)) _) (G.mul_mem (poly_mem h₂ _) (poly_mem h₂ _))
        (by rw [← hg, mul_assoc, inv_mul_cancel₀ hp, mul_one]; rfl)
    rw [he, mul_ne_zero_iff] at hgood
    exact hgood.1.2

end Specialize

theorem sizing {D r : ℕ} (hD : 0 < D) (hr : 0 < r) :
    ∃ k m e, k*r = m+1 ∧ Sized D r k m e := by
  let k := 200 * r * (r*D + 1) + 202
  have hk : k ≤ k*r := Nat.le_mul_of_pos_right _ hr
  let m := k*r-1
  have h : 200 * r * (k + r*D + 1) + 1 ≤ 201*m := by
    rw [add_assoc k, mul_add (200*r), mul_assoc 200 r k, mul_comm r k]
    omega
  let e := 200*r*(m+(D+2)) + 1
  refine ⟨k,m,e,by omega,hD,hr,by omega,by omega,?_⟩
  unfold slope
  calc
    _ = e * (200*r*(k+r*D+1)) + 200*r*(m+(D+2)) := by ring
    _ ≤ e * (200*r*(k+r*D+1)+1) := by rw [mul_add e, mul_one]; omega
    _ ≤ e * (201*m) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem ratSmall_late (q : ℚ) :
    ∀ᶠ b in atTop, ratSmall b (q : K) := by
  filter_upwards [eventually_ge_atTop q.num.toNat, eventually_ge_atTop (-q.num).toNat,
    eventually_ge_atTop q.den] with b hb₁ hb₂ hb₃
  refine ⟨_,hb₁,_,hb₂,_,hb₃,?_⟩
  rw [Rat.cast_def, ← Int.cast_natCast (R := K) q.num.toNat,
    ← Int.cast_natCast (R := K) (-q.num).toNat,
    ← Int.cast_sub, Int.toNat_sub_toNat_neg]

def Generic (Y : Set (ι → K)) (u : ι → F) : Prop :=
  ∀ z ∈ Y, ∃ G, Faithful G ∧ (∀ i, (u i, z i) ∈ G)

variable {Y : Set (ι → K)} {u : ι → F}

theorem specializes_exists [Fintype ι] [CharZero K] [CharZero F]
    (hY : Generic Y u) (w : Var d → F)
    (hw : ∀ j, w j ∈ Submodule.span ℚ (range u)) :
    ∃ a, Specializes Y u w a ∧ ∀ᶠ b in atTop, ∀ j i, ratSmall b (a j i) := by
  choose q hq using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hw j)
  refine ⟨fun j i => q j i, ?_,
    eventually_all.mpr fun j => eventually_all.mpr fun i => ratSmall_late _⟩
  intro z hz
  obtain ⟨G,hG,h⟩ := hY z hz
  refine ⟨G,hG,h,?_⟩
  intro j
  have hsum := G.sum_mem (t := Finset.univ) fun i _ =>
    G.mul_mem (G.algebraMap_mem (q j i : K)) (h i)
  rw [← hq]
  convert hsum using 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, project, Algebra.smul_def]

/-- The primitive element can be taken rational linear. -/
theorem primitive [CharZero K] [CharZero F] [FiniteDimensional K F]
    (h : adjoin K (range u) = ⊤) :
    ∃ y ∈ Submodule.span ℚ (range u), adjoin K {y} = ⊤ := by
  let V := Submodule.span ℚ (range u)
  let c (y : V) := adjoin K {y.val}
  have : Finite (IntermediateField K F) := finite_intermediate
  obtain ⟨⟨E,y,rfl⟩,hy⟩ := full_colour (rangeFactorization c)
  have hall (v : V) : v.val ∈ c y := by
    have hv : v ∈ Submodule.span ℚ {w | rangeFactorization c w = ⟨c y, ⟨y,rfl⟩⟩} := by
      rw [hy]
      trivial
    induction hv using Submodule.span_induction with
    | mem w hw =>
      rw [← show c w = c y from congrArg Subtype.val hw]
      exact subset_adjoin _ _ rfl
    | zero => exact (c y).zero_mem
    | add a b _ _ ha hb => exact (c y).add_mem ha hb
    | smul q a _ ha =>
      rw [Submodule.coe_smul_of_tower, Algebra.smul_def]
      exact (c y).mul_mem (by
        rw [IsScalarTower.algebraMap_apply ℚ K F]
        exact (c y).algebraMap_mem _) ha
  refine ⟨y,y.property,top_le_iff.mp ?_⟩
  rw [← h, adjoin_le_iff]
  exact fun v hv => hall ⟨v,Submodule.subset_span hv⟩

theorem over_adjoin (s : Set F) (h : adjoin K (range u) = ⊤) :
    adjoin (adjoin K s) (range u) = ⊤ := by
  rw [← restrictScalars_eq_top_iff (K := K), adjoin_adjoin_left, adjoin_union, h, sup_top_eq]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem finite_over [Finite ι] (s : Set F)
    (h : adjoin K (range u) = ⊤)
    (hu : ∀ i, IsIntegral (Algebra.adjoin K s) (u i)) :
    FiniteDimensional (adjoin K s) F := by
  have hf : FiniteDimensional (adjoin K s) (adjoin (adjoin K s) (range u)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact (hu i).tower_top)
  rw [over_adjoin s h] at hf
  exact Module.Finite.equiv topEquiv.toLinearEquiv

theorem integral_span [CharZero K] [CharZero F] (A : Subalgebra K F)
    (hu : ∀ i, IsIntegral A (u i)) {y : F}
    (hy : y ∈ Submodule.span ℚ (range u)) : IsIntegral A y := by
  induction hy using Submodule.span_induction with
  | mem v hv => obtain ⟨i,rfl⟩ := hv; exact hu i
  | zero => exact isIntegral_zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul q _ _ ha =>
    rw [← algebraMap_smul K q]
    exact ha.smul _

variable [Fintype ι]

theorem data_cert {D r k m e b : ℕ} (hs : Sized D r k m e)
    (hd : Data d D r k m e b Y) : ∃ h, Cert d h Y :=
  ⟨D+r+k+m+e+b+threshold D m e b, Or.inr
    ⟨D,by omega,r,by omega,k,by omega,m,by omega,e,by omega,b,by omega,by omega,hs,hd⟩⟩

/-- Assembly when the good direction is the t-direction. -/
theorem aligned [CharZero K] [CharZero F]
    (hY : Generic Y u)
    (hgen : adjoin K (range u) = ⊤)
    (x : Fin d → F)
    (hx : ∀ j, x j ∈ Submodule.span ℚ (range u))
    [IsIntegrallyClosed (Algebra.adjoin K (range x))]
    (hu : ∀ i, IsIntegral (Algebra.adjoin K (range x)) (u i))
    (t : Fin d) (δ : Derivation K F F)
    (hδ : ∀ j, δ (x j) = if j = t then 1 else 0)
    (hconst : ∀ z, δ z = 0 → z ∈ adjoin K (range x)) :
    ∃ h, Cert d h Y := by
  -- Primitive element and projections.
  have := finite_over _ hgen hu
  obtain ⟨y,hy,hprim⟩ := primitive (over_adjoin (range x) hgen)
  let w := packet x y
  have hw : adjoin K (range w) = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := K), adjoin_adjoin_left] at hprim
    exact top_le_iff.mp (hprim.symm.trans_le (adjoin.mono _ _ _ (by
      rintro v (⟨j,rfl⟩|rfl)
      · exact ⟨some j,rfl⟩
      · exact ⟨none,rfl⟩)))
  obtain ⟨a,hs,ha⟩ := specializes_exists hY w (by rintro (_|j); exact hy; exact hx j)

  -- Monic relation and size parameters.
  obtain ⟨r,hr,hi,f,hf⟩ := relation x y (integral_span _ hu hy)
  obtain ⟨D,hD,hfd⟩ : ∃ D > 0, ∀ i, (f i).totalDegree ≤ D :=
    ((eventually_gt_atTop 0).and (eventually_all.mpr fun i =>
      eventually_ge_atTop (f i).totalDegree)).exists
  obtain ⟨k,m,e,hm,hsize⟩ := sizing hD hr

  -- Osculating system at the generic point.
  obtain ⟨dt,dy,c,hdt,hrel,hpair,hlast⟩ :=
    osculate w hw (adjoin K (range x)) t (subset_adjoin _ _ ⟨t,rfl⟩) hi δ hδ hconst hm
  obtain ⟨exc,hne,hsep,hgood⟩ :=
    hs.exc hprim (dt * pairing t dt dy c m) (by rw [map_mul]; exact mul_ne_zero hdt hlast)

  -- The certificate.
  suffices h : ∀ᶠ b in atTop, Data d D r k m e b Y from
    let ⟨_,hb⟩ := h.exists
    data_cert hsize hb
  filter_upwards [ha, hs.small hu, eventually_ge_atTop exc.totalDegree,
    eventually_ge_atTop dt.totalDegree, eventually_ge_atTop dy.totalDegree,
    eventually_all.mpr fun j => eventually_ge_atTop (c j).totalDegree]
      with b hab hsml hexc hdtb hdyb hcb
  refine ⟨a,hab,hsml,exc,hexc,hne,hsep,t,dt,hdtb,dy,hdyb,f,hfd,c,hcb,?_⟩
  intro z hz hg
  obtain ⟨G,hG,_,hz'⟩ := hs z hz
  have hn := hgood z hz hg
  rw [map_mul, mul_ne_zero_iff] at hn
  exact ⟨hn.1, fun i _ => hG (poly_mem hz' _) G.zero_mem (hrel _ hf i),
    fun i hi => hG (poly_mem hz' _) G.zero_mem (hpair i hi), hn.2⟩

theorem normalized [CharZero K] [CharZero F] [IsAlgClosed K]
    (hY : Generic Y u) (hgen : adjoin K (range u) = ⊤)
    (x : Fin d → F) (hi : AlgebraicIndependent K x)
    (hx : ∀ j, x j ∈ Submodule.span ℚ (range u))
    (hu : ∀ i, IsIntegral (Algebra.adjoin K (range x)) (u i))
    (t : Fin d) :
    ∃ h, Cert d h Y := by
  have := finite_over _ hgen hu
  obtain ⟨v,δ,ht,hδ,hconst⟩ := good_direction t hi

  -- Shear rationally to align the good direction.
  let q (j : Fin d) := if j = t then 0 else v j
  let b (j : Fin d) := algebraMap ℚ K (q j)
  let w (j : Fin d) := x j - b j • x t
  have hwt : w t = x t := by simp [w,b,q]
  have hadj : Algebra.adjoin K (range w) = Algebra.adjoin K (range x) := by
    apply le_antisymm <;> apply Algebra.adjoin_le <;> rintro _ ⟨j,rfl⟩
    · exact (Algebra.adjoin K (range x)).sub_mem (Algebra.subset_adjoin ⟨j,rfl⟩)
        ((Algebra.adjoin K (range x)).smul_mem (Algebra.subset_adjoin ⟨t,rfl⟩) _)
    · rw [← sub_add_cancel (x j) (b j • x t)]
      exact (Algebra.adjoin K (range w)).add_mem (Algebra.subset_adjoin ⟨j,rfl⟩)
        ((Algebra.adjoin K (range w)).smul_mem (Algebra.subset_adjoin ⟨t,hwt⟩) _)

  have : IsIntegrallyClosed (Algebra.adjoin K (range w)) := by
    rw [hadj]
    exact IsIntegrallyClosed.of_equiv hi.aevalEquiv.toRingEquiv
  refine aligned hY hgen w ?_ (by rw [hadj]; exact hu) t δ ?_ ?_
  · intro j
    unfold w b
    rw [algebraMap_smul]
    exact Submodule.sub_mem _ (hx j) (Submodule.smul_mem _ _ (hx t))
  · intro j
    unfold w b
    rw [map_sub, Derivation.map_smul, hδ, hδ, ht, Rat.cast_one, algebraMap_smul]
    by_cases he : j = t
    · simp [q,he,ht]
    · simp [q,he]
  · have h : adjoin K (range x) ≤ adjoin K (range w) := by
      apply adjoin_le_iff.mpr
      intro z hz
      apply algebra_adjoin_le_adjoin
      rw [hadj]
      exact Algebra.subset_adjoin hz
    exact fun z hz => h (hconst z hz)

omit [Fintype ι] in
theorem span_image_rat {A : Type} [CommRing A] [Algebra K A] [Algebra ℚ A]
    [CharZero K] [CharZero F] (f : A →ₐ[K] F)
    {g : ι → A} {x} (hx : x ∈ Submodule.span ℚ (range g)) :
    f x ∈ Submodule.span ℚ (range (f ∘ g)) := by
  let l := f.toLinearMap.restrictScalars ℚ
  change _ ∈ Submodule.span ℚ (range (l ∘ g))
  rw [range_comp, ← Submodule.map_span]
  exact ⟨_,hx,rfl⟩

theorem of_domain {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
    [CharZero K] [IsAlgClosed K]
    (g : ι → A) (hgen : Algebra.adjoin K (range g) = ⊤)
    (hY : ∀ z ∈ Y, ∃ e : A →ₐ[K] K, ∀ i, e (g i) = z i)
    (hd : (Algebra.trdeg K A).toNat = d) (hd' : 0 < d) :
    ∃ h, Cert d h Y := by
  -- Rational Noether normalization.
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ K)
  let p := (Fintype.equivFin ι).symm
  have he : range (g ∘ p) = range g := by
    rw [range_comp, p.surjective.range_eq, image_univ]
  obtain ⟨r,_,x,hx,hi,hint⟩ := Shared.LinearNormalization.normalize_over_base
    (K := ℚ) (E := K) (g ∘ p) (by
      intro a
      rw [he,hgen]
      exact isIntegral_algebraMap (x := (⟨a,trivial⟩ : (⊤ : Subalgebra K A))))
  rw [he] at hx
  change AlgebraicIndependent K x at hi
  have hb := hi.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun a => (hint a).isAlgebraic⟩
  rw [← hb.cardinalMk_eq_trdeg] at hd
  have hr : r = d := by simpa using hd
  subst r

  -- Pass to the fraction field.
  let f := IsScalarTower.toAlgHom K A (FractionRing A)
  have hf : Function.Injective f := IsFractionRing.injective A _
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  refine normalized (u := f ∘ g) ?_ ?_ (f ∘ x) (hi.map' hf) ?_ ?_ ⟨0,hd'⟩
  · intro z hz
    obtain ⟨e,he⟩ := hY z hz
    refine ⟨(f.prod e).range, ?_, fun i => ⟨g i, Prod.ext rfl (he i)⟩⟩
    rintro v v' w w' ⟨a,ha⟩ ⟨b,hb⟩ h
    change (f a,e a) = _ at ha
    change (f b,e b) = _ at hb
    cases ha
    cases hb
    rw [hf h]
  · have hall (a : A) : f a ∈ adjoin K (range (f ∘ g)) := by
      apply algebra_adjoin_le_adjoin
      rw [range_comp, Algebra.adjoin_image, hgen]
      exact ⟨a,trivial,rfl⟩
    apply top_le_iff.mp
    intro z _
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A z
    exact div_mem (hall a) (hall b)
  · exact fun j => span_image_rat f (hx j)
  · intro i
    rw [range_comp, Algebra.adjoin_image]
    exact IsIntegral.map_of_comp_eq (f.subalgebraMap _).toRingHom f.toRingHom rfl
      (hint (g i))

open Groups

/-- Every irreducible set of dimension d admits the LW certificate at some
height. No effectiveness is claimed here; the certificates themselves are
effectively first-order. -/
public theorem cert_exists {Y : Set (ι → ℂ)}
    (hirr : ZIrreducible Y) (hd : zdim Y = d) :
    ∃ h, Cert d h Y := by
  rcases d.eq_zero_or_pos with rfl|hd'
  · refine ⟨0, Or.inl ?_⟩
    intro z w hz hw
    rw [← hirr.eq_of_zdim_le zClosed_singleton (singleton_nonempty w)
      (singleton_subset_iff.mpr hw) (hd.le.trans (Nat.zero_le _))] at hz
    exact hz
  have := hirr.isDomain
  let g (i : ι) : coords Y := ⟨fun z => z.val i, (regular_subtype_val.apply i).mem_coords⟩
  exact of_domain g (zInducing_coord_iff.mp zInducing_subtype_val)
    (fun z hz => ⟨point ⟨z,hz⟩, fun _ => rfl⟩) hd hd'

end OAI.NumberTheory.Transcendence.MumfordTate.J.LW
