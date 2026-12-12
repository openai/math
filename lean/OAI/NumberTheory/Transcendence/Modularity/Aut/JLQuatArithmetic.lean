module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatDefinite
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatBinary

/-!
# Arithmetic of definite quaternion algebras

* existence
* recognition for a single ramified finite prime
* characteristic data; embedding
* uniform lattice theorem
* `Definite.Theory`

The uniform lattice theorem uses only qualitative compactness. For `g`
in the finite adelic group, consider the rational `x` in D with `x*g`
integral everywhere. There is a nonzero such with minimal reduced
norm; after translating we can assume 1 is minimal. In this normalization
the set of `x` belongs to a fixed finite family. And this set determines
`g` modulo a fixed compact open, proving cocompactness. Discreteness
is simpler.

Part of JL for Modularity.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.Transcendence.Modularity

open CH (M2)

namespace QA

variable (q : Nat.Primes)

/-- Integral matrices. -/
def integers : Subring (M2 ℚ_[q]) :=
  (PadicInt.Coe.ringHom (p := q)).mapMatrix.range

variable {q}

theorem mem_integers {x : M2 ℚ_[q]} :
    x ∈ integers q ↔ ∀ i j, ‖x i j‖ ≤ 1 := by
  refine ⟨?_, fun h => ⟨Matrix.of fun i j => ⟨_, h i j⟩, rfl⟩⟩
  rintro ⟨z,rfl⟩ i j
  exact (z i j).property

theorem smul_integers {x : M2 ℚ_[q]} {c : ℚ_[q]}
    (hc : ‖c‖ ≤ 1) (hx : x ∈ integers q) : c • x ∈ integers q := by
  rw [mem_integers] at *
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hx i j)

theorem det_integers {x : M2 ℚ_[q]} (hx : x ∈ integers q) : ‖x.det‖ ≤ 1 := by
  obtain ⟨z,rfl⟩ := hx
  rw [← RingHom.map_det]
  exact z.det.property

end QA

/-! ## Integral splittings -/

namespace QA

section

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {a b : K}

open IsUltrametricDist

/-- Binary norm, integral solution. If z = x+y√a will not do,
multiply it by the norm-one element (zbar+1)/(z+1). -/
theorem Split.integral (h : Split a b) (h₂ : ‖(2:K)‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ ≤ 1) :
    ∃ x y : K, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ x^2 - a*y^2 = b := by
  suffices ∃ x y : K, ‖x‖ ≤ 1 ∧ x^2 - a*y^2 = b by
    obtain ⟨x,y,hx,e⟩ := this
    have hy : ‖y‖^2 ≤ 1 := by
      rw [← one_mul (‖y‖^2), ← ha, ← norm_pow, ← norm_mul,
        show a*y^2 = x^2-b by rw [← e]; ring]
      rw [ha, sub_eq_add_neg]
      exact (norm_add_le_max ..).trans (max_le
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) (by rwa [norm_neg]))
    exact ⟨x,y,hx, by nlinarith, e⟩
  obtain ⟨x,y,e⟩ := h
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact ⟨x,y,hx,e⟩
  let d := 2*x + (b+1)
  have hs : ‖b+1‖ ≤ 1 := (norm_add_le_max ..).trans (max_le hb (by simp))
  have hm : ‖2*x‖ = ‖x‖ := by rw [norm_mul,h₂,one_mul]
  have hl : ‖b+1‖ < ‖2*x‖ := hm.symm ▸ hs.trans_lt hx
  have hd : ‖d‖ = ‖x‖ := by
    unfold d
    rw [norm_add_eq_max_of_norm_ne_norm hl.ne', max_eq_left hl.le, hm]
  have hd0 : d ≠ 0 := norm_pos_iff.mp (by rw [hd]; exact zero_lt_one.trans hx)
  refine ⟨((b+1)*x + 2*b)/d, ((1-b)*y)/d, ?_, ?_⟩
  · rw [norm_div, hd, div_le_one (zero_lt_one.trans hx)]
    refine (norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hs
    · rw [norm_mul, h₂, one_mul]
      exact hb.trans hx.le
  · field_simp
    unfold d
    linear_combination (1-b)^2 * e

end

variable {q : Nat.Primes} {a b : ℚ}

theorem hom_split_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty (ℍ[ℚ,a,b] →ₐ[ℚ] M2 ℚ_[q]) ↔
    Split (algebraMap ℚ ℚ_[q] a) (algebraMap ℚ ℚ_[q] b) := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨e,_⟩ := extend_equiv (CH.matrix _) ha hb f
    rw [split_matrix_iff ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb)]
    exact ⟨e⟩
  · intro h
    obtain ⟨f⟩ := h.nonempty_hom
    exact ⟨(f.restrictScalars ℚ).comp (baseMap _)⟩

theorem integral_split
    (h : Split (algebraMap ℚ ℚ_[q] a) (algebraMap ℚ ℚ_[q] b))
    (h₂ : ‖(2:ℚ_[q])‖ = 1) (ha : ‖(a:ℚ_[q])‖ = 1) (hb : ‖(b:ℚ_[q])‖ ≤ 1) :
    ∃ f : ℍ[ℚ,a,b] →ₐ[ℚ] M2 ℚ_[q],
      f (i a b) ∈ integers q ∧ f (j a b) ∈ integers q := by
  obtain ⟨x,y,hx,hy,e⟩ := h.integral h₂ ha hb
  refine ⟨((matrixFrame e).liftHom.restrictScalars ℚ).comp (baseMap _), ?_⟩
  simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
    baseMap_i,baseMap_j,lift_i,lift_j,mem_integers]
  constructor <;> intro u v <;> fin_cases u <;> fin_cases v <;>
    simp [matrixFrame,frame,ha,hx,hy]

theorem integral_family (ha : a ≠ 0) (hb : b ≠ 0) (S : Finset Nat.Primes)
    (split : ∀ q ∉ S, Split (a : ℚ_[q]) (b : ℚ_[q])) :
    ∃ f : (q : Nat.Primes) → q ∉ S → (ℍ[ℚ,a,b] →ₐ[ℚ] M2 ℚ_[q]),
      ∀ x, ∀ᶠ q in cofinite, ∀ h, f q h x ∈ integers q := by
  let P (q : Nat.Primes) := ‖(2:ℚ_[q])‖ = 1 ∧ ‖(a:ℚ_[q])‖ = 1 ∧ ‖(b:ℚ_[q])‖ ≤ 1
  have good : ∀ᶠ q in cofinite, P q := by
    have h₂ := GLq.eventually_eq (by norm_num : (2:ℚ) ≠ 0)
    push_cast at h₂
    exact h₂.and ((GLq.eventually_eq ha).and (GLq.eventually_le b))
  have chooseF (q) (h : q ∉ S) :
      ∃ f : ℍ[ℚ,a,b] →ₐ[ℚ] M2 ℚ_[q],
        P q → f (i a b) ∈ integers q ∧ f (j a b) ∈ integers q := by
    have := (hom_split_iff ha hb).mpr (split q h)
    by_cases hp : P q
    · obtain ⟨f,hf⟩ := integral_split (split q h) hp.1 hp.2.1 hp.2.2
      exact ⟨f,fun _ => hf⟩
    · exact ⟨this.some, fun hp' => (hp hp').elim⟩
  choose f hf using chooseF
  refine ⟨f, fun x => ?_⟩
  filter_upwards [good, GLq.eventually_le x.re, GLq.eventually_le x.imI,
    GLq.eventually_le x.imJ, GLq.eventually_le x.imK] with q h hr hi hj hk hq
  obtain ⟨hi',hj'⟩ := hf q hq h
  have scale (c : ℚ) (hc : ‖(c:ℚ_[q])‖ ≤ 1) {z} (hz : z ∈ integers q) :
      c • z ∈ integers q := by
    rw [← algebraMap_smul ℚ_[q]]
    exact smul_integers hc hz
  rw [← decomp x]
  simp only [map_add, map_smul, map_mul, map_one]
  exact add_mem (add_mem (add_mem
    (scale _ hr (one_mem _)) (scale _ hi hi')) (scale _ hj hj'))
    (scale _ hk (mul_mem hi' hj'))

end QA

/-! ## Construction -/

namespace Definite

variable {S : Finset Nat.Primes}

section

variable [QA.HilbertTheory] {a b : ℚ}

private theorem ramify (ha : a < 0) (q : Nat.Primes)
    (h : ¬ QA.Split (a : ℚ_[q]) (b : ℚ_[q])) :
    Nonempty (ℍ[ℚ,a,b] →ₐ[ℚ] Dq.Alg q) := by
  have ha' : algebraMap ℚ ℚ_[q] a ≠ 0 := (map_ne_zero _).mpr ha.ne
  change ¬ QA.Split (algebraMap ℚ ℚ_[q] a) (algebraMap ℚ ℚ_[q] b) at h
  obtain ⟨e⟩ := (QA.RatCase.padic q).nonsplit ha' (Dq.d_ne_zero q) h (Dq.not_split q)
  exact ⟨(e.toAlgHom.restrictScalars ℚ).comp (QA.baseMap _)⟩

private def build (ha : a < 0) (hb : b < 0)
    (hr : ∀ q ∈ S, ¬ QA.Split (a : ℚ_[q]) (b : ℚ_[q]))
    (s : (q : Nat.Primes) → q ∉ S → (ℍ[ℚ,a,b] →ₐ[ℚ] M2 ℚ_[q]))
    (hint : ∀ x, ∀ᶠ q in cofinite, ∀ h, s q h x ∈ QA.integers q) :
    Definite S where
  a := a
  b := b
  a_neg := ha
  b_neg := hb
  split := s
  ram q h := (ramify ha q (hr q h)).some
  split_det q h x := congrArg Prod.snd (QA.cp_extend (CH.matrix _) ha.ne hb.ne (s q h) x)
  ram_nrd q h x := congrArg Prod.snd (QA.cp_extend (Dq.ch q) ha.ne hb.ne _ x)
  split_dense q h :=
    QA.dense_extend (CH.matrix _) ha.ne hb.ne (Padic.denseRange_ratCast _) _
  ram_dense q h :=
    QA.dense_extend (Dq.ch q) ha.ne hb.ne (Padic.denseRange_ratCast _) _
  eventually_int x := by
    filter_upwards [hint x] with q hq h using QA.mem_integers.mp (hq h)

theorem nonempty (h : Odd S.card) : Nonempty (Definite S) := by
  classical
  let a : ℚ := -(∏ q ∈ S, (GLq.prime q).val)
  have ha : a < 0 :=
    neg_neg_of_pos (Finset.prod_pos (fun q _ => by
      rw [GLq.prime_val]
      exact_mod_cast q.prop.pos))
  have hs (q) (hq : q ∈ S) : ¬ IsSquare (a : ℚ_[q]) := by
    have hm : ‖(a : ℚ_[q])‖ = (q : ℝ)^(-1 : ℤ) := by
      simp only [a, Rat.cast_neg, Rat.cast_prod, norm_neg, norm_prod, GLq.norm_cast_prime]
      simp [hq,GLq.r_def]
    have hl : (1:ℝ) < q := by exact_mod_cast q.prop.one_lt
    rintro ⟨x,hx⟩
    have hn : x ≠ 0 := by rintro rfl; simp [ha.ne] at hx
    rw [hx, norm_mul, Padic.norm_eq_zpow_neg_valuation hn, ← zpow_add₀ (by linarith),
      (zpow_right_strictMono₀ hl).injective.eq_iff] at hm
    omega
  obtain ⟨b,hb,hs⟩ := QA.RatCase.ramify ha S h hs
  obtain ⟨s,hint⟩ := QA.integral_family ha.ne hb.ne S (fun q => (hs q).mpr)
  exact ⟨build ha hb (fun q hq e => (hs q).mp e hq) s hint⟩

end

/-! ## Recognition -/

section

variable (E : Type*) [Ring E] [Algebra ℚ E]

/-- From one splitting with rational positive definite determinant,
recover quadratic CH and hence a quaternion presentation. -/
theorem presentation (d : E → ℚ) (p : Nat.Primes)
    (s : E →ₐ[ℚ] M2 ℚ_[p])
    (hn : ∃ x y : E, x*y ≠ y*x)
    (hp : ∀ x, x ≠ 0 → 0 < d x)
    (hd : ∀ x, (s x).det = d x) :
    ∃ a b : ℚ, a < 0 ∧ b < 0 ∧
    ∃ e : E ≃ₐ[ℚ] ℍ[ℚ,a,b], ∀ x, QA.nrd (e x) = d x := by
  have hi : Function.Injective s := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hn
    simpa [hx,(hp x hn).ne'] using (hd x).symm
  obtain ⟨P,hP⟩ := (CH.matrix ℚ_[p]).descent s hi d hd
  have pos (x) (hx : x ≠ 0) : 0 < P.det x := hP x ▸ hp x hx
  have an : P.Aniso := fun x h => by_contra fun hx => (pos x hx).ne' h
  obtain ⟨x,y,h⟩ := hn
  have : Nontrivial E := ⟨_,_,h⟩
  obtain ⟨hx,z,hz,e,_⟩ := QA.presentation P an h
  refine ⟨_,_, P.disc_neg_of_pos pos hx, neg_neg_of_pos (pos z hz), e.symm, fun x => ?_⟩
  rw [← hP]
  exact congrArg Prod.snd (P.cp_equiv (QA.ch ..) e.symm x)

theorem recognize [QA.HilbertTheory] (q : Nat.Primes)
    (deg : E → ℚ)
    (s : (p : Nat.Primes) → p ≠ q → (E →ₐ[ℚ] M2 ℚ_[p]))
    (noncomm : ∃ x y : E, x*y ≠ y*x)
    (pos : ∀ x : E, x ≠ 0 → 0 < deg x)
    (det : ∀ p h x, (s p h x).det = deg x)
    (int : ∀ x, ∀ᶠ p in cofinite, ∀ h i j, ‖s p h x i j‖ ≤ 1) :
    ∃ (D : Definite {q}) (e : E ≃ₐ[ℚ] D.A),
      (∀ x, QA.nrd (e x) = deg x) ∧
      ∀ p (h : p ≠ q) x, D.split p (by simpa using h) (e x) = s p h x := by
  obtain ⟨p,hp⟩ := exists_ne q
  obtain ⟨a,b,ha,hb,e,he⟩ := presentation E deg p (s p hp) noncomm pos (det p hp)
  let S : Finset Nat.Primes := {q}
  let t (p) (h : p ∉ S) := (s p (by simpa [S] using h)).comp e.symm.toAlgHom
  have hr : ∀ p ∈ S, ¬ QA.Split (a : ℚ_[p]) (b : ℚ_[p]) := by
    obtain ⟨r,hr⟩ := QA.RatCase.obstruction ha hb
    have : r ∈ S := by
      by_contra h
      exact hr ((QA.hom_split_iff ha.ne hb.ne).mp ⟨t r h⟩)
    intro p hp
    simp [S] at hp this
    rwa [hp.trans this.symm]
  have hint (x) : ∀ᶠ p in cofinite, ∀ h, t p h x ∈ QA.integers p := by
    filter_upwards [int (e.symm x)] with p hp h using QA.mem_integers.mpr (hp _)
  exact ⟨build ha hb hr t hint, e, he, fun p h x =>
    congrArg (s p h) (e.symm_apply_apply x)⟩

end

/-! ## Characteristic data -/

variable (D : Definite S)

abbrev ch : CH ℚ D.A := QA.ch ..

theorem det_pos (x) (hx : x ≠ 0) : 0 < D.ch.det x :=
  QA.nrd_pos D.a_neg D.b_neg hx

theorem aniso : D.ch.Aniso := fun _ hx =>
  by_contra fun hn => (D.det_pos _ hn).ne' hx

theorem conjugacy : D.ch.Conjugacy :=
  D.aniso.conjugacy (QA.noncomm D.a_neg.ne D.b_neg.ne)

theorem split_cp (q : Nat.Primes) (h x) :
    (CH.matrix ℚ_[q]).cp (D.split q h x) =
      (D.ch.cp x).map (algebraMap ℚ ℚ_[q]) (algebraMap ℚ ℚ_[q]) :=
  QA.cp_extend _ D.a_neg.ne D.b_neg.ne _ _

theorem ram_cp (q h x) :
    (Dq.ch q).cp (D.ram q h x) =
      (D.ch.cp x).map (algebraMap ℚ ℚ_[q]) (algebraMap ℚ ℚ_[q]) :=
  QA.cp_extend _ D.a_neg.ne D.b_neg.ne _ _

theorem represents [QA.HilbertTheory] (p : ℚ × ℚ) (h : CH.disc p < 0)
    (hr : ∀ q ∈ S, ¬ IsSquare ((CH.disc p : ℚ) : ℚ_[q])) :
    ∃ d : D.Aˣ, D.ch.cp d = p := by
  have hs : ¬ IsSquare (CH.disc p) := fun hsq => h.not_ge hsq.nonneg
  obtain ⟨y,hy⟩ := D.ch.cp_from_sq p hs
    (QA.RatCase.represents D.a_neg D.b_neg h (fun q hn => hr q (by
      by_contra hq
      exact hn ((QA.hom_split_iff D.a_neg.ne D.b_neg.ne).mp ⟨D.split q hq⟩))))
  have hu : IsUnit y := by
    rw [D.ch.isUnit_iff, isUnit_iff_ne_zero]
    exact (congrArg Prod.snd hy).trans_ne (CH.pos_of_disc_neg h).ne'
  exact ⟨hu.unit, hy⟩

end Definite

/-! ## Finiteness of normalized lattices

In a rational vector space there are only finitely many additive subgroups
containing given generators and meeting a given neighborhood of 0
trivially. For the proof here, a finite cover modulo generators tells
us such a subgroup up to a small error. Additivity and discreteness
then force the error to vanish.
-/

namespace Definite

section Geometry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ V] {r : ℝ}

private theorem rigidity {G H : AddSubgroup V} (hr : 0 < r)
    (gap : ∀ x ∈ H, ‖x‖ < 3*r → x = 0)
    (near : ∀ x ∈ G, ∃ y ∈ H, ‖x - y‖ < r) :
    G ≤ H := by
  intro x hx
  obtain ⟨y,hy,h⟩ := near x hx
  suffices x = y by rwa [this]
  have small (n : ℕ) : ‖n • (x - y)‖ < r := by
    induction n with
    | zero => simpa
    | succ n ih =>
      obtain ⟨z,hz,e⟩ := near _ (G.nsmul_mem hx (n+1))
      have he : z = (n+1) • y := by
        refine sub_eq_zero.mp (gap _ (H.sub_mem hz (H.nsmul_mem hy _)) ?_)
        rw [show z - _ = (n+1) • (x-y) - ((n+1) • x - z) by rw [smul_sub]; abel]
        refine (norm_sub_le ..).trans_lt ?_
        conv_lhs => lhs; rw [succ_nsmul]
        linarith [norm_add_le (n • (x-y)) (x-y)]
      rwa [smul_sub, ← he]
  by_contra hne
  obtain ⟨n,hn⟩ := exists_nat_gt (r / ‖x-y‖)
  rw [div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))] at hn
  specialize small n
  rw [← Nat.cast_smul_eq_nsmul ℚ, norm_smul, show ‖(n : ℚ)‖ = (n:ℝ) by change |((n : ℚ) : ℝ)| = _; simp] at small
  exact small.not_gt hn

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
  [FiniteDimensional ℚ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℚ E]

theorem finite_supergroups (L : AddSubgroup E) (U : Set E) (hU : U ∈ 𝓝 0)
    (full : ∀ x : E, ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ L) :
    {G : AddSubgroup E | L ≤ G ∧ ∀ x ∈ G, x ∈ U → x = 0}.Finite := by
  classical
  let I := Fin (Module.finrank ℚ E)
  let v : Module.Basis I ℚ E := Module.finBasis ℚ E
  choose n h0 hn using fun i => full (v i)
  let b := v.unitsSMul fun i => Units.mk0 (n i : ℚ) (Nat.cast_ne_zero.mpr (h0 i))
  have hb (i) : b i ∈ L := by simpa [b,Module.Basis.unitsSMul_apply,Units.smul_def, Nat.cast_smul_eq_nsmul] using hn i
  let f := b.equivFun.symm
  have hc : Continuous f := IsModuleTopology.continuous_of_linearMap f.toLinearMap
  obtain ⟨ε,he,hgap⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds
    (show U ∈ 𝓝 (f 0) by rwa [map_zero]))
  obtain ⟨T,hT,hcov⟩ := Metric.totallyBounded_iff.mp (isCompact_Icc
    (a := 0) (b := (1 : I → ℝ))).totallyBounded (ε/6) (by positivity)
  let cast (x : I → ℚ) := fun i => (x i : ℝ)
  have isom (x y) : dist (cast x) (cast y) = dist x y := by
    rfl
  let data (G : AddSubgroup E) : Set T :=
    {t | ∃ x, f x ∈ G ∧ dist (cast x) t.val < ε/6}
  let Good (G : AddSubgroup E) := L ≤ G ∧ ∀ x ∈ G, x ∈ U → x = 0
  have inj {G H} (g : Good G) (h : Good H) (eq : data G = data H) : G ≤ H := by
    suffices G.comap f.toAddMonoidHom ≤ H.comap f.toAddMonoidHom by
      intro x hx
      obtain ⟨x,rfl⟩ := f.surjective x
      exact @this x hx
    apply rigidity (r := ε/3) (by positivity)
    · intro x hx hnorm
      apply f.injective
      rw [map_zero]
      exact h.2 _ hx (hgap (by rw [Metric.mem_ball, dist_zero_right]; linarith))
    intro x hx
    let z i := (⌊x i⌋ : ℚ)
    have hz : f z ∈ L := by
      rw [show f z = _ from b.equivFun_symm_apply z]
      refine sum_mem fun i _ => ?_
      dsimp [z]
      rw [Int.cast_smul_eq_zsmul]
      exact L.zsmul_mem (hb i) _
    have hc' : cast (x-z) ∈ Set.Icc 0 1 := by
      constructor <;> intro i
      · change 0 ≤ ((Int.fract (x i) : ℚ) : ℝ)
        exact_mod_cast Int.fract_nonneg _
      · change ((Int.fract (x i) : ℚ) : ℝ) ≤ 1
        exact_mod_cast (Int.fract_lt_one _).le
    obtain ⟨t,ht,hd⟩ := Set.mem_iUnion₂.mp (hcov hc')
    have : ⟨t,ht⟩ ∈ data H := eq ▸
      (show ⟨t,ht⟩ ∈ data G from ⟨_, by rw [map_sub]; exact G.sub_mem hx (g.1 hz), hd⟩)
    obtain ⟨y,hy,hdy⟩ := this
    refine ⟨z+y, ?_, ?_⟩
    · change f _ ∈ H
      rw [map_add]
      exact H.add_mem (h.1 hz) hy
    · rw [← sub_sub, ← dist_eq_norm_sub, ← isom]
      exact (dist_triangle_right _ _ t).trans_lt
        ((add_lt_add (Metric.mem_ball.mp hd) hdy).trans_le (by linarith))
  have := hT.fintype
  exact Set.Finite.of_finite_image (f := data) (Set.toFinite _)
    (fun _ g _ h e => (inj g h e).antisymm (inj h g e.symm))

end Geometry

/-! ## Local places -/

namespace Lat

variable {S : Finset Nat.Primes} (D : Definite S)

structure Place (q : Nat.Primes) where
  B : Type
  [ring : Ring B]
  [top : TopologicalSpace B]
  [topRing : IsTopologicalRing B]
  scalar : ℚ_[q] →+* B
  continuous : Continuous scalar
  ι : D.A →+* B
  dense : DenseRange ι
  ev : DAd S →* Bˣ
  diag x : (ev (D.diag x)).val = ι x
  O : Subring B
  isOpen : IsOpen (O : Set B)
  int x : ι x ∈ O → ‖(D.ch.det x : ℚ_[q])‖ ≤ 1

attribute [instance] Place.ring Place.top Place.topRing

open QA

def placeSplit (q : Nat.Primes) (h : q ∉ S) : Place D q where
  B := M2 ℚ_[q]
  scalar := algebraMap _ _
  continuous := continuous_algebraMap ..
  ι := (D.split q h).toRingHom
  dense := D.split_dense q h
  ev := DAd.split S q
  diag x := by rw [D.split_diag q h]; rfl
  O := integers q
  int x hx := by change ‖((QA.nrd x : ℚ) : ℚ_[q])‖ ≤ 1; rw [← D.split_det q h]; exact det_integers hx
  isOpen := by
    rw [show (integers q : Set (M2 ℚ_[q])) =
      ⋂ i, ⋂ j, (fun x => x i j) ⁻¹' Metric.closedBall 0 1 by
        ext; simp [mem_integers]]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage (by fun_prop)

def divRing (q : Nat.Primes) : Subring (Dq.Alg q) where
  carrier := {x | ‖QA.nrd x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := (Dq.norm_nrd_add ..).trans (max_le hx hy)
  neg_mem' hx := by simpa [Dq.nrd_neg]
  mul_mem' := by
    simp only [Set.mem_ofPred, map_mul, norm_mul]
    exact fun hx hy => (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

def placeRam (q : Nat.Primes) (h : q ∈ S) : Place D q where
  B := Dq.Alg q
  scalar := algebraMap _ _
  continuous := continuous_algebraMap ..
  ι := (D.ram q h).toRingHom
  dense := D.ram_dense q h
  ev := DAd.ram S q h
  diag x := rfl
  O := divRing q
  int x hx := by change ‖((QA.nrd x : ℚ) : ℚ_[q])‖ ≤ 1; rw [← D.ram_nrd q h]; exact hx
  isOpen := by
    change IsOpen {x | ‖QA.nrd x‖ ≤ 1}
    simpa [Set.preimage] using (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage
      (continuous_nrd (K := ℚ_[q]))

def place (q : Nat.Primes) : Place D q :=
  if h : q ∈ S then placeRam D q h else placeSplit D q h

namespace Place
variable {D} {q : Nat.Primes} (p : Place D q)

def tile (g : DAd S) : AddSubgroup D.A where
  carrier := {x | p.ι x * (p.ev g).val ∈ p.O}
  zero_mem' := by simp
  add_mem' := by
    simp only [Set.mem_ofPred, map_add, add_mul]
    exact fun hx hy => add_mem hx hy
  neg_mem' := by simp

theorem mem_tile {x : D.A} {g} : x ∈ p.tile g ↔ p.ι x * (p.ev g).val ∈ p.O := Iff.rfl

def Good (g : DAd S) := (p.ev g).val ∈ p.O

theorem good_of_le {g h} (hgh : p.tile g ≤ p.tile h) : p.Good (g⁻¹*h) := by
  have imp (x : p.B) : x * (p.ev g).val ∈ p.O → x * (p.ev h).val ∈ p.O := by
    have hc := p.O.toAddSubgroup.isClosed_of_isOpen p.isOpen
    refine p.dense.induction_on x ?_ (fun a ha => @hgh a ha)
    exact isClosed_imp (p.isOpen.preimage (continuous_id.mul continuous_const))
      (hc.preimage (continuous_id.mul continuous_const))
  rw [Good,map_mul,map_inv,Units.val_mul]
  exact imp _ (by simp)

theorem clear (g : DAd S) (x : D.A) :
    ∃ e : ℕ, ((q:ℕ)^e) • x ∈ p.tile g := by
  have ht : Tendsto (fun n : ℕ => (q : ℚ_[q])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have ht' := (p.continuous.continuousAt.tendsto.comp ht).mul_const
    (p.ι x * (p.ev g).val)
  rw [map_zero,zero_mul] at ht'
  obtain ⟨n,hn⟩ := (ht'.eventually (p.isOpen.mem_nhds (zero_mem p.O))).exists
  exact ⟨n, by simpa [mem_tile,nsmul_eq_mul,mul_assoc] using! hn⟩

theorem reflect {g : DAd S} {x : D.A} {m : ℕ} (hc : Nat.Coprime q m)
    (hx : m • x ∈ p.tile g) : x ∈ p.tile g := by
  obtain ⟨e,he⟩ := p.clear g x
  obtain ⟨a,b,h⟩ := (hc.pow_left e).isCoprime
  rw [← one_smul ℤ x, ← h, add_smul, mul_smul, mul_smul]
  exact add_mem ((p.tile g).zsmul_mem he a) ((p.tile g).zsmul_mem hx b)

end Place

/-- The additive lattice defined by g. -/
def lattice (g : DAd S) : AddSubgroup D.A := ⨅ q, (place D q).tile g

theorem mem {g x} : x ∈ lattice D g ↔ ∀ q, x ∈ (place D q).tile g :=
  AddSubgroup.mem_iInf

theorem clear (g : DAd S) (x : D.A) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x ∈ lattice D g ∧
      ∀ q, x ∈ (place D q).tile g → Nat.Coprime q m := by
  have he : ∀ᶠ q in cofinite, x ∈ (place D q).tile g := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite, D.eventually_int x, g.1.val.property]
      with q h hx hg
    change q ∉ S at h
    rw [place,dite_eq_right h,Place.mem_tile]
    change D.split q h x * (DAd.split S q g).val ∈ QA.integers q
    rw [DAd.split_apply]
    exact mul_mem (mem_integers.mpr (hx h)) (mem_integers.mpr (((GLq.mem_K ..).mp hg).1))
  let bad := {q | x ∉ (place D q).tile g}
  have hf : bad.Finite := he
  choose e h using fun q => (place D q).clear g x
  let m := ∏ q ∈ hf.toFinset, (q:ℕ) ^ e q
  refine ⟨m, Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ q.prop.ne_zero),
    (mem D).mpr ?_, ?_⟩
  · intro q
    by_cases hx : x ∈ (place D q).tile g
    · exact nsmul_mem hx _
    have hd : (q:ℕ)^e q ∣ m := Finset.dvd_prod_of_mem _ (hf.mem_toFinset.mpr hx)
    obtain ⟨k,hk⟩ := hd
    rw [hk,mul_comm,mul_smul]
    exact nsmul_mem (h q) _
  · intro q hx
    refine Nat.coprime_prod_right_iff.mpr (fun p hp =>
      ((Nat.coprime_primes q.prop p.prop).mpr ?_).pow_right ..)
    exact fun heq => (hf.mem_toFinset.mp hp) ((show q = p from Subtype.ext heq) ▸ hx)

theorem good_of_le {g h} (hle : lattice D g ≤ lattice D h) (q) :
    (place D q).Good (g⁻¹*h) := by
  apply Place.good_of_le
  intro x hx
  obtain ⟨m,_,hm,hc⟩ := clear D g x
  exact Place.reflect _ (hc q hx) ((mem D).mp (hle hm) q)

theorem integer {x} (hx : x ∈ lattice D 1) :
    ∃ z : ℤ, z = D.ch.det x := by
  apply (Af.rat_mem_O _).mp
  rw [Af.mem_O]
  intro q; rw [Af.rat_apply]
  apply Place.int (place D q)
  simpa [Place.mem_tile] using (mem D).mp hx q

theorem covariant (g) (d : D.Aˣ) (x) :
    x ∈ lattice D (D.diag d * g) ↔ x * d ∈ lattice D g := by
  simp only [mem, Place.mem_tile, map_mul, Units.val_mul, Place.diag, mul_assoc]

theorem stable {g x y} (hx : x ∈ lattice D 1) (hy : y ∈ lattice D g) :
    x * y ∈ lattice D g := by
  simp only [mem, Place.mem_tile, map_mul, mul_assoc, map_one, Units.val_one, mul_one] at *
  exact fun q => mul_mem (hx q) (hy q)

theorem denominator {g x} {m : ℕ} (hm : (m:D.A) ∈ lattice D g⁻¹)
    (hx : x ∈ lattice D g) : x * (m:D.A) ∈ lattice D 1 := by
  simp only [mem, Place.mem_tile, map_mul, map_one, Units.val_one, mul_one,
    map_natCast,map_inv] at *
  intro q
  simpa [mul_assoc, Nat.cast_commute m (((place D q).ev g)⁻¹).val |>.eq] using
    mul_mem (hx q) (hm q)

theorem exists_nat (g) : ∃ m : ℕ, m ≠ 0 ∧ (m:D.A) ∈ lattice D g := by
  obtain ⟨m,hm,h,_⟩ := clear D g 1
  exact ⟨m,hm, by simpa using h⟩

/-! ## Normalization -/

def Normal (L : AddSubgroup D.A) :=
  lattice D 1 ≤ L ∧ ∀ x ∈ L, D.ch.det x < 1 → x = 0

theorem normalize (g) :
    ∃ d, Normal D (lattice D (D.diag d * g)) := by
  obtain ⟨m,hm,h⟩ := exists_nat D g⁻¹
  have : CharZero D.A := .mk fun _ _ e =>
    Nat.cast_injective (R := ℚ) ((algebraMap ℚ D.A).injective (by simpa using e))
  let r := D.ch.det (m:D.A)
  have hr := D.det_pos (m:D.A) (Nat.cast_ne_zero.mpr hm)
  have cost (d : D.Aˣ) (hd : d.val ∈ lattice D g) :
      ∃ z : ℤ, z = D.ch.det d * r := by
    simpa [map_mul,r] using integer D (denominator D h hd)
  let P (z : ℤ) := ∃ d : D.Aˣ, d.val ∈ lattice D g ∧ z = D.ch.det d * r
  have pos (z) : P z → 0 ≤ z := by
    rintro ⟨d,_,he⟩
    exact_mod_cast (show 0 ≤ (z:ℚ) by rw [he]; exact (mul_pos (D.nrd_pos d) hr).le)
  have ex : ∃ z, P z := by
    obtain ⟨n,hn,h'⟩ := exists_nat D g
    let d := (D.isUnit (Nat.cast_ne_zero.mpr hn)).unit
    obtain ⟨z,hz⟩ := cost d h'
    exact ⟨z,d,h',hz⟩
  obtain ⟨z,⟨d,hd,he⟩,min⟩ := Int.exists_least_of_bdd ⟨0,pos⟩ ex
  refine ⟨d, fun x hx => (covariant D ..).mpr (stable D hx hd), ?_⟩
  intro x hx hs
  by_contra hn
  let d' := (D.isUnit hn).unit * d
  have hd' : d'.val ∈ lattice D g := (covariant D ..).mp hx
  obtain ⟨z',hz'⟩ := cost d' hd'
  have hl : (z':ℚ) < z := by
    rw [he,hz',show d'.val = x * d from rfl,map_mul,mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos (D.nrd_pos d) hr) hs
  exact hl.not_ge (by exact_mod_cast min z' ⟨d',hd',hz'⟩)

theorem finite_normal : {L | Normal D L}.Finite := by
  let U := {x | D.ch.det x < 1}
  have hU : U ∈ 𝓝 0 :=
    (isOpen_lt continuous_nrd continuous_const).mem_nhds
      (show D.ch.det 0 < 1 by simp)
  refine finite_supergroups _ U hU (fun x => ?_)
  obtain ⟨m,hm,h,_⟩ := clear D 1 x
  exact ⟨m,hm,h⟩

/-! ## Compactness -/

def K (S : Finset Nat.Primes) : Subgroup (DAd S) :=
  (GLAd.K.subgroupOf _).prod (Subgroup.pi Set.univ fun q : ↥S => Dq.U q)

theorem co_K : (K S).IsCO :=
  (GLAd.co_K.subgroupOf (R.closed_away ..)).prod
    ⟨isCompact_univ_pi (fun q : ↥S => Dq.compact_U q),
      isOpen_set_pi Set.finite_univ (fun (q : ↥S) _ => Dq.open_U q)⟩

theorem good {g} (hg : g ∈ K S) (q) : (place D q).Good g := by
  rw [place]
  split
  · rename_i h
    have hram := (Subgroup.mem_pi _).mp hg.2 ⟨q,h⟩ trivial
    exact ((Dq.mem_U_iff_norm q).mp hram).le
  · change (DAd.split S q g).val ∈ integers q
    rw [DAd.split_apply, mem_integers]
    exact ((GLq.mem_K ..).mp ((GLAd.mem_K _).mp hg.1 q)).1

private theorem unit {q : Nat.Primes} {u : ℚ_[q]ˣ}
    (h : ‖u.val‖ ≤ 1) (h' : ‖u⁻¹.val‖ ≤ 1) : ‖u.val‖ = 1 := by
  refine h.antisymm ?_
  simpa using mul_le_of_le_one_right (norm_nonneg u.val) h'

theorem in_K {g}
    (hg : ∀ q, (place D q).Good g)
    (hi : ∀ q, (place D q).Good g⁻¹) : g ∈ K S := by
  refine ⟨(GLAd.mem_K _).mpr (fun q => ?_), (Subgroup.mem_pi _).mpr ?_⟩
  · change g.1.val q ∈ GLq.K q
    by_cases h : q ∈ S
    · rw [(R.mem_away ..).mp g.1.property q h]; exact one_mem _
    specialize hg q
    specialize hi q
    rw [place,dite_eq_right h] at hg hi
    change (DAd.split S q g).val ∈ integers q at hg
    change (DAd.split S q g⁻¹).val ∈ integers q at hi
    rw [← DAd.split_apply, GLq.mem_K]
    exact ⟨mem_integers.mp hg, unit (det_integers hg)
      (by rw [← map_inv, ← map_inv]; exact det_integers hi)⟩
  · rintro ⟨q,h⟩ -
    specialize hg q
    specialize hi q
    rw [place,dite_eq_left h] at hg hi
    exact (Dq.mem_U_iff_norm q).mpr (unit hg (by rw [← map_inv]; exact hi))

theorem same_tile {g h} (he : lattice D g = lattice D h) : g⁻¹*h ∈ K S :=
  in_K D (good_of_le D he.le) (by rw [mul_inv_rev,inv_inv]; exact good_of_le D he.ge)

open JL

theorem compact : CompactSpace (Z D.Γ) := by
  let W := {L | Normal D L} ∩ Set.range (lattice D)
  have hf : Finite W := (finite_normal D).inter_of_left _
  choose rep hr using fun L : W => L.property.2
  have cont : Continuous (Z.mk D.Γ) := QuotientGroup.continuous_mk.comp continuous_inv
  constructor
  rw [show Set.univ =
      ⋃ L, (fun g => Z.mk D.Γ (rep L * g)) '' (K S : Set (DAd S)) from ?_]
  · exact isCompact_iUnion (fun _ => co_K.isCompact.image (cont.comp (continuous_const.mul continuous_id)))
  refine Set.eq_univ_of_forall (fun z => ?_) |>.symm
  obtain ⟨g,rfl⟩ := Z.mk_surjective z
  obtain ⟨d,hd⟩ := normalize D g
  let L : W := ⟨_,hd,_,rfl⟩
  refine Set.mem_iUnion.mpr ⟨L, _, same_tile D (g := rep L)
    (h := D.diag d * g) (hr L), ?_⟩
  beta_reduce
  rw [mul_inv_cancel_left]
  symm
  rw [Z.mk_eq_mk,mul_inv_cancel_right]
  exact D.diag_mem d

/-! ## Discreteness -/

theorem diagonal {d : D.Aˣ} (h : D.diag d ∈ K S) :
    d.val ∈ lattice D 1 := by
  refine (mem D).mpr fun q => ?_
  rw [Place.mem_tile, map_one,Units.val_one,mul_one, ← Place.diag]
  exact good D h q

theorem bound {d : D.Aˣ} (h : D.diag d ∈ K S) : D.ch.det d ≤ 1 := by
  have hm : D.diag d⁻¹ ∈ K S := by simpa using inv_mem h
  obtain ⟨z,hz⟩ := integer D (diagonal D hm)
  have hp : (0 : ℚ) < z := hz.symm ▸ D.nrd_pos d⁻¹
  have hl : (1 : ℚ) ≤ D.ch.det d⁻¹.val := by
    rw [← hz]
    exact_mod_cast Int.add_one_le_of_lt (show 0 < z by exact_mod_cast hp)
  exact (le_mul_of_one_le_right (D.det_pos _ d.ne_zero).le hl).trans (by rw [← map_mul]; simp)

theorem discrete : DiscreteTopology D.Γ := by
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset S
  let f (g : DAd S) := ((DAd.split S q g).val - 1).det
  have hc : Continuous f :=
    ((Units.continuous_val.comp (DAd.continuous_split S q)).sub continuous_const).matrix_det
  have h0 : f 1 = 0 := by simp [f]
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_iff_mem_nhds]
  rintro _ rfl
  have he : ∀ᶠ g in 𝓝 (1 : DAd S), ∀ z : ℤ, z ∈ Set.Ioc 0 4 → f g ≠ z :=
    (eventually_all_finite (Set.finite_Ioc ..)).mpr (fun z hz =>
      hc.continuousAt.eventually_ne (by rw [h0]; exact_mod_cast hz.1.ne))
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (he.and (show ∀ᶠ g in 𝓝 (1 : DAd S), g ∈ K S from co_K.nhds))]
  rintro ⟨_,d,rfl⟩ ⟨hne,hd⟩
  change D.diag d ∈ K S at hd
  suffices d.val - 1 = 0 by
    exact Set.mem_singleton_iff.mpr (Subtype.ext (show D.diag d = 1 by
      rw [show d = 1 from Units.ext (sub_eq_zero.mp this),map_one]))
  have h1 := diagonal D (d := 1) (by simp)
  obtain ⟨z,hz⟩ := integer D (sub_mem (diagonal D hd) h1)
  change (z:ℚ) = D.ch.det (d.val - 1) at hz
  by_contra h
  refine hne z ?_ ?_
  · have hp : (0:ℚ) < z := hz.symm ▸ D.det_pos _ h
    have hl : 0 ≤ D.ch.det (d.val - (-1:ℚ) • 1) :=
      (em (_ = (0:D.A))).elim (fun e => by rw [e,map_zero]) (fun e => (D.det_pos _ e).le)
    rw [D.ch.det_sub_scalar] at hl
    rw [← one_smul ℚ (1 : D.A), D.ch.det_sub_scalar] at hz
    exact ⟨by exact_mod_cast hp, by exact_mod_cast (show (z:ℚ) ≤ 4 by linarith [bound D hd])⟩
  · change f (D.diag d) = _
    unfold f
    rw [D.split_diag _ hq, splitU_val, ← map_one (D.split q hq),
      ← map_sub, D.split_det]
    change ((D.ch.det _ : ℚ) : ℚ_[q]) = _
    rw [← hz, Rat.cast_intCast]

end Lat

theorem Theory.assemblyStep [QA.HilbertTheory] : Theory where
  nonempty := Definite.nonempty
  lattice D := ⟨Lat.discrete D, Lat.compact D⟩
  recognize := by intro E _ _ q; exact Definite.recognize E q

end Definite

end OAI.NumberTheory.Transcendence.Modularity
