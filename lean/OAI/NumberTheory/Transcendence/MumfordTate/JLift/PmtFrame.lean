module

public import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # Unramified frames

A continuous unramified semilinear representation over the completed
unramified field admits a fixed basis. Here we give direct descent using
uniformly bounded Fourier interpolation over finite levels. Used in potential
monodromy (both the H¹ calculation and final trivialization).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Pmt

open Arith.Local

namespace Frame
open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {G : OpenSubgroup (GQp p)}

local notation "F" => unram p
local notation "O" => integers (unram p)
local notation "K" => completedUnram p

/-- A tame-order root with Galois orbit sufficiently fine to approximate f. -/
lemma fine {V : Type*} [PseudoMetricSpace V] (f : G → V) (hf : Continuous f)
    (hu : ∀ g h : G, g.val⁻¹ * h.val ∈ inertia p → f g = f h) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (z : K), ¬ p ∣ n ∧ z ^ n = 1 ∧
      ∀ g h : G, g.val • z = h.val • z → dist (f g) (f h) < ε := by
  let S := {a : G × G | ε ≤ dist (f a.1) (f a.2)}
  have : CompactSpace G := isCompact_iff_compactSpace.mp G.isClosed.isCompact
  have hc : IsCompact S :=
    (isClosed_le continuous_const ((hf.comp continuous_fst).dist (hf.comp continuous_snd))).isCompact
  let U (x : O) := {a : G × G | a.1.val • x.val ≠ a.2.val • x.val}
  have ho (x) : IsOpen (U x) := by
    apply isOpen_ne_fun <;> fun_prop
  have hcov : S ⊆ ⋃ x, U x := by
    rintro ⟨g, h⟩ (hmem : ε ≤ dist (f g) (f h))
    by_contra hn
    have eq (x : O) : g.val • x.val = h.val • x.val := by
      by_contra hne
      exact hn (Set.mem_iUnion.mpr ⟨x, hne⟩)
    have eq' (x : F) : g.val • x = h.val • x := by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O x
      change g.val • (a.val / b.val) = h.val • (a.val / b.val)
      have e (k : GQp p) : k • (a.val / b.val) = (k • a.val) / (k • b.val) :=
        map_div₀ (MulSemiringAction.toAlgHom ℚ_[p] F k) _ _
      rw [e, e, eq, eq]
    have heq : g.val⁻¹ * h.val ∈ inertia p := by
      rw [← fixingSubgroup_unram]
      intro x
      exact congrArg Subtype.val (by rw [mul_smul, ← eq' x, inv_smul_smul] :
        (g.val⁻¹ * h.val) • (show F from x) = _)
    rw [hu g h heq, dist_self] at hmem
    exact he.not_ge hmem
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U ho hcov
  obtain ⟨n, z, hn, hz, hgen⟩ := (unramNorm_unram p).exists_adjoin_cover _ s.finite_toSet
  refine ⟨n, algebraMap F K z.val, hn, ?_, ?_⟩
  · rw [← map_pow, show z.val ^ n = 1 from congrArg Subtype.val hz, map_one]
  intro g h eq
  rw [← algebraMap_completed_smul, ← algebraMap_completed_smul,
    (algebraMap F K).injective.eq_iff] at eq
  by_contra! he
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (show (g, h) ∈ S from he))
  obtain ⟨hm, hne⟩ := Set.mem_iUnion.mp hx
  let act (k : G) := MulSemiringAction.toAlgHom ℤ_[p] O k.val
  have le : Algebra.adjoin ℤ_[p] {z} ≤ (act g).equalizer (act h) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Subtype.ext eq))
  have e : act g x = act h x := le (hgen hm)
  exact hne (congrArg Subtype.val e)

section Four

variable {n : ℕ} {z : completedUnram p}

omit [Fact p.Prime] in
lemma np (hn : ¬ p ∣ n) : 0 < n :=
  Nat.pos_of_ne_zero (fun h => hn (h ▸ dvd_zero _))

lemma orbit_pow (hz : z ^ n = 1) (x : MulAction.orbit G z) : x.val ^ n = 1 := by
  obtain ⟨g, hg⟩ := x.property
  rw [← hg, ← smul_pow', hz, smul_one]

lemma orbit_finite (hn : ¬ p ∣ n) (hz : z ^ n = 1) :
    Set.Finite (MulAction.orbit G z) := by
  classical
  apply (Polynomial.nthRoots n (1 : K)).toFinset.finite_toSet.subset
  intro x hx
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (np hn)).mpr
    (orbit_pow hz ⟨x, hx⟩))

def w (n : ℕ) (z : K) (i : ℕ) : K := z⁻¹ ^ i / n

lemma norm_w (hn : ¬ p ∣ n) (hz : z ^ n = 1) (i : ℕ) : ‖w n z i‖ = 1 := by
  have he : ‖(n : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn)
  simp [w, he, norm_one_of_pow_one hz (np hn).ne']

variable [Fintype (MulAction.orbit G z)]

lemma interpolate {V : Type} [AddCommGroup V] [Module K V]
    (hn : ¬ p ∣ n) (hz : z ^ n = 1) (f : MulAction.orbit G z → V) :
    ∑ i ∈ Finset.range n, w n z i • (∑ x, x.val ^ i • f x) =
      f ⟨z, MulAction.mem_orbit_self _⟩ := by
  have zn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_one_of_pow_one hz (np hn).ne']; exact one_ne_zero)
  have nn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (np hn).ne'
  simp_rw [Finset.smul_sum, smul_smul, w, mul_comm (_ / _), ← mul_div_assoc,
    ← mul_pow]
  rw [Finset.sum_comm, Finset.sum_eq_single (⟨z, MulAction.mem_orbit_self _⟩ : MulAction.orbit G z)]
  · rw [← Finset.sum_smul, ← Finset.sum_div]
    simp [mul_inv_cancel₀ zn, nn]
  · intro x _ hne
    have e : x.val * z⁻¹ ≠ 1 := fun he => hne (Subtype.ext ((div_eq_one_iff_eq zn).mp (by rwa [div_eq_mul_inv])))
    rw [← Finset.sum_smul, ← Finset.sum_div, geom_sum_eq e, mul_pow, orbit_pow hz,
      inv_pow, hz]
    simp
  · simp

def tracePower (G : OpenSubgroup (GQp p)) (z : K) [Fintype (MulAction.orbit G z)] (i : ℕ) : K :=
  ∑ x : MulAction.orbit G z, x.val ^ i

lemma trace_unit (hn : ¬ p ∣ n) (hz : z ^ n = 1) :
    ∃ i, 1 ≤ ‖tracePower G z i‖ := by
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr (np hn).ne') (fun i => w n z i * tracePower G z i)
  have e : ∑ i ∈ Finset.range n, w n z i * tracePower G z i = 1 := by
    simpa [smul_eq_mul, tracePower] using interpolate (G := G) hn hz (fun _ => (1 : K))
  rw [e, norm_one, norm_mul, norm_w hn hz, one_mul] at hi
  exact ⟨i, hi⟩

lemma trace_fix (g : G) (i : ℕ) : g.val • tracePower G z i = tracePower G z i := by
  rw [tracePower]
  change MulSemiringAction.toAlgHom ℚ_[p] K g.val _ = _
  simp only [map_sum, map_pow]
  exact Equiv.sum_comp (MulAction.toPerm g) (fun x : MulAction.orbit G z => x.val ^ i)

end Four

structure Action (G : OpenSubgroup (GQp p)) (V : Type) [NormedAddCommGroup V] [NormedSpace K V] where
  act : G → (V →+ V)
  smul (g : G) (a : K) (v : V) : act g (a • v) = (g.val • a) • act g v
  one (v) : act 1 v = v
  mul (g k : G) (v) : act g (act k v) = act (g*k) v
  cont (g) : Continuous (act g)
  contOrbit (v) : Continuous (fun g => act g v)
  ur (g : G) (hg : g.val ∈ inertia p) (v) : act g v = v

namespace Action

variable {V : Type} [NormedAddCommGroup V] [NormedSpace (completedUnram p) V] (A : Action G V)

def Approx (v : V) (δ : ℝ) := ∀ g : G, ‖A.act g v - v‖ ≤ δ

lemma eq_act (g h : G) (v : V) (he : g.val⁻¹ * h.val ∈ inertia p) :
    A.act g v = A.act h v := by
  calc
    A.act g v = A.act g (A.act (g⁻¹*h) v) := by rw [A.ur (g⁻¹*h) he v]
    _ = A.act h v := by rw [A.mul, mul_inv_cancel_left]

variable [IsUltrametricDist V]

lemma averages (v : V) (ε : ℝ) (he : 0 < ε) :
    (∃ (n : ℕ) (a : ℕ → K) (u : ℕ → V),
      (∀ i, ‖a i‖ ≤ 1) ∧ (∀ i, A.Approx (u i) ε) ∧
      v = ∑ i ∈ Finset.range n, a i • u i) ∧
    (∀ δ, A.Approx v δ → ∃ y, A.Approx y ε ∧ ‖y-v‖ ≤ δ) := by
  classical
  obtain ⟨n, z, hn, hz, hfine⟩ := fine _ (A.contOrbit v) (fun g h => A.eq_act g h v) he
  let D := MulAction.orbit G z
  let z₀ : D := ⟨z, MulAction.mem_orbit_self _⟩
  let : Fintype D := (orbit_finite hn hz).fintype
  have hj (x : D) : ∃ g : G, g.val • z = x.val ∧ (x=z₀ → g=1) := by
    by_cases hx : x=z₀
    · subst x
      exact ⟨1, one_smul _ _, fun _ => rfl⟩
    obtain ⟨g, hg⟩ := x.property
    exact ⟨g, hg, fun h => (hx h).elim⟩
  choose r hr hr₀ using hj
  let f (x : D) := A.act (r x) v
  let u (i : ℕ) := ∑ x : D, x.val ^ i • f x
  have normpow (x : D) (i : ℕ) : ‖x.val ^ i‖ = 1 := by
    rw [norm_pow, norm_one_of_pow_one (orbit_pow hz x) (np hn).ne', one_pow]
  have ha (i) : A.Approx (u i) ε := by
    intro g
    dsimp only [u]
    rw [map_sum]
    conv_lhs =>
      arg 1
      rhs
      rw [← Equiv.sum_comp (MulAction.toPerm g)]
    rw [← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he.le
    intro x _
    rw [A.smul, smul_pow']
    change ‖(g • x).val ^ i • A.act g (A.act _ _) - (g • x).val ^ i • _‖ ≤ _
    rw [← smul_sub, norm_smul, normpow, one_mul, A.mul, ← dist_eq_norm]
    apply le_of_lt
    exact hfine _ _ (by
      rw [hr]
      change (g.val * _) • _ = _
      rw [mul_smul, hr]; rfl)
  constructor
  · refine ⟨n, w n z, u, fun i => (norm_w hn hz i).le, ha, ?_⟩
    exact ((interpolate hn hz f).trans (by change A.act (r z₀) v = _; rw [hr₀ _ rfl, A.one])).symm
  intro δ hd
  have hd0 := (norm_nonneg _).trans (hd 1)
  obtain ⟨i, hi⟩ := trace_unit (G := G) hn hz
  let t := tracePower G z i
  have invle : ‖t⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hi
  have tn : t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hi)
  refine ⟨t⁻¹ • u i, ?_, ?_⟩
  · intro g
    have inv : g.val • t⁻¹ = t⁻¹ := by
      rw [show g.val • t⁻¹ = (g.val • t)⁻¹ from map_inv₀ (MulSemiringAction.toAlgHom ℚ_[p] K g.val) t,
        show g.val • t = t from trace_fix g i]
    rw [A.smul, inv, ← smul_sub, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) invle).trans (ha i g)
  · conv_lhs => arg 1; rhs; rw [← inv_smul_smul₀ tn v]
    rw [← smul_sub, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) invle).trans ?_
    dsimp only [u, t, tracePower]
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hd0
    intro x _
    rw [← smul_sub, norm_smul, normpow, one_mul]
    exact hd (r x)

variable [CompleteSpace V]

lemma exact_of_approx (v : V) {ε : ℝ} (he : 0 < ε) (ha : A.Approx v ε) :
    ∃ y, (∀ g, A.act g y = y) ∧ ‖y - v‖ ≤ ε := by
  let b (n : ℕ) := ε * (1/2)^n
  have bpos (n) : 0 < b n := by unfold b; positivity
  have blim : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul ε
  have banti : Antitone b :=
    fun _ _ h => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) he.le
  choose f hf using fun n x => (A.averages x (b (n+1)) (bpos _)).2 (b n)
  let Y : (n : ℕ) → {y // A.Approx y (b n)} := Nat.rec
    ⟨v, by simpa [b]⟩
    (fun n x => ⟨f n x.1 x.2, (hf n _ x.2).1⟩)
  let y n := (Y n).val
  have hs (n) : dist (y n) (y (n+1)) ≤ b n := by
    rw [dist_comm, dist_eq_norm]
    exact (hf n _ (Y n).property).2
  have hd (n m) (h : n ≤ m) : dist (y n) (y m) ≤ b n := by
    induction m, h using Nat.le_induction with
    | base => simpa using (bpos n).le
    | succ m h ih =>
      exact (IsUltrametricDist.dist_triangle_max _ _ _).trans
        (max_le ih ((hs m).trans (banti h)))
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' b hd blim)
  refine ⟨z, fun g => ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    exact le_of_tendsto_of_tendsto'
      ((((A.cont g).tendsto _).comp hz).sub hz).norm blim
      (fun n => (Y n).property g)
  · rw [← dist_eq_norm, dist_comm]
    simpa only [show y 0 = v from rfl, b, pow_zero, mul_one] using
      le_of_tendsto' (tendsto_const_nhds.dist hz) (fun n => hd 0 n (Nat.zero_le _))

theorem span_fixed [FiniteDimensional K V] :
    Submodule.span K {v | ∀ g, A.act g v = v} = ⊤ := by
  let S := Submodule.span K {v | ∀ g, A.act g v = v}
  have c : IsClosed (S : Set V) := Submodule.closed_of_finiteDimensional (𝕜:=K) (E := V) S
  refine top_unique (fun v _ => show v ∈ (S : Set V) from c.closure_subset ?_)
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨n, a, u, hw, ha, hv⟩ := (A.averages v (ε/2) (half_pos he)).1
  choose y hy hyu using fun i => A.exact_of_approx (u i) (half_pos he) (ha i)
  refine ⟨∑ i ∈ Finset.range n, a i • y i,
    S.sum_mem (fun i _ => S.smul_mem _ (Submodule.subset_span (hy i))), ?_⟩
  rw [hv, dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos he).le
  intro i _
  rw [← smul_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (hyu i)

end Action

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

lemma invertible_of_span {k : Type} [Field k] (P : (n → k) → Prop)
    (h : Submodule.span k {v | P v} = ⊤) :
    ∃ Y : Matrix n n k, IsUnit Y ∧ ∀ i, P (Y.col i) := by
  let b := Module.Basis.ofSpan h.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun k n))
  exact ⟨of (fun i j => b' j i), linearIndependent_cols_iff_isUnit.mp b'.linearIndependent,
    fun i => show P (b' i) from Module.Basis.ofSpan_subset h.ge ⟨_, (b.reindex_apply ..).symm⟩⟩

def repAction (ρ : G →* Matrix n n K) (cont : Continuous ρ)
    (ur : ∀ g : G, g.val ∈ inertia p → ρ g = 1)
    (fixed : ∀ g σ : G, ∀ i j, σ.val • ρ g i j = ρ g i j) :
    Action G (n → K) where
  act g := {
    toFun v := ρ g *ᵥ (g.val • v)
    map_zero' := by
      rw [show g.val • (0 : n → K) = 0 from funext
        (fun _ => map_zero (MulSemiringAction.toAlgHom ℚ_[p] K g.val)), mulVec_zero]
    map_add' v w := by
      have e : g.val • (v+w) = g.val • v + g.val • w :=
        funext fun i => map_add (MulSemiringAction.toAlgHom ℚ_[p] K g.val) (v i) (w i)
      rw [e, mulVec_add] }
  smul g a v := by
    change ρ g *ᵥ _ = _ • (_ *ᵥ _)
    rw [← mulVec_smul]
    congr 1
    funext i
    exact smul_mul' g.val a (v i)
  one v := by
    change ρ 1 *ᵥ ((1 : GQp p) • v) = v
    rw [map_one, one_mulVec]
    exact one_smul (GQp p) v

  mul g k v := by
    change ρ g *ᵥ (g.val • (ρ k *ᵥ (k.val • v))) = ρ (g*k) *ᵥ ((g.val*k.val) • v)
    have e : (g.val*k.val) • v = g.val • (k.val • v) := mul_smul g.val k.val v
    rw [map_mul, ← mulVec_mulVec, e]
    congr 1
    let f := (MulSemiringAction.toAlgHom ℚ_[p] K g.val).toRingHom
    have eq : (ρ k).map f = ρ k := ext (fixed k g)
    funext i
    exact (f.map_mulVec _ _ i).trans (by rw [eq]; rfl)
  cont g := by
    change Continuous (fun v => ρ g *ᵥ (g.val • v))
    exact continuous_const.matrix_mulVec (continuous_const_smul g.val)
  contOrbit v := by
    change Continuous (fun g : G => ρ g *ᵥ (g.val • v))
    exact cont.matrix_mulVec ((continuous_subtype_val : Continuous (Subtype.val : G → GQp p)).smul
      (continuous_const (y := v)))
  ur g hg v := by
    change ρ g *ᵥ (g.val • v) = v
    rw [ur g hg, one_mulVec]
    funext i
    exact smul_completedUnram_of_mem_inertia hg _

end Frame

theorem unram_frame {p : ℕ} [Fact p.Prime] (G : OpenSubgroup (GQp p))
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n (completedUnram p)) (cont : Continuous ρ)
    (ur : ∀ g : G, g.val ∈ inertia p → ρ g = 1)
    (fixed : ∀ g σ : G, ∀ i j, σ.val • ρ g i j = ρ g i j) :
    ∃ Y : Matrix n n (completedUnram p), IsUnit Y ∧ ∀ g : G, ρ g * (g.val • Y) = Y := by
  obtain ⟨Y, hY, ha⟩ := Frame.invertible_of_span _ (Frame.repAction ρ cont ur fixed).span_fixed
  exact ⟨Y, hY, fun g => Matrix.ext fun i j => congrFun (ha j g) i⟩

end OAI.NumberTheory.Transcendence.FF.Pmt
