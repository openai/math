module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ContinuousExtension

/-!
## Preserving matrix budgets through completion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ}

private lemma pure_approx (hd : DenseRange σ) {x} (hx : LX.Pure x) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧ ∀ n, LX.Pure (y n) := by
  obtain ⟨d,_,h⟩ := quote_points hd
  obtain ⟨r,a,f,hf,e⟩ := hx
  refine ⟨fun n i => d n a * ∏ j ∈ r, d n (f j i), tendsto_pi_nhds.mpr fun i => ?_,
    fun n => ⟨r,d n a,(fun j i => d n (f j i)),
      (fun j k l h => congrArg _ (hf j k l h)), fun _ => rfl⟩⟩
  simp only [Function.comp_apply,map_mul,map_prod]
  rw [e]
  exact (h _).mul (tendsto_finsetProd _ fun _ _ => h _)

private lemma wire_map (W : Wires Plane) (σ : K →+* ℂ) :
    σ ∘ W.tensor K = W.tensor ℂ := by
  ext
  simp [Wires.tensor,wire,apply_ite σ]

section

variable [Finite X] [Nonempty X]

private lemma supply_approx (hv : v.Good) (hd : DenseRange σ)
    {x a} (h : Supply LX x a) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧
      ∀ n, cold v LX (y n) ≤ 2 ^ a := by
  obtain ⟨W,hw,hr⟩ := h
  let := Fintype.ofFinite W.Index
  obtain ⟨g,hg,e⟩ := (Layout.res_iff ..).mp hr
  obtain ⟨b,hb,p⟩ := pure_approx hd hg
  refine ⟨fun n j => ∑ i, W.tensor K i * b n (i,j), tendsto_pi_nhds.mpr fun j => ?_,
    fun n => ?_⟩
  · simp only [Function.comp_apply,map_sum,map_mul]
    rw [e,←wire_map W σ]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hb _)
  · refine (cold_mono v ((Layout.res_iff W.layout LX (W.tensor K) _).mpr ⟨_,p n,fun _ => rfl⟩)).trans ?_
    rw [cold,wire_map]
    exact hv.supply (W.supply.mono hw)

private lemma short_approx (hv : v.Good) (hd : DenseRange σ)
    (hL : LX.supp ⊆ s) {x a d} (h : ShortSupply LX x a d) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧
      ∀ n, cold v LX (y n) ≤ 2 ^ (a + v.overhead s * d) := by
  obtain ⟨J,_,g,hc,hg,rfl⟩ := h
  choose b hb p using fun j => supply_approx hv hd (hg j)
  refine ⟨fun n => ∑ j, b j n, ?_, fun n => ?_⟩
  · have e n : σ ∘ ∑ j, b j n = ∑ j, σ ∘ b j n := by ext; simp
    simp only [e]
    exact tendsto_finsetSum _ fun j _ => hb j
  · rcases isEmpty_or_nonempty J with he | hn
    · simp only [Fintype.sum_empty, cold_zero]; positivity
    rw [cold, show K.subtype ∘ ∑ j, b j n = ∑ j, K.subtype ∘ b j n by ext; simp]
    exact (v.bound_sum hL (fun j => p j n)).trans
      (TensorHeight.two_mono (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((bits_le_iff ..).mpr hc) (v.overhead_nn _))))

end

namespace Lens
variable {P : LocalPrice v (some σ) t} (F : Lens P)

open scoped Matrix.Norms.L2Operator

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma safe (L : Layout Plane X) (N : Layout Plane Y)
    {M : Matrix X Y K} {b} (h : Op (M.map σ) b) (y) :
    F.view L (M.map σ *ᵥ y) ≤ cold v (L.prod N) (vec M) * b ^ t * F.view N y := by
  refine (dense_vec F.dense _).induction_on y
    (isClosed_le ((F.cont L).comp (continuous_const.matrix_mulVec continuous_id))
      (continuous_const.mul (F.cont N))) ?_
  intro y
  rw [← toss,F.agree,F.agree]
  exact P.safe L N h y

private lemma short (hv : v.Good) (hL : (LX.prod LY).supp ⊆ s)
    {M : Matrix X Y ℂ} {a b d : ℝ}
    (h : ShortSupply (LX.prod LY) (vec M) a d) (hb : Op M b) (y) :
    F.view LX (M *ᵥ y) ≤
      2 ^ (a + v.overhead s * d) * b ^ t * F.view LY y := by
  obtain ⟨g,hg,p⟩ := short_approx hv F.dense hL h
  let A n : Matrix X Y K := Matrix.of fun i j => g n (i,j)
  have ha : Tendsto (fun n => (A n).map σ) atTop (𝓝 M) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hg (i,j)
  have bound : ‖M‖ ^ t ≤ b ^ t :=
    Real.rpow_le_rpow (norm_nonneg _) ((op_iff ..).mp hb) P.tpos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (by positivity)) (F.nn ..))
  refine le_of_tendsto_of_tendsto'
    ((((F.cont LX).comp (continuous_id.matrix_mulVec
      (continuous_const (y := y)))).tendsto M).comp ha)
    ((tendsto_const_nhds.mul (ha.norm.rpow_const (Or.inr P.tpos.le))).mul tendsto_const_nhds)
    fun n => ?_
  exact (F.safe LX LY (M := A n) (.norm _) y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (p n) (by positivity)) (F.nn ..))

lemma kernel (hv : v.Good) {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hb : Op M b) (y) :
    F.view LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * F.view LY y := by
  let s := LX.finite_supp.toFinset ∪ LY.finite_supp.toFinset
  let d := v.overhead s
  have cs : Continuous (fun ε : ℝ => 2 ^ (a + ε + d * ε) * b ^ t * F.view LY y) := by
    fun_prop (disch := norm_num)
  rw [show a = a + 0 + d * 0 by ring]
  refine ge_of_tendsto (cs.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨n,hn,g⟩ := ((eventually_gt_atTop 0).and (h ε he)).exists
  let N : Matrix (Fin n → X) (Fin n → Y) ℂ :=
    Matrix.of fun x z => ∏ i, M (x i) (z i)
  have act : N *ᵥ tpow y n = tpow (M *ᵥ y) n := by
    ext x
    simp [tpow,Matrix.mulVec,dotProduct,N,Fintype.prod_sum,Finset.prod_mul_distrib]
  have op : Op N (b ^ n) := by
    simpa [N] using Op.pi (fun _ : Fin n => hb)
  have sup : ((LX.pow n).prod (LY.pow n)).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((LX.supp_pow n).trans (by intro i hi; simp [s,hi]))
      ((LY.supp_pow n).trans (by intro i hi; simp [s,hi])))
  have loc : ((LX.pow n).prod (LY.pow n)).Local ((LX.prod LY).pow n)
      (fun u i => (u.1 i,u.2 i)) :=
    fun _ _ _ r i => ⟨r.1 i,r.2 i⟩
  refine le_of_pow_le_pow_left₀ hn.ne' (by
    have := hb.1
    exact mul_nonneg (by positivity) (F.nn ..)) ?_
  rw [mul_pow,mul_pow, Profile.pow_rpow_comm hb.1, ← F.pow, ← F.pow, ← act,
    ← Real.rpow_mul_natCast (by positivity), add_mul, mul_assoc d]
  exact F.short (M := N) hv sup (g.pull loc) op _

end Lens

lemma materialize {P : LocalPrice v (some σ) t} (hp : P.Sharp) (hr : P.TriangleBound)
    (hv : v.Tight) (hI : Complex.I ∈ K) :
    ∃ Q : Thermal t, (∀ f : ℂ → ℂ, (∀ x : K, f x = σ x) → ProfileBound Q v f K) ∧
      ∀ {A : Type} [Finite A] [Nonempty A] (L : Layout Plane A) (x : A → K),
        Q.log L (σ ∘ x) = P.log L x := by
  obtain ⟨F⟩ := lens_exists P (dense σ hI) hr
  let Q : Thermal t := {
    tpos := P.tpos
    ρ := F.view
    nonneg := F.nn
    pos := F.pos
    zero := F.zero
    smul := F.smul
    continuous := F.cont
    prod := F.prod
    kernel := F.kernel hv.good
    sum := fun _ => F.sum
    direct := F.direct hv hp
  }
  refine ⟨Q, fun f e => ⟨?_,?_⟩, fun L x => congrArg Real.log (F.agree L x)⟩
  · intro A _ _ L x hx
    let z (i) : K := ⟨_, hx i⟩
    rw [show f ∘ x = σ ∘ z from funext fun i => e (z i)]
    exact (F.agree L z).trans_le (P.upper L z)
  · intro A B _ _ _ _ L N M h
    let M' : Matrix A B K := Matrix.of fun i j => ⟨_,h i j⟩
    rw [show M.map f = M'.map σ from Matrix.ext fun i j => e (M' i j)]
    exact fun _ h y => F.safe L N h y

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
