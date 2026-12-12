module

public import OAI.NumberTheory.Transcendence.Arith.LocalTate.Base
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# A weak local Tate inequality

Once the base is sufficiently enlarged that coefficients are residually trivial,
Euler-dimension upper bounds for 1-cocycles and duality arguments may both be achieved
using just an inequality on dimensions (or cardinalities of independent families).

Proof: take integral lattices, saturated in cochains; mod `p` cup products still trivial
by torsion-freeness in degree two for ℤp(1). Apply residual pairing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.LocalTate

open Local Matrix Filter Module

variable {p : ℕ} [Fact p.Prime]
variable {G : Subgroup (GQp p)}

/-! ### Saturation of coboundaries -/

def χ (g : GQp p) : ℚ_[p] := (cyc p g).val

def d (b : G → ℚ_[p]) (g h : G) : ℚ_[p] :=
  χ g * b h - b (g*h) + b g

/-- Reduction on integral elements (zero otherwise). -/
def red (x : ℚ_[p]) : ZMod p :=
  if h : ‖x‖ ≤ 1 then PadicInt.toZMod ⟨x,h⟩ else 0

lemma red_coe (x : ℤ_[p]) : red x.val = PadicInt.toZMod x := dite_eq_left x.prop

lemma red_add {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    red (x+y) = red x + red y :=
  let a : ℤ_[p] := ⟨x, hx⟩
  let b : ℤ_[p] := ⟨y, hy⟩
  (red_coe (a + b)).trans
    ((map_add ..).trans (congrArg₂ (· + ·) (red_coe _).symm (red_coe _).symm))

lemma red_mul {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    red (x*y) = red x * red y :=
  let a : ℤ_[p] := ⟨x, hx⟩
  let b : ℤ_[p] := ⟨y, hy⟩
  (red_coe (a * b)).trans
    ((map_mul ..).trans (congrArg₂ (· * ·) (red_coe _).symm (red_coe _).symm))

lemma red_eq {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    red x = red y ↔ ‖x-y‖ < 1 := by
  erw [red, red, dite_eq_left hx, dite_eq_left hy, ← sub_eq_zero, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact mem_maximalIdeal_iff_norm (K := ℚ_[p])

@[simp] lemma red_zero : red (0:ℚ_[p]) = 0 :=
  (red_coe 0).trans (map_zero _)
@[simp] lemma red_one : red (1:ℚ_[p]) = 1 :=
  (red_coe 1).trans (map_one _)

lemma app_continuous {X : Type*} [TopologicalSpace X] {b : X → ℚ_[p]} (hc : Continuous b)
    (hb : ∀ x, ‖b x‖ ≤ 1) : Continuous (fun x => red (b x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc.continuousAt (x := x) (Metric.ball_mem_nhds (b x) zero_lt_one)] with y hy
  exact ((red_eq (hb y) (hb x)).mpr (by rw [← dist_eq_norm]; exact hy)).symm

lemma red_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 ∧ red (∑ i ∈ s, f i) = ∑ i ∈ s, red (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, red_add (hf i) ih.1, ih.2]
    exact ⟨(IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf i) ih.1), rfl⟩

def Small₀ (G : Subgroup (GQp p)) : Prop :=
  ∀ g ∈ G, PadicInt.toZMod (cyc p g).val = 1

lemma norm_red_d (h0 : Small₀ G) (b : G → ℚ_[p]) (hb : ∀ g, ‖b g‖ ≤ 1) (g h : G) :
    ‖d b g h‖ ≤ 1 ∧ red (d b g h) = red (b h) - red (b (g*h)) + red (b g) := by
  let c : G → ℤ_[p] := fun g => ⟨_, hb g⟩
  let a := (cyc p g).val * c h - c (g*h) + c g
  change ‖a.val‖ ≤ 1 ∧ red a.val =
    red (c h).val - red (c (g*h)).val + red (c g).val
  exact ⟨a.prop, by rw [red_coe, red_coe, red_coe, red_coe]; simp [a, h0 g g.prop]⟩

lemma saturate_aux (h0 : Small₀ G) (P : ResidualPair G) (n : ℕ) (b : G → ℚ_[p])
    (hc : Continuous b) (hb : ∀ g, ‖(p:ℚ_[p]) ^ n * b g‖ ≤ 1)
    (hd : ∀ g h, ‖d b g h‖ ≤ 1) :
    ∃ c : G → ℚ_[p], Continuous c ∧ (∀ g, ‖c g‖ ≤ 1) ∧ d c = d b := by
  induction n generalizing b with
  | zero => exact ⟨b,hc,by simpa using hb,rfl⟩
  | succ n ih =>
    let a : ℚ_[p] := (p:ℚ_[p]) ^ (n+1)
    have ha : a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let u (g : G) := a * b g

    have hu : (fun g => red (u g)) ∈ chars G := by
      refine ⟨app_continuous (continuous_const.mul hc) hb, fun g h => ?_⟩
      have hul : ‖d u g h‖ < 1 := by
        rw [show d u g h = a * d b g h by simp [d,u]; ring, norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (hd _ _)).trans_lt ?_
        simpa only [a,norm_pow] using pow_lt_one₀ (norm_nonneg _) (Padic.norm_p_lt_one (p:=p))
          (show n + 1 ≠ 0 by simp)
      have := (red_eq hul.le (y:=0) (by simp)).mpr (by simpa)
      rw [(norm_red_d h0 u hb g h).2, red_zero] at this
      linear_combination -this
    obtain ⟨t,ht,hdt,hred⟩ := P.lift _ hu
    let v (g : G) := b g - (t g).val / a
    have hv : Continuous v :=
      hc.sub ((continuous_subtype_val.comp ht).div_const a)
    have hdv : d v = d b := by
      funext g h
      simp only [d,v,hdt,χ]
      change _ - (b (g*h) - ((cyc p g).val.val * (t h).val + (t g).val) / a) + _ = _
      ring
    rw [←hdv] at hd ⊢
    apply ih v hv _ hd
    intro g
    have hvg : ‖(p : ℚ_[p]) * ((p : ℚ_[p]) ^ n * v g)‖ < 1 := by
      rw [← mul_assoc, ← pow_succ']
      change ‖a * (b g - (t g).val / a)‖ < 1
      rw [mul_sub, mul_div_cancel₀ _ ha]
      apply (red_eq (hb g) (t g).prop).mp
      rw [red_coe,hred]
    have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [norm_mul, Padic.norm_p, inv_mul_lt_iff₀ hp] at hvg
    rw [← zpow_zero (p : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using hvg

lemma saturate (h0 : Small₀ G) (P : ResidualPair G) [CompactSpace G] (b : G → ℚ_[p])
    (hc : Continuous b) (hd : ∀ g h, ‖d b g h‖ ≤ 1) :
    ∃ c : G → ℚ_[p], Continuous c ∧ (∀ g, ‖c g‖ ≤ 1) ∧ d c = d b := by
  obtain ⟨g,-,hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  have ht : Tendsto (fun n : ℕ => ‖(p:ℚ_[p])‖ ^ n * ‖b g‖) atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (Padic.norm_p_lt_one (p:=p))).mul_const ‖b g‖
  obtain ⟨n,hn⟩ := (ht.eventually (ge_mem_nhds zero_lt_one)).exists
  refine saturate_aux h0 P n b hc (fun h => ?_) hd
  rw [norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left (hg (Set.mem_univ h)) (by positivity)).trans hn

/-! ### Selecting coordinates -/

private lemma cut_test {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (φ : ι → Dual k V) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ finrank k V ∧
      ∃ i : J → ι, ∀ v, (∀ j, φ (i j) v = 0) → ∀ r, φ r v = 0 := by
  obtain ⟨J,hJ,h,hi⟩ := exists_linearIndependent k (Set.range φ)
  have := hi.finite
  let : Fintype J := Fintype.ofFinite J
  choose i hi' using fun j : J => hJ j.prop
  refine ⟨J, inferInstance, by simpa using hi.fintype_card_le_finrank, i, fun v hv r => ?_⟩
  have hc : φ r ∈ Submodule.span k J := h.symm ▸ Submodule.subset_span ⟨r,rfl⟩
  generalize φ r = f at hc ⊢
  induction hc using Submodule.span_induction with
  | mem f hf => rw [← show φ (i ⟨f,hf⟩) = f from hi' ⟨f,hf⟩]; exact hv _
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha,hb]
  | smul _ _ _ h => simp [h]

variable {ι V U : Type}
variable [NormedAddCommGroup V] [NormedAddCommGroup U]
  [NormedSpace ℚ_[p] V] [NormedSpace ℚ_[p] U]

def Tiny (e : V ≃ₗ[ℚ_[p]] (ι → ℚ_[p])) (A : G → V → V) : Prop :=
  ∀ v : V, (∀ i, ‖e v i‖ ≤ 1) → ∀ (g : G) (i : ι),
    ‖e (A g v) i‖ ≤ 1 ∧ red (e (A g v) i) = red (e v i)

/-- Continuous crossed homomorphism. -/
structure Crossed (A : G → V → V) (x : G → V) : Prop where
  continuous : Continuous x
  mul : ∀ g h, x (g*h) = x g + A g (x h)

section
variable (e : V ≃ₗ[ℚ_[p]] (ι → ℚ_[p])) (S : Submodule ℚ_[p] (G → V))

def Integral (x : G → V) : Prop := ∀ g i, ‖e (x g) i‖ ≤ 1

def redSpan : Submodule (ZMod p) (ι → chars G) :=
  Submodule.span _ {z | ∃ x ∈ S, Integral e x ∧ ∀ i g, (z i).val g = red (e (x g) i)}

variable [FiniteDimensional ℚ_[p] V] [Fintype ι]

omit [Fintype ι] in
private lemma red_mem {A : G → V → V} (ht : Tiny e A)
    {x : G → V} (hx : Crossed A x) (h : Integral e x) (i : ι) :
    (fun g => red (e (x g) i)) ∈ chars G := by
  refine ⟨app_continuous ((continuous_apply i).comp (e.continuous_of_finiteDimensional.comp hx.continuous))
    (fun g => h g i), fun g k => ?_⟩
  have t := ht _ (h k) g i
  dsimp only
  rw [hx.mul, map_add, Pi.add_apply, red_add (h g i) t.1, t.2]

lemma le_redSpan {A : G → V → V} (ht : Tiny e A)
    (hS : ∀ x ∈ S, Crossed A x) [FiniteDimensional (ZMod p) (chars G)] [CompactSpace G] :
    FiniteDimensional ℚ_[p] S ∧ finrank ℚ_[p] S ≤ finrank (ZMod p) (redSpan e S) := by
  classical
  let φ (w : ι × G) : Dual (ZMod p) (redSpan e S) :=
    (LinearMap.proj w.2) ∘ₗ (chars G).subtype ∘ₗ (LinearMap.proj w.1) ∘ₗ (redSpan e S).subtype
  obtain ⟨J,_,hj,i,hi⟩ := cut_test (k := ZMod p) (V := redSpan e S) φ
  let f : S →ₗ[ℚ_[p]] (J → ℚ_[p]) :=
    LinearMap.pi fun j =>
      (LinearMap.proj (i j).1) ∘ₗ e.toLinearMap ∘ₗ (LinearMap.proj (i j).2) ∘ₗ S.subtype
  have hker : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,hx⟩ h0
    apply Subtype.ext
    funext g
    apply e.injective
    funext k

    change e (x g) k = e 0 k
    rw [map_zero, Pi.zero_apply]
    by_contra hz
    let : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    have : Nonempty ι := ⟨k⟩
    have hc : Continuous (fun w : ι × G => ‖e (x w.2) w.1‖) :=
      continuous_prod_of_discrete_left.mpr (fun k' =>
        ((continuous_apply k').comp (e.continuous_of_finiteDimensional.comp (hS x hx).continuous)).norm)
    obtain ⟨u,-,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    let a := e (x u.2) u.1
    have ha : 0 < ‖a‖ := (norm_pos_iff.mpr hz).trans_le (hu (Set.mem_univ (k,g)))
    let y := a⁻¹ • x
    have hy := S.smul_mem a⁻¹ hx
    have hyi : Integral e y := by
      intro g' k'
      simp only [y,Pi.smul_apply, map_smul, smul_eq_mul, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ ha, mul_one]
      exact hu (Set.mem_univ (k',g'))
    let z : ι → chars G := fun k' => ⟨_, red_mem e ht (hS _ hy) hyi k'⟩
    have hzm : z ∈ redSpan e S := Submodule.subset_span ⟨_,hy,hyi,fun _ _ => rfl⟩
    have hz0 := hi ⟨z,hzm⟩ (fun j => by
      change red (e (y (i j).2) (i j).1) = 0
      have : e (x (i j).2) (i j).1 = 0 := congrFun h0 j
      simp [y, this]) u
    change red (e (y u.2) u.1) = 0 at hz0
    simp only [y,Pi.smul_apply,map_smul,smul_eq_mul] at hz0
    change red (a⁻¹ * a) = 0 at hz0
    rw [inv_mul_cancel₀ (norm_pos_iff.mp ha), red_one] at hz0
    exact one_ne_zero hz0
  have := FiniteDimensional.of_injective f hker
  exact ⟨this,(LinearMap.finrank_le_finrank_of_injective hker).trans (by simpa using hj)⟩

end

/-! ### The residual inequality -/

def CupZero (pair : V →ₗ[ℚ_[p]] U →ₗ[ℚ_[p]] ℚ_[p]) (A : G → U → U)
    (x : G → V) (y : G → U) : Prop :=
  ∃ b : G → ℚ_[p], Continuous b ∧ ∀ g h,
    d b g h = pair (x g) (A g (y h))

private lemma dim_orth {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (f : M →ₗ[k] Dual k M) (hf : Function.Injective f)
    (S T : Set M) (hs : ∀ x ∈ S, ∀ y ∈ T, f x y = 0) :
    finrank k (Submodule.span k S) + finrank k (Submodule.span k T) ≤ finrank k M := by
  let R := Submodule.span k T
  have h : Submodule.span k S ≤ R.dualAnnihilator.comap f := by
    rw [Submodule.span_le]
    intro x hx
    change f x ∈ R.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hs x hx _ hy
    | zero => simp
    | add _ _ _ _ h k => simp [h,k]
    | smul _ _ _ h => simp [h]
  let g := f.restrict (q := R.dualAnnihilator) h
  have hle := LinearMap.finrank_le_finrank_of_injective (f:=g) <| fun _ _ he =>
    Subtype.ext (hf (congrArg Subtype.val he))

  rw [add_comm, ← Subspace.finrank_add_finrank_dualAnnihilator_eq R]
  exact Nat.add_le_add_left hle _  -- orientation

private def scalar [Fintype ι] (L : Dual (ZMod p) (G → G → ZMod p)) :
    (ι → chars G) →ₗ[ZMod p] Dual (ZMod p) (ι → chars G) where
  toFun x :=
    { toFun := fun y => L fun g h => ∑ i, (x i).val g * (y i).val h
      map_add' := by
        intros; rw [← map_add]
        congr 1; ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r y; rw [RingHom.id_apply, ← map_smul]
        congr 1; ext
        simp [Finset.mul_sum, mul_left_comm] }
  map_add' x y := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← map_add]
    congr 1; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    rw [← map_smul]
    congr 1; ext
    simp [Finset.mul_sum, mul_assoc]

variable [FiniteDimensional ℚ_[p] V] [FiniteDimensional ℚ_[p] U]

/-- Weak duality dimension bound, counting cocycles, not classes. -/
def Inequality (G : Subgroup (GQp p)) (A : G → V → V) (B : G → U → U)
    (pair : V →ₗ[ℚ_[p]] U →ₗ[ℚ_[p]] ℚ_[p]) : Prop :=
  ∀ (S : Submodule ℚ_[p] (G → V)) (T : Submodule ℚ_[p] (G → U)),
    (∀ x ∈ S, Crossed A x) → (∀ y ∈ T, Crossed B y) →
    (∀ x ∈ S, ∀ y ∈ T, CupZero pair B x y) →
    FiniteDimensional ℚ_[p] S ∧ FiniteDimensional ℚ_[p] T ∧
      finrank ℚ_[p] S + finrank ℚ_[p] T ≤ (G.index + 2) * finrank ℚ_[p] V

theorem inequality_of_tiny [Fintype ι]
    [Residual] (hG : IsOpen (G : Set (GQp p))) (h0 : Small₀ G)
    {A : G → V → V} {B : G → U → U} {pair : V →ₗ[ℚ_[p]] U →ₗ[ℚ_[p]] ℚ_[p]}
    {e : V ≃ₗ[ℚ_[p]] (ι → ℚ_[p])} {f : U ≃ₗ[ℚ_[p]] (ι → ℚ_[p])}
    (ha : Tiny e A) (hb : Tiny f B) (hp : ∀ v u, pair v u = ∑ i, e v i * f u i) :
    Inequality G A B pair := by
  classical
  intro S T hS hT hST
  have P := Residual.atG G hG h0
  obtain ⟨L,hL,hnd⟩ := P.pair

  have := P.finite
  have : CompactSpace G := isCompact_iff_compactSpace.mp
    (G.isClosed_of_isOpen hG).isCompact
  obtain ⟨hs,hle⟩ := le_redSpan e S ha hS
  obtain ⟨ht,hle'⟩ := le_redSpan f T hb hT
  refine ⟨hs, ht, (Nat.add_le_add hle hle').trans ?_⟩
  rw [show (G.index+2) * finrank ℚ_[p] V = finrank (ZMod p) (ι → chars G) by
    simp [e.finrank_eq, Module.finrank_pi_fintype, P.dim, mul_comm]]
  refine dim_orth (scalar L) ?_ _ _ ?_
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    funext i
    apply Subtype.ext
    apply hnd _ (x i).prop
    intro y hy
    let z := Pi.single (M:=fun _ : ι => chars G) i ⟨y,hy⟩
    have hz : L (fun g h => ∑ i, (x i).val g * (z i).val h) = 0 :=
      LinearMap.congr_fun hx z
    refine Eq.trans (congrArg L ?_) hz
    funext g h
    rw [Finset.sum_eq_single i]
    · simp [z]
    · intro b _ h
      simp [z,h]
    · simp
  rintro x ⟨x',hx,hxi,hx'⟩ y ⟨y',hy,hyi,hy'⟩
  obtain ⟨b,hb',hd⟩ := hST _ hx _ hy

  have hred (g h : G) : ‖d b g h‖ ≤ 1 ∧
      red (d b g h) = ∑ i, (x i).val g * (y i).val h := by
    rw [hd,hp]
    obtain ⟨hs,he⟩ := red_sum Finset.univ (fun i => e (x' g) i * f (B g (y' h)) i) fun i => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb _ (hyi h) g i).1).trans (hxi g i)
    refine ⟨hs, he.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    have hi := hb _ (hyi h) g i
    rw [red_mul (hxi g i) hi.1, hi.2, hx', hy']
  obtain ⟨c,hc,hci,hcd⟩ := saturate h0 P b hb' fun _ _ => (hred ..).1
  refine Eq.trans ?_ (hL _ (app_continuous hc hci))
  change L (fun g h => _) = _
  refine congrArg L ?_
  funext g h
  rw [← (hred g h).2, ← hcd]
  exact (norm_red_d h0 c hci g h).2

/-! ### Shrinking to an open subgroup -/

lemma eventually_tiny [Fintype ι] (e : V ≃ₗ[ℚ_[p]] (ι → ℚ_[p]))
    (A : G → V → V) (hc : Continuous (Function.uncurry A)) (h1 : ∀ v, A 1 v = v) :
    ∀ᶠ g : G in nhds 1, ∀ v, (∀ i, ‖e v i‖ ≤ 1) → ∀ i,
      ‖e (A g v) i‖ ≤ 1 ∧ red (e (A g v) i) = red (e v i) := by
  let s : Set (ι → ℚ_[p]) := Metric.closedBall 0 1
  let t := {x : G × (ι → ℚ_[p]) | dist (e (A x.1 (e.symm x.2))) x.2 < 1}
  have ht : IsOpen t :=
    isOpen_lt
      ((e.continuous_of_finiteDimensional.comp
        (hc.comp (continuous_fst.prodMk
          (e.symm.continuous_of_finiteDimensional.comp continuous_snd)))).dist continuous_snd)
      continuous_const
  have hs : ({1} : Set G) ×ˢ s ⊆ t := by
    rintro ⟨g,v⟩ ⟨(rfl : g = 1),-⟩
    simp [t,h1]
  obtain ⟨u,w,hu,-,h1u,hw,hi⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall ..) ht hs
  filter_upwards [hu.mem_nhds (h1u (Set.mem_singleton 1))] with g hg
  intro v hv i
  have hs' : e v ∈ s := by simpa [s, pi_norm_le_iff_of_nonneg zero_le_one]

  have ht' : (g,e v) ∈ t := hi ⟨hg,hw hs'⟩
  simp only [t, Set.mem_ofPred, LinearEquiv.symm_apply_apply] at ht'
  have hd := (dist_le_pi_dist _ _ i).trans_lt ht'
  rw [dist_eq_norm] at hd
  have ha := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd.le (hv i))
  rw [sub_add_cancel] at ha
  exact ⟨ha,(red_eq ha (hv i)).mpr hd⟩

theorem exists_inequality [Residual] (hG : IsOpen (G : Set (GQp p)))
    (A : G → V → V) (B : G → U → U)
    (hca : Continuous (Function.uncurry A)) (hcb : Continuous (Function.uncurry B))
    (ha : ∀ v, A 1 v = v) (hb : ∀ v, B 1 v = v)
    (pair : V →ₗ[ℚ_[p]] U →ₗ[ℚ_[p]] ℚ_[p]) (hp : Function.Injective pair)
    (hd : finrank ℚ_[p] V = finrank ℚ_[p] U) :
    ∃ H : OpenNormalSubgroup (GQp p), ∃ h : H.toSubgroup ≤ G,
      Inequality H.toSubgroup (A ∘ Subgroup.inclusion h) (B ∘ Subgroup.inclusion h) pair := by
  let b := finBasis ℚ_[p] U
  let e := (LinearEquiv.ofBijective pair
    ⟨hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa)).mp hp⟩).trans
    b.dualBasis.equivFun

  have hp' (v : V) (u : U) : pair v u = ∑ i, e v i * b.equivFun u i := by
    simp only [e, LinearEquiv.trans_apply, Basis.equivFun_apply, Basis.dualBasis_repr]
    conv_lhs => arg 2; rw [← b.sum_repr u]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
    rfl
  have ht := (eventually_tiny e A hca ha).and (eventually_tiny b.equivFun B hcb hb)
  rw [nhds_subtype] at ht
  obtain ⟨s,hs,h⟩ := ht
  have hc : {g | PadicInt.toZMod (cyc p g).val = 1} ∈ nhds 1 := by
    have hcp := app_continuous (continuous_subtype_val.comp
      ((Units.continuous_val (M := ℤ_[p])).comp (continuous_cyc p))) (fun g => (cyc p g).val.prop)
    have hc' : Continuous (fun g : GQp p => PadicInt.toZMod (cyc p g).val) :=
      hcp.congr fun g => red_coe (cyc p g).val
    exact hc'.continuousAt ((isOpen_discrete {1}).mem_nhds (by simp))
  obtain ⟨w,hw,hwo,h1w⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hc (Filter.inter_mem (hG.mem_nhds G.one_mem) hs))
  obtain ⟨H,hH'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hwo h1w
  have hH := Set.Subset.trans hH' hw
  refine ⟨H, (fun g hg => (hH hg).2.1), inequality_of_tiny H.isOpen
    (fun g hg => (hH hg).1) ?_ ?_ hp'⟩
  · intro v hv g
    exact (h (a := ⟨g,(hH g.prop).2.1⟩) (hH g.prop).2.2).1 _ hv
  · intro v hv g
    exact (h (a := ⟨g,(hH g.prop).2.1⟩) (hH g.prop).2.2).2 _ hv
