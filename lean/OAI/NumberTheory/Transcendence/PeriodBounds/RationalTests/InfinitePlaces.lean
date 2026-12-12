module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.FinitePlaces
import all OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Kernel

/-!
## Making thermal prices at infinity

We show that the thermal rules (`Thermal`) already follow
from a short list of the individual rules in *Arithmetic estimates* A.1.
Toward recovering the ordinary sum bound with
soft parameter `width s + t`:

* `flake`: compressing many terms into few, assuming
  a shuffle bound; generic, we'll also use with caps.

Solution module (keep out of TR).

Modified adaptation from
`Schanuel.ThermalPrice.Defs`, `Schanuel.ThermalPrice.Words`, `Schanuel.ThermalPrice.Kernel` and `Schanuel.ThermalPrice.SharpBounds`.
Use private import to avoid duplicating the short supply
approximation theory; cannot directly use `Lens` here
(it would require also solving randomized `Transform`s).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}
open Filter Topology

section Compress

/-- Shuffle bound: price of a sum of copies is at most
the number of copies times a single price (all in
`1/w` units). Written after raising both sides to w. -/
def Shuffle (L : Layout Plane X) (P : (X → K) → ℝ) (w : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (x : X → K) (y : I → X → K),
    (∀ i, ∃ e : Equiv.Perm X, L.Local L e ∧ y i = x ∘ e) →
    P (∑ i, y i) ≤ (Fintype.card I : ℝ) ^ w * P x

/-- Compression to few terms by word types. -/
lemma flake [Fintype I] [DecidableEq I] {w : ℝ} (hw : 0 < w)
    (L : Layout Plane X) (x : I → X → K) (n : ℕ)
    (p : (X → K) → ℝ) (pn : ∀ z, 0 ≤ p z)
    (P : ((Fin n → X) → K) → ℝ) (nn : ∀ z, 0 ≤ P z) (zero : P 0 = 0)
    (prod : ∀ z : Fin n → X → K, P (tpi z) = ∏ i, p (z i))
    (shuffle : Shuffle (L.pow n) P w) :
    ∃ y : (I → Fin (n+1)) → (Fin n → X) → K,
      tpow (∑ i, x i) n = ∑ a, y a ∧
      ∑ a, P (y a) ^ w⁻¹ ≤ (∑ i, p (x i) ^ w⁻¹) ^ n := by
  let z (f : Fin n → I) := tpi (fun j => x (f j))
  let T a := {f : Fin n → I // wordType f = a}
  let y a := ∑ f : T a, z f.val
  refine ⟨y, ?_, ?_⟩
  · unfold y T
    rw [Fintype.sum_fiberwise wordType z]
    ext
    simp [z, Fintype.prod_sum]
  have pool : (∑ i, p (x i) ^ w⁻¹) ^ n = ∑ f, P (z f) ^ w⁻¹ := by
    have h (f : Fin n → I) : ∏ j, p (x (f j)) ^ w⁻¹ = P (z f) ^ w⁻¹ := by
      rw [Real.finsetProd_rpow _ _ (fun _ _ => pn _), ← prod]
    rw [Finset.sum_congr rfl (fun f _ => (h f).symm),
      ← Fintype.prod_sum (fun (_ : Fin n) i => p (x i) ^ w⁻¹)]
    simp
  rw [pool, ← Fintype.sum_fiberwise wordType (fun f => P (z f) ^ w⁻¹)]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases isEmpty_or_nonempty (T a) with hem|hne
  · simp [y, zero, Real.zero_rpow (inv_pos.mpr hw).ne']
  obtain ⟨f,hf⟩ := Finite.exists_min (fun f : T a => P (z f.val) ^ w⁻¹)
  refine (Real.rpow_le_rpow (nn _) (shuffle (z f.val) (fun g : T a => z g.val) ?_)
    (inv_pos.mpr hw).le).trans ?_
  · intro g
    obtain ⟨e,he⟩ := perm_of_wordType_eq (f.property.trans g.property.symm)
    refine ⟨Equiv.arrowCongr e.symm (Equiv.refl _), (fun _ _ _ h j => h _), ?_⟩
    symm
    funext i
    change (∏ j, x (f.val j) (i (e j))) = ∏ j, x (g.val j) (i j)
    exact Fintype.prod_equiv e _ _ (by intro; simp only [he])
  · rw [Real.mul_rpow (by positivity) (nn _), Real.rpow_rpow_inv (by positivity) hw.ne',
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun g _ => hf g)

end Compress

open scoped Matrix.Norms.L2Operator

namespace FilteredBounds

variable {B : ConicProfile K} {σ : K →+* ℂ} {t : ℝ} {q : Slip ℂ} {s : Finset Plane}
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype I]
variable {LX : Layout Plane X} {LY : Layout Plane Y}
variable (F : FilteredBounds B σ t q)
include F

lemma pow (L : Layout Plane X) (x) (n : ℕ) :
    q.ρ (L.pow n) (tpow x n) = q.ρ L x ^ n := by simp [tpow, Layout.pow, F.prod]

-- Adapting Lens.short, with field transfer
private lemma short (hL : (LX.prod LY).supp ⊆ s)
    {M : Matrix X Y ℂ} {a b d : ℝ}
    (h : ShortSupply (LX.prod LY) (vec M) a d) (hb : Op M b) (y) :
    q.ρ LX (M *ᵥ y) ≤ 2 ^ (a + B.z.overhead s * d) * b ^ t * q.ρ LY y := by
  let e := B.incl.rangeRestrictFieldEquiv
  have hd : DenseRange (σ.comp e.symm.toRingHom) :=
    Dense.mono (by rintro _ ⟨z,rfl⟩; exact ⟨e z, by simp⟩) F.dense
  obtain ⟨g,hg,p⟩ := short_approx B.tight.good hd hL h
  let A n : Matrix X Y K := Matrix.of fun i j => e.symm (g n (i,j))
  have boundA n : B.ρ (LX.prod LY) (vec (A n)) ≤ 2 ^ (a + B.z.overhead s * d) := by
    have agree : B.incl ∘ vec (A n) = B.incl.fieldRange.subtype ∘ g n :=
      funext fun i => congrArg Subtype.val (e.apply_symm_apply (g n i))
    rw [ConicProfile.ρ, agree]
    exact p n
  have ha : Tendsto (fun n => (A n).map σ) atTop (𝓝 M) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hg (i,j)
  have bound : ‖M‖ ^ t ≤ b ^ t :=
    Real.rpow_le_rpow (norm_nonneg _) ((op_iff ..).mp hb) F.tpos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (by positivity)) (F.nn ..))
  refine le_of_tendsto_of_tendsto'
    ((((F.cont LX).comp (continuous_id.matrix_mulVec
      (continuous_const (y := y)))).tendsto M).comp ha)
    ((tendsto_const_nhds.mul (ha.norm.rpow_const (Or.inr F.tpos.le))).mul tendsto_const_nhds)
    fun n => ?_
  exact (F.kernel LX LY (A n) y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (boundA n) (by positivity)) (F.nn ..))

-- As Lens.kernel
lemma melt {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hb : Op M b) (y) :
    q.ρ LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * q.ρ LY y := by
  let s := LX.finite_supp.toFinset ∪ LY.finite_supp.toFinset
  let d := B.z.overhead s
  have cs : Continuous (fun ε : ℝ => 2 ^ (a + ε + d * ε) * b ^ t * q.ρ LY y) := by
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
  exact F.short (M := N) sup (g.pull loc) op _

lemma shuffle (hL : LX.supp ⊆ s) : Shuffle LX (q.ρ LX) (width s + t) := by
  intro J _ _ x y h
  choose e hl he using h
  let M (i) := policy ℂ (e i)
  have op : Op (∑ i, M i) (Fintype.card J) := by
    simpa using Op.sum Finset.univ (fun i _ => Op.policy (e i).injective)
  have supply : ShortSupply (LX.prod LX) (vec (∑ i, M i)) 0 (bits J) :=
    ⟨J, inferInstance, fun i => vec (M i), by rw [rpow_bits],
      fun i => (policy_pure (hl i)).supply, by ext; simp [vec, Matrix.sum_apply]⟩
  have ok : (∑ i, M i) *ᵥ x = ∑ i, y i := by
    simp [Matrix.sum_mulVec, M, policy_apply, he]
  have k := F.short (supports_prod hL hL) supply op x
  rwa [ok, B.tight.overhead, zero_add, mul_comm (width s), Real.rpow_mul (by positivity),
    rpow_bits, ← Real.rpow_add (by positivity)] at k

lemma channel {M : Matrix X Y ℂ} {b}
    (hm : (LX.prod LY).Pure (vec M)) (hb : Op M b) (y) :
    q.ρ LX (M *ᵥ y) ≤ b ^ t * q.ρ LY y := by simpa using F.melt hm.tp hb y

lemma coarse [Nonempty I] (hs : s.Nonempty) (hL : LX.supp ⊆ s) (x : I → X → ℂ) :
    let w := width s + t
    q.ρ LX (∑ i, x i) ^ w⁻¹ ≤
      (Fintype.card I : ℝ) ^ (s.card * t * w⁻¹) * ∑ i, q.ρ LX (x i) ^ w⁻¹ := by
  have ht := F.tpos
  have hwn := OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_nonneg s
  dsimp only
  rw [Real.rpow_mul (by positivity), Real.rpow_mul (by positivity)]
  refine meld (by positivity) (by positivity) F.nn ?_ ?_ ?_ hL x
  · intro Y _ _ _ N f hf hi y
    simpa using F.channel (policy_transpose_pure hf) (Op.policy hi).transpose y
  · refine F.channel (policy_transpose_pure (LX.local_fst _)) (Op.transpose ?_)
    refine Op.of_sq (by positivity) fun y => ?_
    let k := Fintype.card (s → I)
    have p : (Fintype.card I : ℝ) ^ (s.card : ℝ) = k := by simp [k]
    rw [policy_apply, p]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (k : ℝ) ≤ (k : ℝ) ^ 2 from le_self_pow₀
        (by exact_mod_cast Fintype.card_pos) (by decide)) (sq_nonneg _))
    simp [eu_sq, Fintype.sum_prod_type, k, ← Finset.mul_sum]
  · intro Y _ _ N hN y block
    exact cool_more (a := width s + t/2) (by positivity) (by linarith)
      (F.nn ..) (fun _ => F.nn ..) (F.direct block hs hN).le

lemma sum (hs : s.Nonempty) (hL : LX.supp ⊆ s) (x : I → X → ℂ) :
    let w := width s + t
    q.ρ LX (∑ i, x i) ^ w⁻¹ ≤ ∑ i, q.ρ LX (x i) ^ w⁻¹ := by
  intro w
  have hw : 0 < w := add_pos_of_nonneg_of_pos (OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_nonneg s) F.tpos
  have hc : 0 ≤ (s.card : ℝ) * t * w⁻¹ := by have := F.tpos; positivity
  refine Profile.le_of_slow I
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (F.nn ..) _) hc fun n => ?_
  have hLn := (LX.supp_pow n).trans hL
  obtain ⟨y,eq,h⟩ := flake hw LX x n _ (F.nn LX) _ (F.nn (LX.pow n)) (F.zero _)
    (F.prod (fun _ => LX)) (F.shuffle hLn)
  rw [Profile.pow_rpow_comm (F.nn ..), ← F.pow, eq, mul_comm _ (bits _),
    Real.rpow_mul (by positivity), rpow_bits]
  exact (F.coarse hs hLn y).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    (mul_comm ..))

/-- Thus it already is a thermal price. -/
theorem thermal :
    ∃ P : Thermal t, ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) x,
      P.ρ L x = q.ρ L x := by
  refine ⟨⟨F.tpos, q.ρ, F.nn, F.pos, F.zero, F.smul, F.cont, F.prod,
    F.melt, ?_, F.direct⟩, fun _ _ => rfl⟩
  intro X _ _
  cases nonempty_fintype X
  exact F.sum

end FilteredBounds

theorem vesselActs : VesselActs where
  clay_apply σ dense iso t := ⟨clay σ dense iso t, fun P L x => clay_apply σ dense iso t P L x⟩
  knead := @ThermalConstraints.thermal
  glaze := @FilteredBounds.thermal

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
