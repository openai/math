module

public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.URep.Pullback
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.FRep.NoSmall
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Common compact quotient

P6 `ze:level`. For the subcategory assertion we argue with characters peaking at
the subgroup, avoiding full Stone-Weierstrass.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes

open Function _root_.MeasureTheory Topology Filter TopologicalSpace
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G]

@[expose] public section

/-- Full replete tensor subcategory, additively closed including subobjects. -/
structure TensorFamily (G : Type*) [Group G] [TopologicalSpace G] where
  mem : URep.Class G → Prop
  one : mem 1
  add_iff {X Y} : mem (X + Y) ↔ mem X ∧ mem Y
  mul {X Y} : mem X → mem Y → mem (X * Y)
  dual {X} : mem X → mem X.dual

namespace TensorFamily

variable (F : TensorFamily G)

def kernel : Subgroup G :=
  ⨅ (X : URep.Class G) (_ : F.mem X), X.ρ.ker

instance : F.kernel.Normal where
  conj_mem x h g := by
    simp only [kernel, Subgroup.mem_iInf] at *
    exact fun X hX => X.ρ.normal_ker.conj_mem x (h X hX) g

def projection : G →ₜ* G ⧸ F.kernel :=
  ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩

end TensorFamily
end

namespace TensorFamily

open MeasureTheory.Langlands

variable (F : TensorFamily G) (X Y : URep.Class G)

open Matrix in
lemma ker_re (V : URep G) (g : G) :
    g ∈ V.ρ.ker ↔ (V.char g).re = V.dim := by
  change V.ρ g = 1 ↔ (V.ρ g).trace.re = V.dim
  constructor
  · intro h; simp [h]
  · intro h
    open scoped ComplexOrder in
      rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff]
    have hu : (V.ρ g)ᴴ * V.ρ g = 1 := (V.unitary g).1
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, hu, one_mul, mul_one,
      trace_sub, trace_sub, trace_one, trace_conjTranspose, trace_sub, trace_one]
    apply Complex.ext <;> simp [h]

lemma ker (g : G) : g ∈ X.ρ.ker ↔ (X.char g).re = X.dim := ker_re X.urep g

lemma re_le (g : G) : (X.char g).re ≤ X.dim :=
  (Complex.re_le_norm _).trans (X.norm_char_le g)

lemma ker_add : (X + Y).ρ.ker = X.ρ.ker ⊓ Y.ρ.ker := by
  ext g
  rw [Subgroup.mem_inf, ker, ker, ker]
  simp only [URep.Class.char_add, Pi.add_apply, Complex.add_re,
    URep.Class.dim_add, Nat.cast_add]
  constructor
  · have := re_le X g
    have := re_le Y g
    intro h; constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

lemma kernel_le (h : F.mem X) : F.kernel ≤ X.ρ.ker :=
  iInf₂_le X h

lemma fit [CompactSpace G] (U : Set G) (hU : IsOpen U)
    (hk : (F.kernel : Set G) ⊆ U) :
    ∃ V : URep.Class G, F.mem V ∧ (V.ρ.ker : Set G) ⊆ U := by
  let t (V : {V // F.mem V}) : Set G := V.val.ρ.ker
  have : Nonempty {V // F.mem V} := ⟨⟨_, F.one⟩⟩
  obtain ⟨V, hV⟩ := hU.isClosed_compl.isCompact.elim_directed_family_closed t
    (fun V => isClosed_eq V.val.urep.continuous_ρ continuous_const)
    (Set.disjoint_left.mpr fun x hx h => hx <| hk (by
      simp only [SetLike.mem_coe, kernel, Subgroup.mem_iInf]
      exact fun V hV => Set.mem_iInter.mp h ⟨V, hV⟩))
    (fun V W => by
      refine ⟨⟨_, F.add_iff.mpr ⟨V.property, W.property⟩⟩, ?_⟩
      simp [t, ker_add])
  exact ⟨V, V.property, fun x hx => by
    by_contra h
    exact Set.disjoint_left.mp hV h hx⟩

lemma zero : F.mem 0 := (F.add_iff.mp (show F.mem (0 + 1) by simpa using F.one)).1

def ring : Subsemiring (URep.Class G) where
  carrier := {X | F.mem X}
  add_mem' h k := F.add_iff.mpr ⟨h, k⟩
  zero_mem' := F.zero
  one_mem' := F.one
  mul_mem' := F.mul

lemma re_lower (g : G) : -(X.dim : ℝ) ≤ (X.char g).re :=
  (abs_le.mp ((Complex.abs_re_le_norm _).trans (X.norm_char_le g))).1

variable [IsTopologicalGroup G] [CompactSpace G]

section
variable [MeasurableSpace G] [BorelSpace G]

local notation "μ" => haarProb G

/-- High powers of p concentrate on its maximizing set. -/
lemma peak {p f : G → ℝ} (hp : Continuous p) (hf : Continuous f)
    (hn : ∀ g, 0 ≤ p g) (hp1 : 0 < p 1)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hb : ∀ g, -C ≤ f g)
    (hw : ∀ g, p 1 ≤ p g → δ < f g)
    (horth : ∀ n : ℕ, (∫ g, f g * p g ^ n ∂μ) = 0) : False := by
  let B := {g | f g ≤ δ}
  obtain ⟨t, ht, ht1, hcut⟩ : ∃ t, 0 ≤ t ∧ t < p 1 ∧ ∀ g ∈ B, p g ≤ t := by
    by_cases h : B.Nonempty
    · obtain ⟨g, hg, hmax⟩ :=
        (isClosed_le hf continuous_const).isCompact.exists_isMaxOn h hp.continuousOn
      exact ⟨_, hn g, lt_of_not_ge (fun h' => (hw g h').not_ge hg), fun _ hg => hmax hg⟩
    · exact ⟨0, le_rfl, hp1, fun g hg => (h ⟨g, hg⟩).elim⟩
  obtain ⟨s, hts, hs1⟩ := exists_between ht1
  have hs := ht.trans_lt hts
  let V := {g | s < p g}
  have hV : IsOpen V := isOpen_lt continuous_const hp
  have hpos : 0 < (μ).real V := ENNReal.toReal_pos (hV.measure_pos _ ⟨1, hs1⟩).ne' (measure_ne_top _ _)
  obtain ⟨n, hlt⟩ : ∃ n : ℕ, C * t ^ n < (μ).real V * (δ * s ^ n) := by
    have hlim : Tendsto (fun n => C * (t / s) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hs).mpr hts)).const_mul C
    obtain ⟨n, h⟩ := (hlim.eventually (gt_mem_nhds (mul_pos hpos hδ))).exists
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hs n), mul_assoc] at h
    exact ⟨n, h⟩
  have hi : Integrable (fun g => f g * p g ^ n) μ :=
    (hf.mul (hp.pow n)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h : (∫ g, V.indicator (fun _ => δ * s ^ n) g ∂μ) ≤
      ∫ g, f g * p g ^ n + C * t ^ n ∂μ := by
    apply integral_mono ((integrable_const _).indicator hV.measurableSet) (hi.add (integrable_const _))
    intro g
    simp only [Pi.add_apply]
    by_cases hg : f g ≤ δ
    · have hpg := hcut g hg
      rw [Set.indicator_of_notMem (show g ∉ V from (hpg.trans hts.le).not_gt)]
      rw [← neg_le_iff_add_nonneg]
      calc
        -(C * t ^ n) ≤ -(C * p g ^ n) := by have := hn g; gcongr
        _ ≤ f g * p g ^ n := by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (hn _) _)
    have hfg := le_of_not_ge hg
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    by_cases hv : g ∈ V
    · rw [Set.indicator_of_mem hv]
      exact mul_le_mul hfg (pow_le_pow_left₀ hs.le (le_of_lt hv) _)
        (by positivity) (hδ.le.trans hfg)
    · rw [Set.indicator_of_notMem hv]
      exact mul_nonneg (hδ.le.trans hfg) (pow_nonneg (hn _) _)
  rw [integral_indicator hV.measurableSet, setIntegral_const, smul_eq_mul,
    integral_add hi (integrable_const _), horth, integral_const] at h
  exact hlt.not_ge (by simpa using h)

lemma int_char : Integrable (fun g => X.char g * conj (Y.char g)) μ :=
  (X.continuous_char.mul Y.continuous_char.star).integrable_of_hasCompactSupport
    (.of_compactSpace _)

lemma orth (u : UDual G) (hu : ¬ F.mem u.val) (hX : F.mem X) :
    ∫ g, u.val.char g * conj (X.char g) ∂μ = 0 := by
  classical
  induction X using URep.Class.induction with
  | zero => simp
  | step v Y ih =>
    obtain ⟨hv, hY⟩ := F.add_iff.mp hX
    simp only [URep.Class.char_add, Pi.add_apply, map_add, mul_add]
    rw [integral_add (int_char _ _) (int_char _ _), ih hY, add_zero]
    exact (u.char_orthonormal v).trans (ite_eq_right (by rintro rfl; contradiction))


lemma simple (u : UDual G) (h : F.kernel ≤ u.val.ρ.ker) : F.mem u.val := by
  by_contra hu
  let d : ℝ := u.val.dim
  have hd : 0 < d := Nat.cast_pos.mpr u.dim_pos
  obtain ⟨V, hV, hcut⟩ := F.fit {g | d / 2 < (u.val.char g).re}
    (isOpen_lt continuous_const (Complex.continuous_re.comp u.val.continuous_char))
    (fun g hg => show d / 2 < _ by rw [(ker u.val g).mp (h hg)]; exact half_lt_self hd)
  let m := V.dim + V.dim + 1
  let Z := V + V.dual + (m : URep.Class G)
  have hZ : F.mem Z := F.add_iff.mpr
    ⟨F.add_iff.mpr ⟨hV, F.dual hV⟩, natCast_mem F.ring _⟩
  let p g := 2 * (V.char g).re + m
  have hp g : Z.char g = p g := by
    have : (m : URep.Class G).char = (m : G → ℂ) :=
      map_natCast (URep.Class.charHom G) m
    simp [Z, this, p, V.char_inv, Complex.add_conj]
  refine peak (p := p) ?_ (Complex.continuous_re.comp u.val.continuous_char) ?_ ?_
    (half_pos hd) hd (re_lower _) ?_ ?_
  · exact (continuous_const.mul (Complex.continuous_re.comp V.continuous_char)).add continuous_const
  · intro g; simp only [p, m, Nat.cast_add, Nat.cast_one]; linarith [re_lower V g]
  · simp only [p, m, URep.Class.char_one_group, Complex.natCast_re]
    positivity
  · intro g hg
    simp only [p, URep.Class.char_one_group, Complex.natCast_re] at hg
    exact hcut ((ker V g).mpr ((re_le V g).antisymm (by linarith)))
  · intro n
    have hi := integral_re (int_char u.val (Z ^ n))
    rw [F.orth _ u hu (F.ring.pow_mem hZ n)] at hi
    simpa [hp, ← Complex.ofReal_pow] using hi

end

/-- The common kernel determines the family. -/
public theorem mem_iff_kernel_le :
    F.mem X ↔ F.kernel ≤ X.ρ.ker := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  refine ⟨F.kernel_le X, ?_⟩
  induction X using URep.Class.induction with
  | zero => exact fun _ => F.zero
  | step u X ih =>
    rw [F.add_iff, ker_add, le_inf_iff]
    exact fun h => ⟨F.simple u h.1, ih h.2⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ker_cl (V : URep G) : V.cl.ρ.ker = V.ρ.ker := by
  ext g
  rw [ker, ker_re, V.char_cl, V.dim_cl]

variable (V : URep G) (N : Subgroup G) [N.Normal]

def descend (h : N ≤ V.ρ.ker) : URep (G ⧸ N) where
  dim := V.dim
  ρ := QuotientGroup.lift N V.ρ h
  continuous_ρ := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr V.continuous_ρ
  unitary g := QuotientGroup.induction_on g V.unitary


/-- Exact pullback characterization. -/
public theorem members : F.mem V.cl ↔ ∃ W, URep.comp W F.projection = V := by
  rw [F.mem_iff_kernel_le, ker_cl]
  constructor
  · intro h
    exact ⟨descend V F.kernel h, rfl⟩
  · rintro ⟨W, rfl⟩ g hg
    have : F.projection g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    change W.ρ (F.projection g) = 1
    rw [this, map_one]

lemma ker_lie :
    IsCompactLie (G ⧸ V.ρ.ker) := by
  let W := descend V V.ρ.ker le_rfl
  obtain ⟨U, hu, h⟩ := W.isContinuous_rep.exists_small
  have : IsLie (G ⧸ V.ρ.ker) := by
    refine ⟨U, hu, fun S hS => S.eq_bot_iff_forall.mpr ?_⟩
    intro g hg
    have hk : W.act g = W.act 1 := by rw [map_one]; exact h S hS hg
    have he : W.ρ g = W.ρ 1 :=
      (Matrix.toLpLinAlgEquiv 2).injective hk
    rw [map_one] at he
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ g
    exact (QuotientGroup.eq_one_iff x).mpr he
  exact IsLie.isCompactLie _

def point : LieQuotient G :=
  ⟨V.ρ.ker, inferInstance, ker_lie V⟩

private theorem sequence [SecondCountableTopology G] :
    ∃ q : ℕ → LieQuotient G, Monotone q ∧
      (∀ i, F.kernel ≤ (q i).kernel) ∧
      ∀ r : LieQuotient G, F.kernel ≤ r.kernel → ∀ᶠ i in atTop, r ≤ q i := by
  obtain ⟨U, hU, hb⟩ := (nhds_basis_opens (1 : G ⧸ F.kernel)).exists_antitone_subbasis
  choose Z hZ hfit using fun i =>
    F.fit (F.projection ⁻¹' U i) ((hU i).2.preimage (map_continuous _))
      (fun g hg => show F.projection g ∈ U i by
        rw [show F.projection g = 1 from (QuotientGroup.eq_one_iff g).mpr hg]
        exact (hU i).1)
  let p i := point (Z i).urep
  let q : ℕ → LieQuotient G :=
    Nat.rec (p 0) (fun i prev => prev ⊔ p (i + 1))
  have hm : Monotone q := monotone_nat_of_le_succ fun _ => le_sup_left
  have hp (i) : F.kernel ≤ (p i).kernel := F.kernel_le _ (hZ i)
  refine ⟨q, hm, fun i => ?_, fun r hr => ?_⟩
  · induction i with
    | zero => exact hp 0
    | succ i ih =>
      change F.kernel ≤ (q i ⊔ p _).kernel
      rw [LieQuotient.kernel_sup]
      exact le_inf ih (hp _)
  · obtain ⟨D, hD, hn⟩ := IsLie.nss (G := r.G)
    let f := QuotientGroup.lift F.kernel r.proj.toMonoidHom (hr.trans r.ker_proj.ge)
    have hf : Continuous f :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (map_continuous r.proj)
    obtain ⟨i, hi⟩ := hb.mem_iff.mp
      (hf.continuousAt.preimage_mem_nhds (by simpa using hD))
    have he : (p i).kernel.map r.proj.toMonoidHom = ⊥ := by
      apply hn
      rintro _ ⟨x, hx, rfl⟩
      exact hi (hfit i hx)
    have hle : r ≤ p i := fun x hx =>
      (r.proj_eq_one x).mp (show _ ∈ (⊥ : Subgroup r.G) by rw [← he]; exact ⟨x, hx, rfl⟩)
    have hpi : p i ≤ q i := by
      cases i with
      | zero => exact le_rfl
      | succ i => exact le_sup_right
    filter_upwards [eventually_ge_atTop i] with j hij
    exact hle.trans (hpi.trans (hm hij))

/-- Increasing cofinal sequence in Lie quotients killing the common kernel,
with prescribed members at the first level. Factoring expressed by kernel
inclusion; cf. the proof of `members`. -/
public theorem cofinal [SecondCountableTopology G]
    (s : Finset (URep G)) (hs : ∀ V ∈ s, F.mem V.cl) :
    ∃ q : ℕ → LieQuotient G, Monotone q ∧
      (∀ i, F.kernel ≤ (q i).kernel) ∧
      (∀ r : LieQuotient G, F.kernel ≤ r.kernel → ∀ᶠ i in atTop, r ≤ q i) ∧
      ∀ V ∈ s, (q 0).kernel ≤ V.ρ.ker := by
  obtain ⟨q, hm, hq, h⟩ := F.sequence
  have hae : ∀ᶠ i in atTop, ∀ V ∈ s, (q i).kernel ≤ V.ρ.ker := by
    rw [eventually_all_finset]
    intro V hV
    have hk := F.kernel_le _ (hs V hV)
    rw [ker_cl] at hk
    exact h (point V) hk
  obtain ⟨n, hn⟩ := hae.exists
  refine ⟨fun i => q (n + i), fun _ _ hij => hm (Nat.add_le_add_left hij _),
    fun _ => hq _, fun r hr => ?_, hn⟩
  filter_upwards [h r hr] with i hi
  exact hi.trans (hm (Nat.le_add_left _ _))

end TensorFamily

section

variable {Z Q V H : Type*} [Group Z] [Group Q]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]

/-- Fixed-level assertion of P6 `ze:level`, for a general level projection `q`
(in particular ℝ × K → ℝ × K/N) with a set-theoretic section. Multiplicity
spaces are realized by actual operators, so this equality uses the same
Hilbert-Schmidt metric and commutes with refinements. The quotient action
on fixed vectors is tested using arbitrary lifts. -/
public theorem fixed_hom (q : Z →* Q) (s : Q → Z) (hs : RightInverse s q)
    (ρ : Q →* Module.End ℂ V) (σ : Z →* Module.End ℂ H) :
    {f : V →ₗ[ℂ] H | ∀ g v, f (ρ (q g) v) = σ g (f v)} =
    {f | (∀ g ∈ q.ker, ∀ v, σ g (f v) = f v) ∧
      ∀ h v, f (ρ h v) = σ (s h) (f v)} := by
  ext f
  constructor
  · intro hf
    refine ⟨fun g hg v => ?_, fun h v => ?_⟩
    · rw [← hf, show q g = 1 from hg, map_one]; rfl
    · rw [← hf, hs]
  · rintro ⟨hk, hf⟩ g v
    have h := hk ((s (q g))⁻¹ * g) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]) v
    calc
      _ = σ (s (q g)) (f v) := hf _ _
      _ = σ g (f v) := by
        nth_rw 1 [← h]
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

end

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes
