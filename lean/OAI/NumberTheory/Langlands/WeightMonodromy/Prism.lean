module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Activation
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI
public import OAI.ArithmeticGeometry.Langlands.IntegerMap

/-!
# First jets and ordinary windows

Finite interface: prism law relating order-one jets to W3.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open MT NumberField Analysis.Langlands.Square EN

variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

namespace MT.Sample

variable {F : Type} [Field F] [NumberField F]

/-- Reduction to the n-th precision (n=0 for residue). -/
def remOf (τ : F →+* Cp p) (n : ℕ) :=
  (Ball.proj p n).comp (integerMap τ)

open ArithmeticIntersections

/-- The image of a field's integers at the given precision. -/
def ofField (τ : F →+* Cp p) (n : ℕ) : Sample p n where
  subring := (remOf τ n).range
  small := by
    let z := digitMod p (n + 1)
    have hz : ((z : ℕ) : Ball p n) = 0 := by
      rw [← map_natCast (Ball.reduce p (Nat.le_succ n))]
      rw [show (z : ℕ) = p^(n+1) from rfl, Nat.cast_pow, Ball.mod_zero (Nat.zero_lt_succ _), map_zero]
    exact Set.finite_coe_iff.mpr <| (Set.finite_range
      (OKMod.lift F z (remOf τ n) hz)).subset (fun _ ⟨x,hx⟩ => ⟨OKMod.mk F z x, hx⟩)

def refract (τ : F →+* Cp p) (n : ℕ) : 𝓞 F →+* ofField τ n :=
  (ofField τ n).codRestrict (remOf τ n) fun x => ⟨x,rfl⟩

variable (τ : F →+* Cp p)

@[simp] lemma embed_refract (n) (x) :
    (ofField τ n).embed (refract τ n x) = Ball.proj p n (integerMap τ x) := rfl

lemma refract_surjective (n) : Function.Surjective (refract τ n) :=
  fun y => let ⟨x, hx⟩ := (ofField τ n).mem y; ⟨x, (ofField τ n).injective hx⟩

@[simp] lemma down_ofField (h : m ≤ n) : (ofField τ n).down h = ofField τ m := by
  ext b
  rw [mem_down, (refract_surjective τ n).exists]
  simp only [embed_refract, Ball.reduce_proj]; rfl

lemma refract_eq_zero (hn : 0 < n) (x) :
    refract τ n x = 0 ↔ Deep p (τ x) n := by
  rw [← (ofField τ n).injective.eq_iff, map_zero, embed_refract, Ball.zero_iff hn]; rfl

lemma refract_eq_zero_zero (x) :
    refract τ 0 x = 0 ↔ ‖τ x‖ < 1 := by
  rw [← (ofField τ 0).injective.eq_iff, map_zero, embed_refract, Ball.zero_iff_zero]; rfl

end MT.Sample

namespace Slots

open Set Filter MeasureTheory

/-- The image strip used in the prism law. -/
def plate (I : Set ℝ) (s : Cut) (t : ℝ) : Image :=
  (s ×ˢ I).indicator fun _ => max t 0

lemma plate_nonneg (I s t y) : 0 ≤ plate I s t y :=
  indicator_nonneg (fun _ _ => le_max_right ..) y

lemma plate_mono (I s) {u t : ℝ} (h : u ≤ t) :
    plate I s u ≤ plate I s t :=
  fun _ => indicator_le_indicator' fun _ => max_le_max h le_rfl

lemma plate_frame {I : Set ℝ} {a b} (mI : MeasurableSet I) (hI : I ⊆ Icc a b)
    {s : Cut} (ms : MeasurableSet s) (t) : Frame (plate I s t) := by
  refine ⟨(memLp_top_const _).indicator (ms.prod mI),
    .of_forall (plate_nonneg _ _ _), a,b, .of_forall fun y hy => ?_⟩
  exact hI (mem_of_indicator_ne_zero hy).2


lemma mask_plate {I : Set ℝ} {a b} (mI : MeasurableSet I) (hI : I ⊆ Icc a b)
    {s : Cut} (ms : MeasurableSet s) (t) : Mask (plate I s t) (Icc a b) :=
  ⟨plate_frame mI hI ms t, .of_forall fun _ hy => hI (mem_of_indicator_ne_zero hy).2⟩

lemma energyLE_plate {I : Set ℝ} {s : Cut} {t r a}
    (hr : 0 ≤ r) (ha : ∀ x ∈ I, a ≤ x) (ht : t ≤ r * Real.exp a) :
    EnergyLE (plate I s t) r := by
  refine .of_forall fun y => ?_
  by_cases hy : y ∈ s ×ˢ I
  · rw [radius, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), plate, indicator_of_mem hy]
    refine max_le (ht.trans ?_) (by positivity)
    rw [mul_comm]
    gcongr
    exact ha _ hy.2
  rw [plate, indicator_of_notMem hy, mul_zero]
  exact hr

variable {K : GField} {B : Bank} {mode : Mode}

lemma oFit_plate (A : Sample p n) {s : Cut} (ms : MeasurableSet s)
    {a b : ℝ} (short : b-a ≤ Real.log p) {h : ℝ}
    (budget : mode = .base → h ≤ depthBudget p n * Real.exp a) :
    OFit mode A (plate (Ico a b) s h) :=
  .of_mask (mask_plate measurableSet_Ico Ico_subset_Icc_self ms _)
    (narrow_Icc (short.trans A.log_le_width)) fun e =>
    energyLE_plate (by
      have : 0 ≤ Real.log p :=
        Real.log_nonneg (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le)
      unfold depthBudget; positivity) (fun _ hx => hx.1) (budget e)

/-- Prism law: first jet on one label is the ordinary window, under width
and energy budget. In zoom, may take n = 0, i.e. residue. -/
structure Prism (O : Optic B p mode) (S : Slots B.geo K) (σ : K →+* Cp p) : Prop where
  box_one {n : ℕ} (A : Sample p n) (r : 𝓞 K →+ A) (c : K.G)
    (hr : ∀ x, A.embed (r x) = Ball.proj p n (integerMap (σ.comp c.toRingHom) x))
    {a b h : ℝ} (short : b-a ≤ Real.log p) {s : Cut} (ms : MeasurableSet s)
    (budget : mode = .base → h ≤ depthBudget p n * Real.exp a) :
    S.box (.one c a b) s 1 h = Echo.test r (O.plain A (plate (Ico a b) s h))

lemma Prism.rep {O : Optic B p mode} [O.OK] {S : Slots B.geo K} {σ : K →+* Cp p}
    (pr : Prism O S σ) (c : K.G)
    {a b h : ℝ} (short : b-a ≤ Real.log p) {s : Cut} (ms : MeasurableSet s)
    (n : ℕ) (budget : mode = .base → h ≤ depthBudget p n * Real.exp a) :
    (S.box (.one c a b) s 1 h).Rep (Sample.refract (σ.comp c.toRingHom) n).toAddMonoidHom
      (O.plain (Sample.ofField _ _) (plate (Ico a b) s h)) :=
  ⟨Sample.refract_surjective _ _,
    (O.laws.glass_plain _).nonneg (oFit_plate _ ms short budget),
    (pr.box_one _ _ _ (fun _ => rfl) short ms budget).symm⟩

end Slots

namespace Jets

variable {B : Bank} {mode : Mode}

/-- Finite laws of physical jets, in both modes. -/
structure Physical (O : Optic B p mode) (D : Jets B.geo p) : Prop extends Ready B D where
  prism (K : GField) (σ : K →+* Cp p) : Slots.Prism O (D.slots K σ) σ
  cofactor (K : GField) (σ : K →+* Cp p) : mode = .base → (D.slots K σ).Cofactor
  fitsAll (K : GField) (σ : K →+* Cp p) : mode = .zoom → (D.slots K σ).FitsAll p

end Jets

end OAI.NumberTheory.Langlands.WeightMonodromy
