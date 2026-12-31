module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.ModifiedFactors
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# One side of unfolding

Continuation, regularity and vertical estimates for one side of the Laplace
transform comparison. Use three expressions for the global meromorphic function `A`.

* For large real part use the product of shifted original full L-functions
  times finitely many normalized local integrals `J`. Same expression will be
  used on the far left.
* For regularity use instead the product of the omitted functions (`full * Q`),
  together with raw `Z` at omitted places.
* For vertical growth separate off also the archimedean factors to get back
  raw `Z` at infinity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

noncomputable section

open _root_.NumberField EulerData Filter Set

variable {F : Type} [Field F] [NumberField F]

variable {ι : Type}

/-- Data for one side of the Laplace transform comparison. -/
structure Side (F ι : Type) [Field F] [NumberField F] where
  D : ι → EulerData F
  t : ι → ℝ
  Z : Place F → Mer

open Classical

def places (T : Finset (FinPlace F)) : Finset (Place F) :=
  (T.image Place.finite) ∪ (Finset.univ.image Place.infinite)

@[simp] lemma finite_mem_places {v : FinPlace F} {T : Finset (FinPlace F)} :
    Place.finite v ∈ places T ↔ v ∈ T := by simp [places]

@[simp] lemma infinite_mem_places (v : InfinitePlace F) (T : Finset (FinPlace F)) :
    Place.infinite v ∈ places T := by simp [places]

lemma prod_places {M : Type*} [CommMonoid M] (T : Finset (FinPlace F)) (f : Place F → M) :
    (∏ v ∈ places T, f v) = (∏ v ∈ T, f (.finite v)) * ∏ v, f (.infinite v) := by
  rw [places, Finset.prod_union, Finset.prod_image, Finset.prod_image]
  · exact fun _ _ _ _ => Place.infinite_inj.mp
  · exact fun _ _ _ _ => Place.finite_inj.mp
  · simp [Finset.disjoint_left]

lemma exists_cutoff {p : Place F → Prop} (h : ∀ᶠ v in cofinite, p v) (S : Finset (FinPlace F)) :
    ∃ T, S ⊆ T ∧ ∀ v ∉ places T, p v := by
  have hp : Set.Finite {v | ¬ p v} := h
  have hf : Set.Finite {v | ¬ p (.finite v)} :=
    hp.preimage (f := Place.finite) (fun _ _ _ _ => Place.finite_inj.mp)
  refine ⟨S ∪ hf.toFinset, Finset.subset_union_left, ?_⟩
  rintro (v|v) <;> simp

variable [Fintype ι] {S T : Finset (FinPlace F)}

namespace Side
variable (X : Side F ι)

/-- Product of shifted factors. -/
def G (g : EulerData F → MerUnits) : MerUnits :=
  ∏ i, (g (X.D i)).translate (X.t i)

def loc (v : Place F) : MerUnits := X.G (localFactor · v)

/-- Normalized local integral. -/
def J (v : Place F) : Mer := X.Z v * (↑(X.loc v)⁻¹ : Mer)

/-- Global meromorphic function representing Laplace transform. -/
def A (T : Finset (FinPlace F)) (c : ℂ) : Mer :=
  Mer.const c * (↑(X.G full) * ∏ v ∈ places T, X.J v)

/-- Intermediate finite product. -/
def mid (S T : Finset (FinPlace F)) : Mer :=
  (∏ v ∈ T \ S, X.J (.finite v)) * ∏ v ∈ S, X.Z (.finite v)

lemma Z_eq (v : Place F) : X.Z v = ↑(X.loc v) * X.J v := by
  rw [J, mul_comm (X.Z v), ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

lemma G_mul (g k : EulerData F → MerUnits) :
    X.G (fun d => g d * k d) = X.G g * X.G k := by
  simp [G, Finset.prod_mul_distrib]

lemma G_Q (S : Finset (FinPlace F)) :
    X.G (Q S) = ∏ v ∈ S, (X.loc (.finite v))⁻¹ := by
  simp only [G, Q, map_prod, map_inv, loc, localFactor_finite, ← Finset.prod_inv_distrib]
  rw [Finset.prod_comm]

lemma G_arch : X.G archFactor = ∏ v, X.loc (.infinite v) := by
  simp only [G, archFactor_eq_prod, map_prod, loc, localFactor_infinite]
  rw [Finset.prod_comm]

lemma finite_eq (h : S ⊆ T) :
    (∏ v ∈ T, X.J (.finite v)) = X.mid S T * ↑(X.G (Q S)) := by
  rw [← Finset.prod_sdiff h, mid, mul_assoc, G_Q, map_prod, ← Finset.prod_mul_distrib]
  rfl

lemma arch_eq :
    ↑(X.G archFactor) * (∏ v, X.J (.infinite v)) = ∏ v, X.Z (.infinite v) := by
  rw [G_arch, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => (X.Z_eq _).symm

lemma A_omit (h : S ⊆ T) (c : ℂ) :
    X.A T c = Mer.const c * X.mid S T * ↑(X.G fun d => full d * Q S d) *
      ∏ v, X.J (.infinite v) := by
  rw [A, prod_places, X.finite_eq h, G_mul, map_mul]
  ac_rfl

lemma A_finite (h : S ⊆ T) (c : ℂ) :
    X.A T c = Mer.const c * X.mid S T * ↑(X.G fun d => d.L * Q S d) *
      ∏ v, X.Z (.infinite v) := by
  have : X.G (fun d => full d * Q S d) =
      X.G archFactor * X.G (fun d => d.L * Q S d) := by
    rw [← G_mul]
    simp [full, mul_assoc]
  rw [X.A_omit h, this, map_mul, ← X.arch_eq]
  ac_rfl

section
variable {X} {g : EulerData F → MerUnits} {z : ℂ}

lemma G_reg (h : ∀ i, 0 ≤ (g (X.D i)).ord (z + X.t i)) :
    ↑(X.G g) ∈ Mer.Reg z := by
  simp only [G, MerUnits.val_mem_Reg, MerUnits.ord_prod, MerUnits.ord_translate]
  exact Finset.sum_nonneg fun _ _ => h _

lemma G_apply (h : ∀ i, 0 ≤ (g (X.D i)).ord (z + X.t i)) :
    X.G g z = ∏ i, g (X.D i) (z + X.t i) := by
  rw [G, MerUnits.prod_apply]
  · rfl
  · simpa

lemma A_apply (c : ℂ) (h : ∀ i, 0 ≤ (full (X.D i)).ord (z + X.t i))
    (hj : ∀ v, X.J v ∈ Mer.Reg z) :
    X.A T c z = c * ((∏ i, full (X.D i) (z + X.t i)) * ∏ v ∈ places T, X.J v z) := by
  rw [A, Mer.const_mul_apply, Mer.mul_apply_reg (G_reg h) (prod_mem fun v _ => hj v),
    MerUnits.val_apply, G_apply h, Mer.prod_apply (fun v _ => hj v)]

end

structure Regular (S : Finset (FinPlace F)) (u : Set ℝ) : Prop where
  good (i) : Good S (X.D i)
  reg (v) (z : ℂ) (hz : z.re ∈ u) : X.J v ∈ Mer.Reg z
  finite (v) : VP u (X.J (.finite v))
  arch (v) : VP u (X.Z (.infinite v))
  stronger (v) (hv : v ∈ S) : On u (X.Z (.finite v))

variable {X} {u : Set ℝ}

lemma Regular.on (h : X.Regular S u) (hst : S ⊆ T) (c : ℂ) : On u (X.A T c) := by
  have hm : On u (X.mid S T) :=
    On.mul (On.prod fun v _ => ⟨h.reg _, h.finite v⟩) (On.prod h.stronger)
  constructor
  · rw [X.A_omit hst]
    intro z hz
    exact mul_mem
      (mul_mem (((on_const c).mul hm).reg z hz) (G_reg fun i => (h.good i).entire _))
      (prod_mem fun _ _ => h.reg _ z hz)
  · rw [X.A_finite hst]
    refine VP.mul (VP.mul ((vp_const c).mul hm.vp) (.of_global ?_))
      (VP.prod fun v _ => h.arch v)
    rw [G, map_prod]
    exact .prod fun i _ => (h.good i).vertical.translate _

open MeasureTheory

private lemma eventually_euler (hc : ∀ i, (X.D i).HasContinuation) :
    ∀ᶠ z in comap Complex.re atTop,
      (∀ i, 0 ≤ (full (X.D i)).ord (z + X.t i)) ∧
      (∀ v, ↑(X.loc v) ∈ Mer.Reg z) ∧
      HasProd (fun v => X.loc v z) (∏ i, full (X.D i) (z + X.t i)) := by
  have hall : ∀ᶠ z : ℂ in comap Complex.re atTop, ∀ i,
      let w := z + X.t i
      0 ≤ (full (X.D i)).ord w ∧ (∀ v, 0 ≤ ((X.D i).localFactor v).ord w) ∧
      HasProd (fun v => (X.D i).localFactor v w) (full (X.D i) w) := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun z : ℂ => z + X.t i) (comap Complex.re atTop)
        (comap Complex.re atTop) := by
      apply tendsto_comap_iff.mpr
      simpa [Function.comp_def] using tendsto_atTop_add_const_right _
        (X.t i) (tendsto_comap (f := Complex.re))
    filter_upwards [ht.eventually (X.D i).eventually_archFactor_ne_zero,
      ht.eventually (hc i).eventually_L_ne_zero, ht.eventually (hc i).eventually_localFactor_ne_zero,
      ht.eventually (hc i).eventually_hasProd_localFactor] with z h1 h2 h3 h4
    dsimp only
    refine ⟨?_, fun v => ((MerUnits.ord_eq_zero_iff ..).mpr (h3 v)).ge, h4⟩
    simp [full, (MerUnits.ord_eq_zero_iff ..).mpr h1, (MerUnits.ord_eq_zero_iff ..).mpr h2]
  filter_upwards [hall] with z hz
  refine ⟨fun i => (hz i).1, fun v => G_reg (fun i => (hz i).2.1 v), ?_⟩
  refine (hasProd_prod (s := Finset.univ) fun i _ => (hz i).2.2).congr_fun fun v => ?_
  exact G_apply fun i => (hz i).2.1 v

lemma Regular.laplace {f : ℝ → ℂ} {c : ℂ} (h : X.Regular S u) (hu : u ∈ atTop)
    (hj : ∀ v ∉ places T, X.J v = 1) (hf : IsUnfolded f c X.Z) :
    ∀ᶠ z in comap Complex.re atTop,
      Integrable (fun x => f x * Complex.exp (z * x)) ∧
      (∫ x, f x * Complex.exp (z * x)) = X.A T c z := by
  filter_upwards [eventually_euler fun i => (h.good i).cont,
    tendsto_comap.eventually (eventually_mem_set.mpr hu), hf.unfolds] with z he hz hf
  obtain ⟨hf', hl, hprod⟩ := he
  rw [A_apply c hf' (fun v => h.reg v _ hz)]
  have hjp : HasProd (fun v => X.J v z) (∏ v ∈ places T, X.J v z) :=
    hasProd_prod_of_ne_finset_one fun v hv => by simp [hj v hv]
  refine hf _ ((hprod.mul hjp).congr_fun fun v => ?_)
  rw [Z_eq, Mer.mul_apply_reg (hl v) (h.reg v _ hz)]
  rfl

end Side

end
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
