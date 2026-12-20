module

public import OAI.NumberTheory.StrongArtin.Arithmetic.Local
public import OAI.NumberTheory.StrongArtin.Arithmetic.Fields
public import Mathlib.RingTheory.Valuation.Integral

/-! # Places via embeddings

A place above a spot is an orbit of embeddings into the algebraic closure
of the corresponding completion. We fix a completion (a local field
with a dense embedding inducing that place). The API gives functoriality
with respect to field embeddings.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function
open scoped Classical

namespace OAI.NumberTheory.StrongArtin

variable {p : Spot} {K L M : NF} {F E : Local p}

theorem Spot.dense_base (p : Spot) : DenseRange (algebraMap ℚ p.base) := by
  cases p with
  | fin p => exact Padic.denseRange_ratCast p.val
  | inf => exact (Rat.denseRange_cast : DenseRange (Rat.cast : ℚ → ℝ))


lemma _root_.AlgHom.factor_range {k A B C : Type} [Field k] [Field A] [Field B] [Field C]
    [Algebra k A] [Algebra k B] [Algebra k C]
    (f : A →ₐ[k] C) (g : B →ₐ[k] C) (h : ∀ x, f x ∈ Set.range g) :
    ∃ l : A →ₐ[k] B, ∀ x, g (l x) = f x := by
  have hg : Injective g := g.injective
  choose l hl using h
  refine ⟨{ toFun := l
            map_one' := hg (by rw [hl, map_one, map_one])
            map_zero' := hg (by rw [hl, map_zero, map_zero])
            map_add' := fun x y => hg (by rw [hl, map_add, map_add, hl, hl])
            map_mul' := fun x y => hg (by rw [hl, map_mul, map_mul, hl, hl])
            commutes' := fun x => hg (by rw [hl, f.commutes, g.commutes]) }, hl⟩

lemma Local.isClosedEmbedding_barEmb (F : Local p) :
    Topology.IsClosedEmbedding F.barEmb :=
  (AddMonoidHomClass.isometry_of_norm F.barEmb (Local.norm_map F.barEmb)).isClosedEmbedding


open IntermediateField in
private lemma exists_dense (e : K →ₐ[ℚ] p.bar) :
    ∃ F : Local p, ∃ i : K →ₐ[ℚ] F, DenseRange i ∧ ∀ x, F.barEmb (i x) = e x := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  let S := p.base⟮e a⟯
  have he : ⊤ ≤ (S.restrictScalars ℚ).comap e := by
    rw [← ha]
    exact adjoin_simple_le_iff.mpr (mem_adjoin_simple_self p.base (e a))
  let T := e.fieldRange.toSubfield.topologicalClosure
  have hT (r) : algebraMap p.base p.bar r ∈ T :=
    p.dense_base.induction_on r
      (isClosed_closure.preimage (continuous_algebraMap ..))
      (fun q => subset_closure ⟨algebraMap ℚ K q,
        (e.commutes q).trans (IsScalarTower.algebraMap_apply ℚ p.base p.bar q)⟩)
  have hsub : S ≤ T.toIntermediateField hT :=
    adjoin_simple_le_iff.mpr (subset_closure ⟨a, rfl⟩)
  let : FiniteDimensional p.base S :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  let F := Local.ofSub S
  have hs : F.sub = S := Local.sub_ofSub _
  obtain ⟨i, hi⟩ := e.factor_range (F.barEmb.restrictScalars ℚ) fun x =>
    show e x ∈ F.sub from hs.symm ▸ show e x ∈ S from he (show x ∈ _ from trivial)
  refine ⟨F, i, ?_, hi⟩
  have hic : F.barEmb ∘ i = e := funext hi
  intro x
  rw [F.isClosedEmbedding_barEmb.isInducing.closure_eq_preimage_closure_image,
    ← Set.range_comp, hic]
  have hx : F.barEmb x ∈ S := hs ▸ show F.barEmb x ∈ F.sub from ⟨x, rfl⟩
  exact hsub hx

def orbitSetoid (K : NF) (p : Spot) : Setoid (K →ₐ[ℚ] p.bar) where
  r a b := ∃ σ : p.G, ∀ x, σ (a x) = b x
  iseqv := ⟨fun _ => ⟨1, fun _ => rfl⟩,
    fun ⟨σ,h⟩ => ⟨σ.symm, fun x => by rw [← h, AlgEquiv.symm_apply_apply]⟩,
    fun ⟨σ,h⟩ ⟨τ,k⟩ => ⟨τ*σ, fun x => by rw [AlgEquiv.mul_apply, h, k]⟩⟩

/-- Places of K above p. -/
def Place (K : NF) (p : Spot) := Quotient (orbitSetoid K p)

namespace Place

def ofEmb (a : K →ₐ[ℚ] p.bar) : Place K p := Quotient.mk _ a

lemma ofEmb_eq {a b : K →ₐ[ℚ] p.bar} :
    ofEmb a = ofEmb b ↔ ∃ σ : p.G, ∀ x, σ (a x) = b x :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (orbitSetoid K p) a b h⟩

instance : Fintype (Place K p) :=
  Fintype.ofSurjective ofEmb (Quotient.mk_surjective)

instance : Nonempty (Place K p) := ⟨ofEmb IsAlgClosed.lift⟩

def ofLoc (e : K →ₐ[ℚ] F) : Place K p :=
  ofEmb ((F.barEmb.restrictScalars ℚ).comp e)

/-- Completion data. -/
structure Model (v : Place K p) where
  F : Local p
  i : K →ₐ[ℚ] F
  dense : DenseRange i
  place : ofLoc i = v

opaque model (v : Place K p) : Model v := Classical.choice <| by
  obtain ⟨a, ha⟩ := (show Surjective (ofEmb (K := K) (p := p)) from Quotient.mk_surjective) v
  obtain ⟨F, i, hd, hi⟩ := exists_dense a
  exact ⟨F, i, hd, (congrArg ofEmb (AlgHom.ext hi)).trans ha⟩

variable (v : Place K p)

/-- The completion field. -/
def loc : Local p := v.model.F

/-- The dense embedding. -/
def emb : K →ₐ[ℚ] v.loc := v.model.i

lemma dense : DenseRange v.emb := v.model.dense
@[simp] lemma ofLoc_emb : ofLoc v.emb = v := v.model.place

def barEmb : K →ₐ[ℚ] p.bar :=
  (v.loc.barEmb.restrictScalars ℚ).comp v.emb

@[simp] lemma ofEmb_barEmb : ofEmb v.barEmb = v := v.ofLoc_emb

/-- Normalized local absolute value on K. -/
def abs : K →*₀ ℝ :=
  v.loc.abs.comp v.emb.toRingHom.toMonoidWithZeroHom

lemma abs_apply (x : K) : v.abs x = v.loc.abs (v.emb x) := rfl


lemma ofEmb_post (a : K →ₐ[ℚ] F) (i : F →ₐ[p.base] p.bar) :
    ofEmb ((i.restrictScalars ℚ).comp a) = ofLoc a := by
  symm
  exact ofEmb_eq.mpr ⟨AlgEquiv.ofBijective (i.liftNormal p.bar)
    (AlgHom.normal_bijective ..), fun x => i.liftNormal_commutes p.bar (a x)⟩

@[simp] lemma ofLoc_post (a : K →ₐ[ℚ] F) (i : F.Emb E) :
    ofLoc ((i.restrictScalars ℚ).comp a) = ofLoc a :=
  ofEmb_post a (E.barEmb.comp i)

def point (i : v.loc →ₐ[p.base] p.bar) : K →ₐ[ℚ] p.bar :=
  (i.restrictScalars ℚ).comp v.emb

lemma point_apply (i : v.loc →ₐ[p.base] p.bar) (x : K) :
    v.point i x = i (v.emb x) := rfl

@[simp] lemma ofEmb_point (i : v.loc →ₐ[p.base] p.bar) :
    ofEmb (v.point i) = v :=
  (ofEmb_post v.emb i).trans v.ofLoc_emb

lemma hom_ext {X : Type} [NormedField X] [NormedAlgebra p.base X]
    {i j : v.loc →ₐ[p.base] X} (h : ∀ x, i (v.emb x) = j (v.emb x)) : i = j :=
  DFunLike.coe_injective <| v.dense.equalizer
    i.toLinearMap.continuous_of_finiteDimensional
    j.toLinearMap.continuous_of_finiteDimensional
    (funext h)

lemma point_injective : Injective v.point :=
  fun _ _ h => v.hom_ext fun x => DFunLike.congr_fun h x


lemma exists_point (a : K →ₐ[ℚ] p.bar) (h : ofEmb a = v) :
    ∃ i, v.point i = a := by
  obtain ⟨σ, hσ⟩ := ofEmb_eq.mp (v.ofEmb_barEmb.trans h.symm)
  exact ⟨σ.toAlgHom.comp v.loc.barEmb, AlgHom.ext hσ⟩

def pointsEquiv (K : NF) (p : Spot) :
    (Σ v : Place K p, v.loc →ₐ[p.base] p.bar) ≃ (K →ₐ[ℚ] p.bar) :=
  Equiv.ofBijective (fun t => t.1.point t.2) ⟨by
    rintro ⟨v,i⟩ ⟨w,j⟩ (h : v.point i = w.point j)
    have : v = w := by simpa using congrArg ofEmb h
    subst w
    rw [v.point_injective h], fun a =>
      let ⟨i, hi⟩ := exists_point (ofEmb a) a rfl
      ⟨⟨_, i⟩, hi⟩⟩

lemma exists_factor (a : K →ₐ[ℚ] F) (h : ofLoc a = v) :
    ∃ i : v.loc.Emb F, ∀ x, i (v.emb x) = a x := by
  obtain ⟨j, hj⟩ := v.exists_point _ h
  have hja (x) : j (v.emb x) = F.barEmb (a x) := DFunLike.congr_fun hj x
  obtain ⟨i, hi⟩ := j.factor_range F.barEmb fun x =>
    v.dense.induction_on x
      (F.isClosedEmbedding_barEmb.isClosed_range.preimage
        j.toLinearMap.continuous_of_finiteDimensional)
      fun y => ⟨_, (hja y).symm⟩
  exact ⟨i, fun x => F.barEmb.injective ((hi _).trans (hja x))⟩


def comap (i : K.Emb L) (w : Place L p) : Place K p :=
  ofLoc (w.emb.comp i)

@[simp] lemma comap_ofEmb (i : K.Emb L) (a : L →ₐ[ℚ] p.bar) :
    (ofEmb a).comap i = ofEmb (a.comp i) := by
  obtain ⟨σ,h⟩ := ofEmb_eq.mp (ofEmb a).ofEmb_barEmb
  exact ofEmb_eq.mpr ⟨σ, fun x => h (i x)⟩

@[simp] lemma comap_ofLoc (i : K.Emb L) (a : L →ₐ[ℚ] F) :
    (ofLoc a).comap i = ofLoc (a.comp i) :=
  comap_ofEmb i ((F.barEmb.restrictScalars ℚ).comp a)

@[simp] lemma comap_id : v.comap (.id ℚ _) = v := v.ofLoc_emb

lemma comap_comp (i : K.Emb L) (j : L.Emb M) (w : Place M p) :
    w.comap (j.comp i) = (w.comap j).comap i :=
  (comap_ofLoc i (w.emb.comp j)).symm

lemma comap_surjective (i : K.Emb L) :
    Surjective (comap (p := p) i) := fun v => by
  obtain ⟨⟨a,h⟩⟩ := i.lifts_nonempty v.barEmb
  exact ⟨ofEmb a, by rw [comap_ofEmb, h, ofEmb_barEmb]⟩

abbrev Above (i : K.Emb L) := {w : Place L p // w.comap i = v}

instance (i : K.Emb L) : Nonempty (v.Above i) :=
  let ⟨w,h⟩ := comap_surjective i v
  ⟨⟨w,h⟩⟩

end Place

/-- Localization at a pair of places lying over each other. -/
def _root_.AlgHom.loc (i : K.Emb L) (v : Place K p) (w : Place L p)
    (h : w.comap i = v) : v.loc.Emb w.loc :=
  (v.exists_factor (w.emb.comp i) h).choose

@[simp] theorem _root_.AlgHom.loc_emb (i : K.Emb L) (v : Place K p) (w : Place L p)
    (h : w.comap i = v) (x : K) :
    i.loc v w h (v.emb x) = w.emb (i x) :=
  (v.exists_factor (w.emb.comp i) h).choose_spec x

namespace Place

variable (v : Place K p) (w : Place L p)

lemma point_comp_loc (i : K.Emb L) (h : w.comap i = v)
    (a : w.loc →ₐ[p.base] p.bar) :
    v.point (a.comp (i.loc v w h)) = (w.point a).comp i :=
  AlgHom.ext fun x => congrArg a (i.loc_emb _ _ _ x)

@[simp] lemma loc_id :
    (AlgHom.id ℚ K).loc v v v.comap_id = .id _ _ :=
  v.hom_ext fun x => AlgHom.loc_emb _ _ _ _ x

lemma loc_comp (i : K.Emb L) (j : L.Emb M) (t : Place M p)
    (hi : w.comap i = v) (hj : t.comap j = w) :
    (j.comp i).loc v t (by rw [comap_comp,hj,hi]) =
    (j.loc w t hj).comp (i.loc v w hi) := by
  apply v.hom_ext
  intro x
  simp


instance : DecidableEq (Place K p) := fun _ _ => Classical.propDecidable _

abbrev map (w : Place L p) (i : K.Emb L) := i.loc (w.comap i) w rfl

abbrev Above.inc {v : Place K p} {i : K.Emb L} (w : v.Above i) : v.loc.Emb w.val.loc :=
  i.loc v w.val w.property

def aboveLiftsEquiv (i : K.Emb L) (a : v.loc →ₐ[p.base] p.bar) :
    (Σ w : v.Above i, w.inc.Lifts a) ≃ i.Lifts (v.point a) :=
  Equiv.ofBijective
    (fun t => ⟨t.1.val.point t.2.val,
      (v.point_comp_loc ..).symm.trans (congrArg v.point t.2.property)⟩)
    ⟨by
      rintro ⟨⟨w,h⟩, b, hb⟩ ⟨⟨w',h'⟩, b', hb'⟩ e
      have e' : w.point b = w'.point b' := congrArg Subtype.val e
      have : w = w' := by simpa using congrArg ofEmb e'
      subst w'
      have := w.point_injective e'
      subst b'
      rfl, by
      rintro ⟨e, he⟩
      have hh : (ofEmb e).comap i = v := by rw [comap_ofEmb, he, ofEmb_point]
      obtain ⟨b,hb⟩ := exists_point (ofEmb e) e rfl
      exact ⟨⟨⟨_,hh⟩, b, v.point_injective ((v.point_comp_loc _ _ _ _).trans
        ((congrArg (·.comp i) hb).trans he))⟩, Subtype.ext hb⟩⟩

theorem sum_degree_above (i : K.Emb L) :
    ∑ w : v.Above i, AlgHom.degree w.inc = i.degree := by
  simpa only [Nat.card_sigma, AlgHom.card_lifts] using
    Nat.card_congr (v.aboveLiftsEquiv i v.loc.barEmb)

theorem emb_norm (i : K.Emb L) (x : L) :
    v.emb (i.norm x) = ∏ w : v.Above i, AlgHom.norm w.inc (w.val.emb x) := by
  let a := v.loc.barEmb
  apply (show Injective a from a.injective)
  rw [← point_apply, AlgHom.map_norm, map_prod,
    ← (v.aboveLiftsEquiv i a).prod_comp, Fintype.prod_sigma]
  simp_rw [AlgHom.map_norm]
  rfl

theorem emb_trace (i : K.Emb L) (x : L) :
    v.emb (i.trace x) = ∑ w : v.Above i, AlgHom.trace w.inc (w.val.emb x) := by
  let a := v.loc.barEmb
  apply (show Injective a from a.injective)
  rw [← point_apply, AlgHom.map_trace, map_sum,
    ← (v.aboveLiftsEquiv i a).sum_comp, Fintype.sum_sigma]
  simp_rw [AlgHom.map_trace]
  rfl

theorem sum_degree (K : NF) (p : Spot) :
    ∑ v : Place K p, v.loc.degree = K.deg := by
  simpa only [Fintype.card_sigma, Nat.card_eq_fintype_card, AlgHom.card,
    Local.degree, NF.deg] using Nat.card_congr (pointsEquiv K p)

theorem absNorm (x : K) (p : Spot) :
    algebraMap ℚ p.base (Algebra.norm ℚ x) =
      ∏ v : Place K p, Algebra.norm p.base (v.emb x) := by
  apply (algebraMap p.base p.bar).injective
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings, map_prod,
    ← (pointsEquiv K p).prod_comp, Fintype.prod_sigma]
  simp_rw [Algebra.norm_eq_prod_embeddings]
  rfl

theorem absTrace (x : K) (p : Spot) :
    algebraMap ℚ p.base (Algebra.trace ℚ K x) =
      ∑ v : Place K p, Algebra.trace p.base _ (v.emb x) := by
  apply (algebraMap p.base p.bar).injective
  rw [← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings, map_sum,
    ← (pointsEquiv K p).sum_comp, Fintype.sum_sigma]
  simp_rw [trace_eq_sum_embeddings]
  rfl

open scoped NNReal in
theorem integral {p : Nat.Primes} (v : Place K (.fin p)) {x : K}
    (hx : IsIntegral ℤ x) : ‖v.emb x‖ ≤ 1 := by
  let : IsUltrametricDist (Spot.fin p).base :=
    (inferInstance : IsUltrametricDist ℚ_[p.val])
  let : IsUltrametricDist v.loc := IsUltrametricDist.of_normedAlgebra (Spot.fin p).base
  let val : Valuation v.loc ℝ≥0 :=
    { toFun := nnnorm
      map_zero' := nnnorm_zero
      map_one' := nnnorm_one
      map_mul' := nnnorm_mul
      map_add_le_max' := IsUltrametricDist.nnnorm_add_le_max }
  change val (v.emb x) ≤ 1
  exact (Valuation.integer.integers val).isIntegral_iff_v_le_one.mp (hx.map v.emb).tower_top

end Place

/-- All places. -/
abbrev Places (K : NF) := Σ p, Place K p

/-- All finite places. -/
abbrev FinitePlaces (K : NF) := Σ p : Nat.Primes, Place K (.fin p)

abbrev Places.loc (v : Places K) := v.2.loc
abbrev Places.emb (v : Places K) := v.2.emb
abbrev Places.abs (v : Places K) := v.2.abs
abbrev Places.comap (i : K.Emb L) (w : Places L) : Places K := ⟨_,w.2.comap i⟩

abbrev FinitePlaces.loc (v : FinitePlaces K) := v.2.loc
abbrev FinitePlaces.emb (v : FinitePlaces K) := v.2.emb
abbrev FinitePlaces.abs (v : FinitePlaces K) := v.2.abs
abbrev FinitePlaces.comap (i : K.Emb L) (w : FinitePlaces L) : FinitePlaces K := ⟨_,w.2.comap i⟩

abbrev FinitePlaces.place (v : FinitePlaces K) : Places K := ⟨_,v.2⟩

instance : Countable Spot :=
  let f : Option Nat.Primes → Spot
    | some p => .fin p
    | none => .inf
  (show Surjective f from by
    rintro (p|_)
    · exact ⟨some _, rfl⟩
    · exact ⟨none, rfl⟩).countable

open Filter

theorem FinitePlaces.eventually_large (K : NF) (n : ℕ) :
    ∀ᶠ v : FinitePlaces K in cofinite, n < v.1.val := by
  have h : Set.Finite {p : Nat.Primes | p.val ≤ n} :=
    (Set.finite_Iic n).preimage Subtype.val_injective.injOn
  exact (h.biUnion (fun p _ => Set.finite_range (fun v => (⟨p,v⟩ : FinitePlaces K)))).subset
    (by rintro ⟨p,v⟩ (hx : ¬ _); exact Set.mem_iUnion₂_of_mem (show p ∈ _ from show p.val ≤ n from not_lt.mp hx) ⟨v,rfl⟩)


theorem NF.eventually_integral (x : K) :
    ∀ᶠ v : FinitePlaces K in cofinite, ‖v.emb x‖ ≤ 1 := by
  have ha : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨n, hn, hx⟩ := ha.exists_integral_multiple
  apply (FinitePlaces.eventually_large K n.natAbs).mono
  rintro ⟨p,v⟩ (h : n.natAbs < p.val)
  have hco : IsCoprime n (p.val : ℤ) :=
    ((Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr (fun hd => by
      have hd' : p.val ∣ n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
      exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd'))).symm
  have hpa : ‖(n : (Spot.fin p).base)‖ = 1 := Padic.norm_intCast_eq_one_iff.mpr hco
  have hn' : ‖(n : v.loc)‖ = 1 := by
    rw [← map_intCast (algebraMap (Spot.fin p).base v.loc), norm_algebraMap', hpa]
  have hle := v.integral hx
  rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul, hn', one_mul] at hle
  exact hle

theorem NF.eventually_unit {x : K} (h : x ≠ 0) :
    ∀ᶠ v : FinitePlaces K in cofinite, ‖v.emb x‖ = 1 := by
  filter_upwards [NF.eventually_integral x, NF.eventually_integral x⁻¹] with v a b
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero _).mpr h))] at b
  exact le_antisymm a b

instance (K : NF) : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

instance (K : NF) : TopologicalSpace K := ⊥
instance (K : NF) : DiscreteTopology K := ⟨rfl⟩
instance (K : NF) : MeasurableSpace K := borel K
instance (K : NF) : BorelSpace K := ⟨rfl⟩

end OAI.NumberTheory.StrongArtin
