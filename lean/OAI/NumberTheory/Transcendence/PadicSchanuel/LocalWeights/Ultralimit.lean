module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws

/-!
# Compactness and ultralimit transfer of local weights

Represent field elements in a family of valued fields with addition,
multiplication and absolute values respected up to errors converging
to zero along an ultrafilter. Taking the coordinatewise limit of
thermal prices gives a price on the represented field. Specializing
this transfer to a constant field gives compactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {X F : Type} {t : ℝ} {I : Type*} {E : I → Type}
variable [∀ i, Field (E i)] [∀ i, UltrametricAbsoluteValue (E i)]

namespace NonarchimedeanPrice
variable [Nonempty X]

section
variable [Field F] [UltrametricAbsoluteValue F] [Finite X]

lemma ext {P Q : NonarchimedeanPrice F t}
    (h : ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x), P.ρ L x = Q.ρ L x) :
    P = Q := by
  cases P; cases Q; congr
  funext _ _ _ L x; exact h L x

lemma embedding : IsEmbedding (eval (F := F) (t := t)) where
  eq_induced := rfl
  injective _ _ h := ext fun {X} _ _ L x => congrFun h ⟨X,L,x⟩

instance : T2Space (NonarchimedeanPrice F t) := embedding.t2Space

lemma tendsto_iff {l : Filter I} {f : I → NonarchimedeanPrice F t} {P} :
    Tendsto f l (𝓝 P) ↔ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      Tendsto (fun i => (f i).ρ L x) l (𝓝 (P.ρ L x)) := by
  rw [embedding.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h {X} _ _ L x => h ⟨X,L,x⟩, fun h c => h _ _⟩

lemma continuous_iff [TopologicalSpace I] {f : I → NonarchimedeanPrice F t} :
    Continuous f ↔ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      Continuous (fun i => (f i).ρ L x) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff]
  exact ⟨fun h _ _ _ L x i => h i L x, fun h i _ _ _ L x => h L x i⟩

instance : Small.{0} (NonarchimedeanPrice F t) := by
  let f (P : NonarchimedeanPrice F t) (n : ℕ) [Nonempty (Fin n)] (L : Layout Plane (Fin n)) := P.ρ L
  refine small_of_injective (f := f) ?_
  intro P Q h
  apply ext
  intro X _ _ L x
  cases nonempty_fintype X
  let n := Fintype.card X
  let e := (Fintype.equivFin X).symm
  let : Nonempty (Fin n) := ⟨e.symm (Classical.arbitrary X)⟩
  rw [← P.comap L e x, ← Q.comap L e x]
  exact congrArg (fun g : ∀ n : ℕ, [Nonempty (Fin n)] → Layout Plane (Fin n) → (Fin n → F) → ℝ =>
    g n (L.comap e) (x ∘ e)) h

lemma continuous_const_ρ (t : ℝ) (L : Layout Plane X) (x : X → F) :
    Continuous (fun P : NonarchimedeanPrice F t => P.ρ L x) :=
  continuous_iff.mp continuous_id L x

lemma continuous_log (t : ℝ) (L : Layout Plane X) (x : X → F) :
    Continuous (fun P : NonarchimedeanPrice F t => P.log L x) := by
  by_cases h : x = 0
  · simp [h, log, zero, continuous_const]
  · exact (continuous_const_ρ t L x).log fun P => (P.pos L h).ne'

end

lemma transfer [Fintype X] {l : Filter I}
    {P : ∀ i, NonarchimedeanPrice (E i) t} (ht : 0 < t)
    {L : Layout Plane X} {x y : ∀ i, X → E i} {r} (hr : 0 ≤ r)
    (hx : Tendsto (fun i => (P i).ρ L (x i)) l (𝓝 r))
    (he : Tendsto (fun i => vectorSupNorm (x i - y i)) l (𝓝 0)) :
    Tendsto (fun i => (P i).ρ L (y i)) l (𝓝 r) := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨u,hu⟩ := exists_gt (max (width s) 0)
  have hu' : 0 < u := (le_max_right ..).trans_lt hu
  have hw : width s ≤ u := (le_max_left ..).trans hu.le
  have vp := inv_pos.mpr hu'
  suffices h : Tendsto (fun i => (P i).ρ L (y i) ^ u⁻¹) l (𝓝 (r ^ u⁻¹)) by
    simpa only [Real.rpow_inv_rpow hr hu'.ne', Real.rpow_inv_rpow (nonneg ..) hu'.ne']
      using h.rpow_const (.inr hu'.le)
  apply (hx.rpow_const (.inr vp.le)).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun i => ((P i).dist_le L hs hL hu' hw _ _).trans
      (Real.rpow_le_rpow ((P i).nonneg ..) ((P i).crude hs hL _) vp.le)) ?_
  simpa only [Real.zero_rpow ht.ne', mul_zero, Real.zero_rpow vp.ne'] using
    ((he.rpow_const (.inr ht.le)).const_mul
      ((Fintype.card X : ℝ) ^ width s)).rpow_const (.inr vp.le)

variable [Finite X] [NormedField F] [UltrametricAbsoluteValue F] [UltrametricAbsoluteValue.IsNorm F]

lemma tendsto_ρ {l : Filter I} {f : I → NonarchimedeanPrice F t} {P} (hf : Tendsto f l (𝓝 P))
    (L : Layout Plane X) {x : I → X → F} {y} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => (f i).ρ L (x i)) l (𝓝 (P.ρ L y)) := by
  cases nonempty_fintype X
  refine transfer P.tpos (P.nonneg ..) (tendsto_iff.mp hf L y) ?_
  simp only [vectorSupNorm_eq_norm]
  simpa using (hx.const_sub y).norm

@[fun_prop]
lemma continuous_ρ [TopologicalSpace I] {f : I → NonarchimedeanPrice F t} (hf : Continuous f)
    (L : Layout Plane X) {x : I → X → F} (hx : Continuous x) :
    Continuous (fun i => (f i).ρ L (x i)) :=
  continuous_iff_continuousAt.mpr fun i => tendsto_ρ (hf.tendsto i) L (hx.tendsto i)

lemma continuous (P : NonarchimedeanPrice F t) (L : Layout Plane X) : Continuous (P.ρ L) :=
  continuous_ρ continuous_const L continuous_id

end NonarchimedeanPrice

/-- An approximation relation. -/
structure UltralimitPriceModel (F : Type) [Field F] [UltrametricAbsoluteValue F] (E : I → Type)
    [∀ i, Field (E i)] [∀ i, UltrametricAbsoluteValue (E i)] (u : Ultrafilter I) where
  R : F → (∀ i, E i) → Prop
  total (a) : ∃ x, R a x
  zero : R 0 0
  one : R 1 1
  neg {a x} : R a x → R (-a) (-x)
  add {a b x y} : R a x → R b y → R (a+b) (x+y)
  mul {a b x y} : R a x → R b y → R (a*b) (x*y)
  norm {a x} : R a x → Tendsto (fun i => ν (x i)) u (𝓝 (ν a))

variable [Field F] [UltrametricAbsoluteValue F]

lemma tendsto_vectorSupNorm [Fintype X] (a : X → F) : vectorSupNorm a = ‖ν ∘ a‖ := by
  refine le_antisymm (vectorSupNorm_le (norm_nonneg _) fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (vectorSupNorm_nonneg _)).mpr fun j => ?_)
  · simpa [abs_of_nonneg (ν.nonneg _)] using norm_le_pi_norm (ν ∘ a) j
  · simpa [abs_of_nonneg (ν.nonneg _)] using norm_le_vectorSupNorm a j

namespace UltralimitPriceModel

variable {u : Ultrafilter I} (m : UltralimitPriceModel F E u) {J : Type}

lemma sub {a b x y} (hx : m.R a x) (hy : m.R b y) : m.R (a-b) (x-y) := by
  simpa only [sub_eq_add_neg] using m.add hx (m.neg hy)

def rep (a : F) := if a = 0 then 0 else (m.total a).choose

lemma rep_zero : m.rep 0 = 0 := by simp [rep]

lemma represents (a) : m.R a (m.rep a) := by
  by_cases h : a = 0
  · simp [h, rep_zero, m.zero]
  · simpa only [rep, ite_eq_right h] using (m.total a).choose_spec

lemma sum (s : Finset J) {a : J → F} {x : ∀ i, J → E i}
    (hx : ∀ j, m.R (a j) (fun i => x i j)) :
    m.R (∑ j ∈ s, a j) (fun i => ∑ j ∈ s, x i j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact m.zero
  | insert j s h ih =>
      simp only [Finset.sum_insert h]; exact m.add (hx j) ih

lemma prod (s : Finset J) {a : J → F} {x : ∀ i, J → E i}
    (hx : ∀ j, m.R (a j) (fun i => x i j)) :
    m.R (∏ j ∈ s, a j) (fun i => ∏ j ∈ s, x i j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact m.one
  | insert j s h ih =>
      simp only [Finset.prod_insert h]; exact m.mul (hx j) ih

abbrev Vec (a : X → F) (x : ∀ i, X → E i) : Prop := ∀ j, m.R (a j) (fun i => x i j)

lemma eu [Fintype X] {a : X → F} {x} (h : m.Vec a x) :
    Tendsto (fun i => vectorSupNorm (x i)) u (𝓝 (vectorSupNorm a)) := by
  simp only [tendsto_vectorSupNorm]
  exact (tendsto_pi_nhds.mpr fun j => m.norm (h j)).norm

def cast (a : X → F) (i) (j) := m.rep (a j) i

lemma cast_vec (a : X → F) : m.Vec a (m.cast a) := fun _ => m.represents _

lemma vsum [Fintype J] {a : J → X → F} {x : ∀ i, J → X → E i}
    (h : ∀ j, m.Vec (a j) (fun i => x i j)) :
    m.Vec (∑ j, a j) (fun i => ∑ j, x i j) := by
  intro k
  simp only [Finset.sum_apply]
  exact m.sum _ (fun j => h j k)

/-- Lift batch presentations (cf. PeriodRelations ThermalPrice/Kernel). -/
lemma pure_lift {L : Layout Plane X} {a : X → F} (h : L.Pure a) :
    ∃ x, m.Vec a x ∧ ∀ i, L.Pure (x i) := by
  obtain ⟨s,c,f,hf,e⟩ := h
  refine ⟨fun i j => m.rep c i * ∏ k ∈ s, m.rep (f k j) i,
    fun j => ?_, fun i =>
      ⟨s,_,_,fun k j l h => congrArg (fun a => m.rep a i) (hf k j l h), fun _ => rfl⟩⟩
  rw [e]
  exact m.mul (m.represents c) (m.prod _ fun _ => m.represents _)

lemma wire (W : Wires Plane) :
    m.Vec (W.tensor F) (fun i => W.tensor (E i)) := by
  intro k
  simp only [Wires.tensor]
  refine m.prod _ fun j => ?_
  by_cases h : (k j).1 = (k j).2
  · simp only [Tensor.wire, ite_eq_left h]; exact m.one
  · simp only [Tensor.wire, ite_eq_right h]; exact m.zero

lemma res_lift (W : Wires Plane) {L : Layout Plane X} {a : X → F}
    (h : W.layout.Res (W.tensor F) L a) :
    ∃ x, m.Vec a x ∧ ∀ i, W.layout.Res (W.tensor (E i)) L (x i) := by
  cases nonempty_fintype W.Index
  obtain ⟨g,hg,e⟩ := (Layout.res_iff ..).mp h
  obtain ⟨f,hf,p⟩ := m.pure_lift hg
  refine ⟨fun i j => ∑ k, W.tensor (E i) k * f i (k,j), fun j => ?_,
    fun i => (Layout.res_iff ..).mpr ⟨_,p i,fun _ => rfl⟩⟩
  rw [e]
  exact m.sum _ fun k => m.mul (m.wire W k) (hf (k,j))

lemma batch_lift [Finite X] {L : Layout Plane X} {a : X → F} {b} (h : TensorSupplyBound L a b) :
    ∃ x, m.Vec a x ∧ ∀ i, TensorSupplyBound L (x i) b := by
  obtain ⟨s,hs,hL,p,K,_,z,W,h,rfl,hw⟩ := h
  choose f hf g using fun k => m.res_lift _ (hw k).2
  exact ⟨fun i => ∑ k, f k i, m.vsum hf, fun i =>
    ⟨s,hs,hL,p,K,inferInstance,fun k => f k i,W,h,rfl,
      fun k => ⟨(hw k).1, g k i⟩⟩⟩

variable (P : ∀ i, NonarchimedeanPrice (E i) t)

section
variable [Finite X] [Nonempty X]

def rate (L : Layout Plane X) (a) := limUnder u fun i => (P i).ρ L (m.cast a i)

lemma rate_cast (L : Layout Plane X) (a) :
    Tendsto (fun i => (P i).ρ L (m.cast a i)) u (𝓝 (m.rate P L a)) := by
  apply tendsto_nhds_limUnder
  cases nonempty_fintype X
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨b,hb⟩ := exists_gt (vectorSupNorm a)
  have e : ∀ᶠ i in u, (P i).ρ L (m.cast a i) ∈
      Set.Icc 0 ((Fintype.card X : ℝ) ^ width s * b ^ t) := by
    filter_upwards [(m.eu (m.cast_vec a)).eventually (ge_mem_nhds hb)] with i hi
    exact ⟨(P i).nonneg .., ((P i).crude hs hL _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vectorSupNorm_nonneg _) hi (P i).tpos.le)
        (by positivity))⟩
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map fun i => (P i).ρ L (m.cast a i))
    (le_principal_iff.mpr e)
  exact ⟨r,hr⟩

lemma rate_nonneg (L : Layout Plane X) (a) : 0 ≤ m.rate P L a :=
  ge_of_tendsto (m.rate_cast P L a) (.of_forall fun i => (P i).nonneg ..)

lemma temp (u : Ultrafilter I) (P : ∀ i, NonarchimedeanPrice (E i) t) : 0 < t := by
  obtain ⟨i,_⟩ := u.nonempty_of_mem (show Set.univ ∈ (u : Filter I) from univ_mem)
  exact (P i).tpos

lemma rate_lim (L : Layout Plane X) {a x} (h : m.Vec a x) :
    Tendsto (fun i => (P i).ρ L (x i)) u (𝓝 (m.rate P L a)) := by
  cases nonempty_fintype X
  refine NonarchimedeanPrice.transfer (temp u P) (m.rate_nonneg P L a) (m.rate_cast P L a) ?_
  have v : m.Vec (a - a) (fun i => m.cast a i - x i) :=
    fun j => m.sub (m.cast_vec a j) (h j)
  simpa using m.eu v

end

def price : NonarchimedeanPrice F t where
  ρ := m.rate P
  tpos := temp u P
  nonneg := m.rate_nonneg P
  prod := by
    intro J _ A _ _ L a
    have v : m.Vec (tpi a) (fun i => tpi (fun j => m.cast (a j) i)) :=
      fun k => m.prod _ fun j => m.cast_vec (a j) (k j)
    exact tendsto_nhds_unique_of_eventuallyEq (m.rate_lim P _ v)
      (tendsto_finsetProd _ fun j _ => m.rate_cast P (L j) (a j))
      (.of_forall fun i => (P i).prod L _)
  batch := by
    intro X Y _ _ _ _ L N M a h y
    obtain ⟨z,v,b⟩ := m.batch_lift h
    let A i := Matrix.of fun j k => z i (j,k)
    have w : m.Vec (M *ᵥ y) (fun i => A i *ᵥ m.cast y i) :=
      fun j => m.sum _ fun k => m.mul (v (j,k)) (m.cast_vec y k)
    have g : Tendsto (fun i => matrixMaxNorm (A i)) u (𝓝 (matrixMaxNorm M)) := m.eu v
    exact le_of_tendsto_of_tendsto' (m.rate_lim P L w)
      (((g.rpow_const (.inr (temp u P).le)).const_mul _).mul (m.rate_cast P N y))
      fun i => (P i).batch (b i) _
  sum := by
    intro X _ _ s L J _ hs hL b hb hw a
    have wb := (inv_pos.mpr hb).le
    exact le_of_tendsto_of_tendsto'
      ((m.rate_lim P L (m.vsum fun j => m.cast_vec (a j))).rpow_const (.inr wb))
      (tendsto_finsetSum _ fun j _ => (m.rate_cast P L (a j)).rpow_const (.inr wb))
      fun i => (P i).sum hs hL hb hw _
  direct := by
    intro X _ _ s L J _ a h hs hL hw
    have wb := (inv_pos.mpr hw).le
    refine tendsto_nhds_unique_of_eventuallyEq
      ((m.rate_lim P L (m.vsum fun j => m.cast_vec (a j))).rpow_const (.inr wb))
      (tendsto_finsetSum _ fun j _ => (m.rate_cast P L (a j)).rpow_const (.inr wb))
      (.of_forall fun i => (P i).direct ?_ hs hL hw)
    intro p hp j k x y r hj hk
    exact h p hp j k x y r (fun e => hj (by simp [cast,e,m.rep_zero]))
      (fun e => hk (by simp [cast,e,m.rep_zero]))

lemma price_lim [Finite X] [Nonempty X] (L : Layout Plane X) {a x} (h : m.Vec a x) :
    Tendsto (fun i => (P i).ρ L (x i)) u (𝓝 ((m.price P).ρ L a)) :=
  m.rate_lim P L h

end UltralimitPriceModel

instance : CompactSpace (NonarchimedeanPrice F t) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun u _ => ?_⟩
  let m : UltralimitPriceModel F (fun _ => F) u := {
    R a x := (fun _ => a) = x
    total := fun _ => ⟨_,rfl⟩
    zero := rfl
    one := rfl
    neg := by rintro _ _ rfl; rfl
    add := by rintro _ _ _ _ rfl rfl; rfl
    mul := by rintro _ _ _ _ rfl rfl; rfl
    norm := by rintro _ _ rfl; exact tendsto_const_nhds }
  exact ⟨m.price id, trivial, tendsto_id'.mp (NonarchimedeanPrice.tendsto_iff.mpr
    (fun L x => m.price_lim id L (fun _ => rfl)))⟩

lemma isClosed_localProfileBound (t : ℝ) (v : Profile) (σ : ℂ → F) (K : Subfield ℂ) :
    IsClosed {P : NonarchimedeanPrice F t | LocalProfileBound P v σ K} := by
  rw [isClosed_iff_frequently]
  intro P h
  change ∃ᶠ Q in 𝓝 P, LocalProfileBound Q v σ K at h
  exact
    { upper := fun L _ hx => le_of_tendsto_of_tendsto_of_frequently
        ((NonarchimedeanPrice.continuous_const_ρ t L _).tendsto P) tendsto_const_nhds
        (h.mono fun _ hQ => hQ.upper L hx) }

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
