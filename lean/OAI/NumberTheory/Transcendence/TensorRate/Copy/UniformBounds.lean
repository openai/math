module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Estimates
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Kirszbraun

/-!
# Uniform bounds and coupons

A uniform bound, originally on a set of terminals, is equivalently
tested by prices globally dominated in distance. This lets us contract
networks of uniformly priced ingredients.

Probe wires convert flat upper bounds to uniform ones; we use
global compactness rather than an ultralimit.
Compare Tensor.Flat.Compact (plane).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

variable {K E : Type} [Field K]

/-! ## Prices compatible with the geometry -/

section
variable [Dist E]

/-- Wire distances bounded by the ambient distances. -/
def Short (p : Price K E) : Prop := ∀ a b, p.d a b ≤ dist a b

variable {x : Obj K E} {s : Finset E} {c : ℝ} {p : Price K E}

lemma Short.on (hp : Short p) (s : Finset E) : ShortOn s p := fun a _ b _ => hp a b

lemma Uniform.short (h : Uniform s x c) (hp : Short p) : Fits p x c := h p (hp.on s)

instance : T2Space (Spatial K E) :=
  inferInstanceAs (T2Space {p : Price K E // p.d = dist})

instance : CompactSpace (Spatial K E) := by
  have h : IsCompact {p : Price K E | p.d = dist} := by
    refine (Price.compact dist).of_isClosed_subset ?_ (fun p hp a b => (congrFun (congrFun hp a) b).le)
    simp only [funext_iff,Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (Price.continuous_d ..) continuous_const
  exact isCompact_iff_compactSpace.mp h

lemma spatial_cont (x : Obj K E) : Continuous (fun p : Spatial K E => p.1 x) :=
  (Price.continuous_eval x).comp continuous_subtype_val

lemma le_P (r : Spatial K E) (x) : r.1 x ≤ P x :=
  le_ciSup (isCompact_range (spatial_cont x)).bddAbove r

lemma attains [Nonempty (Spatial K E)] (x : Obj K E) :
    ∃ r : Spatial K E, r.1 x = P x := by
  obtain ⟨r,-,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (spatial_cont x).continuousOn
  exact ⟨r, le_antisymm (le_P r x) (ciSup_le (fun _ => h (Set.mem_univ _)))⟩

lemma P_bound [Nonempty (Spatial K E)] (h : ∀ p : Spatial K E, p.1 x ≤ c) : P x ≤ c :=
  ciSup_le h

lemma Spatial.lift {F : Type} [Field F] (σ : K →+* F) (p : Spatial K E) :
    ∃ r : Spatial F E, ∀ x, r.1 (Obj.base σ x) = p.1 x := by
  obtain ⟨r,h⟩ := extend_field σ p.1
  exact ⟨⟨r,(extended_d σ p.1 r h).trans p.2⟩,h⟩

lemma spatial_exists [CharZero K] (flat : AdmitsRationalPrice E) : Nonempty (Spatial K E) := by
  obtain ⟨p,hp⟩ := flat
  obtain ⟨r,-⟩ := Spatial.lift (algebraMap ℚ K) (E := E) ⟨p,hp⟩
  exact ⟨r⟩

lemma uniform_iff [PriceHull] :
    Uniform s x c ↔
      ∀ (T : Type) [MetricSpace T] [CompleteSpace T] (p : Spatial K T)
        (f : E → T), (∀ a ∈ s, ∀ b ∈ s, dist (f a) (f b) ≤ dist a b) →
        Fits p.1 (Obj.map f x) c := by
  constructor
  · intro h T _ _ p f g
    refine fits_pull.mp (h _ ?_)
    intro a ha b hb
    rw [Price.d_pull, p.2]
    exact g a ha b hb
  · intro h p hp
    obtain ⟨T,_,_,_,q,f,hq,rfl⟩ := PriceHull.hull p
    refine fits_pull.mpr (h T ⟨q,hq⟩ f (fun a ha b hb => ?_))
    simpa [hq] using hp a ha b hb

end

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Finset E}

section
variable [PriceHull]

lemma ShortOn.global {p : Price K E} (hp : ShortOn s p) :
    ∃ q : Price K E, Short q ∧ ∀ x : Obj K E, x.supp ⊆ s → q x = p x := by
  obtain ⟨T,_,_,_,q,f,hq,rfl⟩ := PriceHull.hull p
  have h : LipschitzOnWith 1 f s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    simpa [hq] using hp a ha b hb
  have := FiniteDimensional.complete ℝ E
  obtain ⟨g,hg,e⟩ := Kirszbraun.extend h
  refine ⟨q.pull g, fun a b => ?_, fun x hx => ?_⟩
  · simpa [hq] using hg.dist_le_mul a b
  · rw [Price.pull_apply, Price.pull_apply, Obj.map_congr (e.mono hx)]

lemma Uniform.of_short {x : Obj K E} (hx : x.supp ⊆ s) {c}
    (h : ∀ p : Price K E, Short p → Fits p x c) : Uniform s x c := by
  intro p hp z
  obtain ⟨q,hq,e⟩ := hp.global
  rw [←e x hx]
  exact h q hq z

lemma Uniform.contract {I : Type} [Fintype I]
    {t : I → Finset E} {x : I → Obj K E} {c : I → ℝ}
    (h : ∀ i, Uniform (t i) (x i) (c i)) {y : Obj K E}
    (hy : y.supp ⊆ s) (build : (∏ i, x i).Res y) :
    Uniform s y (∑ i, c i) :=
  of_short hy fun _ hp => (Fits.prod (fun i => (h i).short hp)).res build

end

/-! ## Probes -/

variable [MeasurableSpace E] [BorelSpace E]

lemma probes_general {I : Type} [Finite I] {f : I → Price K E → ℝ}
    (hf : ∀ i, Continuous (f i))
    (h : ∀ p : Spatial K E, ∀ i, f i p.1 < 0) :
    ∃ b : Bundle E, Probes b ∧
      ∀ p : Price K E, Short p → ∀ i,
        f i p + p (tensorObj b.layout (b.Y K)) ≤ b.charge W := by
  let Tests := {t : E × E × ℕ // t.1 = t.2.1 → t.2.2 = 0}
  let x (t : Tests) := t.val.1
  let y (t : Tests) := t.val.2.1
  let n (t : Tests) := t.val.2.2
  let loss (p : Price K E) t := dist (x t) (y t) - p.d (x t) (y t)
  let U t := {p | ∀ i, f i p < n t * loss p t}
  have ho (t) : IsOpen (U t) := by
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (hf i) <|
      continuous_const.mul (continuous_const.sub (Price.continuous_d ..)))
  have cover : {p : Price K E | Short p} ⊆ ⋃ t, U t := by
    intro p hp
    apply Set.mem_iUnion.mpr
    by_cases e : p.d = dist
    · refine ⟨⟨⟨0,0,0⟩, fun _ => rfl⟩, fun i => ?_⟩
      simpa [n] using h ⟨p,e⟩ i
    obtain ⟨a,b,g⟩ : ∃ a b, p.d a b < dist a b := by
      by_contra! he
      exact e (funext fun a => funext fun b => (hp a b).antisymm (he a b))
    obtain ⟨M,hM⟩ := (Set.finite_range (fun i => f i p)).bddAbove
    obtain ⟨k,hk⟩ := exists_nat_gt (M / (dist a b - p.d a b))
    have he : a ≠ b := dist_pos.mp (lt_of_le_of_lt (p.d_nonneg ..) g)
    exact ⟨⟨⟨a,b,k⟩,fun h => (he h).elim⟩, fun i =>
      lt_of_le_of_lt (hM (Set.mem_range_self i)) ((div_lt_iff₀ (sub_pos.mpr g)).mp hk)⟩
  obtain ⟨s,hs⟩ := (Price.compact dist).elim_finite_subcover U ho cover
  let b : Bundle E := {
    J := Σ t : s, Fin (n t)
    A := fun _ => Fin 2
    P := fun _ => Bool
    loc := fun j u => if u then y j.1 else x j.1
  }
  have ends (j : b.J) : b.ends j = {x j.1, y j.1} := by
    ext
    simp [Bundle.ends,b, or_comm]
  refine ⟨b, fun j => ⟨by simp [b], by simp [b], ?_⟩, ?_⟩
  · have e : x j.1 ≠ y j.1 := fun h => (Nat.ne_of_gt (Fin.pos j.2)) (j.1.val.property h)
    rintro (_|_) (_|_) eq
    · rfl
    · exact (e eq).elim
    · exact (e eq.symm).elim
    · rfl
  · intro p hp i
    obtain ⟨t,ht,g⟩ := Set.mem_iUnion₂.mp (hs hp)
    rw [← le_sub_iff_add_le, price_Y]
    simp only [Bundle.charge, ← Finset.sum_sub_distrib, ends, W_pair,wid_pair]
    simp only [b, bits_two, mul_one, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact (g i).le.trans (Finset.single_le_sum
      (f := fun t : s => n t * loss p t)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hp ..)))
      (Finset.mem_univ (⟨t,ht⟩ : s)))

lemma probes [PriceHull] (s : Finset E) {I : Type} [Fintype I]
    (x : I → Obj K E) (c : I → ℝ)
    (h : ∀ i, x i ≠ 0 → ∀ p : Spatial K E, p.1 (x i) < c i) :
    ∃ u, s ⊆ u ∧ ∃ b : Bundle E, Probes b ∧ b.On u ∧
      ∀ p : Price K E, ShortOn u p → ∀ i, x i ≠ 0 →
        p (x i) + p (tensorObj b.layout (b.Y K)) ≤ c i + b.charge W := by
  let f (i : {i | x i ≠ 0}) (p : Price K E) := p (x i) - c i
  obtain ⟨b,hb,g⟩ := probes_general (f := f)
    (fun _ => (Price.continuous_eval _).sub continuous_const)
    (fun p i => sub_neg.mpr (h _ i.2 p))
  let u := (s ∪ Finset.univ.biUnion b.ends) ∪
    Finset.univ.biUnion (fun i => (x i).finite_supp.toFinset)
  have hu : b.On u := fun j i =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_univ _, b.mem_ends j i⟩))
  refine ⟨u,Finset.subset_union_left.trans Finset.subset_union_left,b,hb,hu, ?_⟩
  intro p hp i zi
  obtain ⟨q,hq,e⟩ := hp.global
  have hx : (x i).supp ⊆ u := fun a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr ha⟩)
  rw [←e _ hx, ←e _ (tensorObj_supp.trans hu.supp)]
  have h' : q (x i) - c i + q (tensorObj b.layout (b.Y K)) ≤ _ := g q hq ⟨i,zi⟩
  linarith only [h']

variable (F : Type) [RCLike F]

lemma not_nf : ¬ NumberField F := by
  intro h
  -- As in OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant.Line.Base
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact not_countable (algebraMap ℝ F).injective.countable

theorem calculus [PriceHull]
    (width : ∀ p : Spatial F E, wid p.1 = W) :
    Calculus F E where
  not_nf := not_nf F
  lift := Spatial.lift _
  exists_spatial := spatial_exists
  compact := inferInstance
  le_P := le_P
  attains _ := attains
  ideal p b := by rw [price_Y, width]
  extend _ hs p := by
    have := hs.to_subtype
    exact pull_extend Subtype.val_injective p
  units _ _ _ := units
  distortion_test _ _ := distortion_test
  cost_mul _ _ _ _ _ := Cost.mul
  cost_res _ _ _ _ := Cost.res
  cost_sum _ _ h _ _ _ _ _ hL _ _ g := Cost.sum g h hL
  uniform_iff _ _ _ := uniform_iff
  lipschitz _ _ _ _ hr h _ := h.lipschitz hr
  uniform_cost _ _ hs _ _ h := h.cost hs
  contract _ _ _ _ _ _ h _ := Uniform.contract h
  probes := probes

end OAI.NumberTheory.Transcendence.TensorRate.Copy
