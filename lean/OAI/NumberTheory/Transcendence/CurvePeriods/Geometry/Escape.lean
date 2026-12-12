module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Marks
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.IntegerHeight
import Mathlib.NumberTheory.Height.NumberField

/-! # Escape from proper subspaces

Linear algebra of escape. Every sequence in a finite-dimensional
space admits a subsequence escaping within some subspace. Extracting
an escaping sequence from failures of finite-union containment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function Filter

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {d : Type}

namespace Escapes

variable {X Y : Type} {x : X → V} {l : Filter X}

lemma comp (h : Escapes K x l) {g : Y → X} {l' : Filter Y} (hg : Tendsto g l' l) :
    Escapes K (x ∘ g) l' :=
  fun U hU => hg.eventually (h U hU)

lemma congr (h : Escapes K x l) {y : X → V} (he : x =ᶠ[l] y) :
    Escapes K y l := by
  intro U hU
  filter_upwards [he,h U hU] with i hi hx
  rwa [← hi]


lemma eventually_ne [Nontrivial V] (h : Escapes K x l) : ∀ᶠ i in l, x i ≠ 0 :=
  (h ⊥ bot_ne_top).mono fun _ hx he => hx (Submodule.mem_bot _ |>.mpr he)

lemma eval_ne (h : Escapes K x l) {f : V →ₗ[K] W} (hf : f ≠ 0) :
    ∀ᶠ i in l, f (x i) ≠ 0 :=
  h (LinearMap.ker f) (mt LinearMap.ker_eq_top.mp hf)

lemma smul (h : Escapes K x l) {c : X → K} (hc : ∀ᶠ i in l, c i ≠ 0) :
    Escapes K (fun i => c i • x i) l := by
  intro U hU
  filter_upwards [hc, h U hU] with i hi hx hcx
  exact hx (by simpa [hi] using U.smul_mem (c i)⁻¹ hcx)

/-- Map by a linear transformation, possibly to a space over a
different field, whose range spans. -/
lemma map_span {L : Type} [Field L] [Module L W] [Algebra K L] [IsScalarTower K L W]
    (h : Escapes K x l) {f : V →ₗ[K] W}
    (hf : Submodule.span L (Set.range f) = ⊤) :
    Escapes L (fun i => f (x i)) l := by
  intro U hU
  change ∀ᶠ i in l, x i ∉ (U.restrictScalars K).comap f
  apply h
  intro he
  refine hU (top_unique (hf.ge.trans (Submodule.span_le.mpr ?_)))
  rintro _ ⟨v,rfl⟩
  change v ∈ (U.restrictScalars K).comap f
  rw [he]; trivial

lemma map (h : Escapes K x l) {f : V →ₗ[K] W} (hf : Surjective f) :
    Escapes K (fun i => f (x i)) l :=
  h.map_span (by rw [hf.range_eq, Submodule.span_univ])

lemma avoids (h : Escapes K x l) (S : Finset (Submodule K V)) (hS : ∀ U ∈ S, U ≠ ⊤) :
    ∀ᶠ i in l, ∀ U ∈ S, x i ∉ U :=
  (eventually_all_finset S).mpr fun U hu => h U (hS U hu)

variable {x : X → d → K}

/-- All coordinates eventually nonzero (separately). -/
lemma coord (h : Escapes K x l) (j : d) : ∀ᶠ i in l, x i j ≠ 0 := by
  apply h.eval_ne (f := LinearMap.proj j)
  intro he
  exact one_ne_zero (DFunLike.congr_fun he (fun _ => 1))

lemma baseChange [Finite d] (h : Escapes K x l) (L : Type) [Field L] [Algebra K L] :
    Escapes L (fun i j => algebraMap K L (x i j)) l := by
  classical
  let f : (d → K) →ₗ[K] (d → L) :=
    LinearMap.pi fun j => (Algebra.linearMap K L).comp (LinearMap.proj j)
  apply h.map_span (f := f)
  refine top_unique ((Pi.basisFun L d).span_eq.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨j,rfl⟩
  refine ⟨Pi.basisFun K d j, ?_⟩
  ext k
  change algebraMap K L ((Pi.basisFun K d j) k) = _
  simp [Pi.single_apply]

end Escapes

variable (K)

/-- Select a subsequence escaping in some subspace. -/
lemma escapes_in_subspace [FiniteDimensional K V] (x : ℕ → V) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : Submodule K V) (y : ℕ → U),
      Escapes K y atTop ∧ ∀ i, (y i : V) = x (φ i) := by
  let S := {U : Submodule K V | ∃ᶠ n in atTop, x n ∈ U}
  have : S.Nonempty := ⟨⊤, (Eventually.of_forall (fun _ => trivial)).frequently⟩
  obtain ⟨U,hU,hmin⟩ := wellFounded_lt.has_min S this
  obtain ⟨φ,hφ,hx⟩ := extraction_of_frequently_atTop hU
  refine ⟨φ,hφ,U,fun i => ⟨_,hx i⟩, ?_, fun i => rfl⟩
  intro T hT
  have hlt : T.map U.subtype < U := by
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨y,_,rfl⟩; exact y.prop
    · intro he
      apply hT
      rw [← Submodule.comap_map_eq_of_injective U.subtype_injective T, he]
      exact top_unique fun y _ => y.prop
  have he : ∀ᶠ n in atTop, x n ∉ T.map U.subtype :=
    not_frequently.mp fun h => hmin _ h hlt
  exact (hφ.tendsto_atTop.eventually he).mono fun i hi hm =>
    hi ⟨⟨_,hx i⟩,hm,rfl⟩

lemma countable_subspaces (V : Type) [AddCommGroup V] [Module K V]
    [Countable K] [FiniteDimensional K V] :
    Countable (Submodule K V) := by
  have : Countable V := (finBasis K V).equivFun.injective.countable
  have hs : Surjective (fun S : Finset V => Submodule.span K (S : Set V)) :=
    fun U => IsNoetherian.noetherian U
  exact hs.countable

/-- Diagonalize failures of finite-union containment over
a countable base field. The parameter n allows varying the bad
set at each stage. -/
lemma exists_escaping_seq [Countable K] [FiniteDimensional K V] (P : ℕ → V → Prop)
    (h : ∀ (n : ℕ) (S : Finset (Submodule K V)), (∀ U ∈ S, U ≠ ⊤) →
      ∃ v, P n v ∧ ∀ U ∈ S, v ∉ U) :
    ∃ x : ℕ → V, Escapes K x atTop ∧ ∀ n, P n (x n) := by
  classical
  have := countable_subspaces K V
  obtain ⟨S,hS⟩ := exists_seq_tendsto (atTop : Filter (Finset (Submodule K V)))
  choose x hx hx' using fun n => h n ((S n).filter (· ≠ ⊤)) (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨x,fun U hU => ?_,hx⟩
  filter_upwards [hS.eventually (eventually_ge_atTop {U})] with n hn
  exact hx' n U (Finset.mem_filter.mpr ⟨hn (Finset.mem_singleton_self _),hU⟩)

variable {K} {X : Type} {l : Filter X} {x : X → d → K}

lemma Escapes.ratio (h : Escapes K x l) {a b : d} (hne : a ≠ b) :
    Tendsto (fun i => x i a / x i b) l cofinite := by
  classical
  have hp (c : K) : ∀ᶠ i in l, x i a / x i b ≠ c := by
    let f : (d → K) →ₗ[K] K := LinearMap.proj a - c • LinearMap.proj b
    have hf : f ≠ 0 := by
      intro e
      have := DFunLike.congr_fun e (Pi.single a 1)
      simp [f, Pi.single_eq_of_ne hne.symm] at this
    filter_upwards [h.eval_ne hf, h.coord b] with i hi hb he
    exact hi (sub_eq_zero.mpr ((div_eq_iff hb).mp he))
  intro S hS
  have : ∀ᶠ i in l, ∀ c ∈ Sᶜ, x i a / x i b ≠ c :=
    (eventually_all_finite (show Sᶜ.Finite from hS)).mpr fun c _ => hp c
  exact this.mono fun i hi => by_contra (fun hn => hi _ hn rfl)

/-- Projective height tends to infinity along an escape (dimension ≥ 2). -/
lemma Escapes.tendsto_projHt [NumberField K] [Fintype d] (h : Escapes K x l)
    (hd : 2 ≤ Fintype.card d) : Tendsto (fun i => projHt (x i)) l atTop := by
  obtain ⟨a,b,hne⟩ := Fintype.one_lt_card_iff.mp hd
  have ht := ((northcott_iff_tendsto (Height.logHeight₁ (K := K))).mp inferInstance).comp
    (h.ratio hne)
  simp_rw [projHt_eq_height]
  apply Tendsto.atTop_div_const (by exact_mod_cast Module.finrank_pos)
  refine tendsto_atTop_mono (fun i => ?_) ht
  rw [comp_apply, Height.logHeight₁_div_eq_logHeight]
  rw [show ![x i a,x i b] = x i ∘ ![a,b] by ext j; fin_cases j <;> rfl]
  exact Height.logHeight_comp_le ..

end OAI.NumberTheory.Transcendence.CurvePeriods
