module

public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Cancel
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import OAI.NumberTheory.Transcendence.Groups.Group.Regular
import OAI.NumberTheory.Transcendence.Exponential.Displacement.Interpolation
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# From absence of displacement witnesses to the character obstruction

Using `lift_matrix_of_no_witness`. Here we reduce `CancelToChar` to
`CharacterInputs`, a list of general results needed from algebraic
groups and scale-field theory.

## Strategy

Fix the scale and consider a pair (p, y) consisting of the period
matrix (shifted into G) and the exponential value, both in the scale
field. Suppose y is algebraic over K(p). For any test equation over
K on the pair, the lifting lemma gives an algebraic subgroup of
G × Gm, surjective onto G and preserving the equation on the orbit
of the pair. Indeed take the Zariski closure of the subgroup of
algebraic translations lifting to automorphisms fixing a specified
finite subset of K (parameters of the test); projection surjects
because the image is closed and contains all N-th powers of algebraic
elements of G for some N. Genericity follows by taking tests purely
on the period matrix (and y = 1).

For a test equation coming from an algebraic dependence with
finite fiber at p, the projection kernel must be finite; hence a
power of the Gm character descends. It is rational since the
subgroup itself is defined over the algebraic numbers. To see the
character-normalized value is algebraic over K, show its conjugates
are obtained by taking the same normalized value at some point in
that finite fiber: translate the pair on the right so after applying
the automorphism, the matrix entry of the pair is again p.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement

open Groups Arith Matrix Set

variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[expose] public section

/-- General ingredients from algebraic groups. -/
structure CharacterGroupInputs (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  equations (K : IntermediateField qbar ℂ) (s : Set (GL ι ℂ)) (x : GL ι ℂ) :
    (∀ f ∈ GLRelations K s, MvPolynomial.aeval (glEntries x) f = 0) →
      x ∈ zClosureOver K s
  powers (G : Subgroup (GL ι ℂ)) :
    ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
    DefinedOver qbar (G : Set (GL ι ℂ)) →
    ∀ n : ℕ, 0 < n →
      (G : Set (GL ι ℂ)) ⊆ zClosure ((fun g => g ^ n) ''
        {g : GL ι ℂ | g ∈ G ∧ IsRationalPoint qbar g})
  closure_subgroup (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ∃ H' : Subgroup (GL ι ℂ × ℂˣ), (H' : Set (GL ι ℂ × ℂˣ)) = zClosure (H : Set (GL ι ℂ × ℂˣ))
  fst_closed (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (Prod.fst '' (H : Set (GL ι ℂ × ℂˣ)))
  descend (H : Subgroup (GL ι ℂ × ℂˣ)) (G : Subgroup (GL ι ℂ))
      (f : H →* G) (g : H →* ℂˣ) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (G : Set (GL ι ℂ)) →
    Regular f → Regular g → Function.Surjective f → f.ker ≤ g.ker →
    ∃ χ : G →* ℂˣ, Regular χ ∧ ∀ x, χ (f x) = g x

structure CharacterInputs : Prop where
  groups (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι
  uncountable (σ : Scale) : ¬ (σ.S : Set ℂ).Countable

end

namespace Character

private abbrev Pair (ι : Type) [Fintype ι] [DecidableEq ι] := GL ι ℂ × ℂˣ

variable {K S : IntermediateField qbar ℂ} {G : Subgroup (GL ι ℂ)}
    {p : GL ι ℂ} {y : ℂˣ}

/-! ## Test equations

In both the genericity and character arguments we use a single test
equation on the period/value pair, polynomial with coefficients in K;
therefore it is defined over a finite set of K parameters. -/

/-- A test function. -/
private structure Test (K : IntermediateField qbar ℂ) (f : Pair ι → ℂ) : Prop where
  regular : Regular f
  support : ∃ s ⊆ (K : Set ℂ), s.Finite ∧ ∀ σ : GalC, (∀ a ∈ s, σ a = a) →
    ∀ x, σ (f x) = f (twist σ x)

private theorem Test.fixed {f : Pair ι → ℂ} (hf : Test K f) {σ : GalC} (hσ : Fixes σ K) :
    ∀ x, σ (f x) = f (twist σ x) := by
  obtain ⟨s, hs, -, h⟩ := hf.support
  exact h σ fun a ha => hσ ⟨a, hs ha⟩

private theorem Test.mul {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f * g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.mul hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.mul_apply, map_mul,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]

private theorem Test.add {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f + g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.add hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.add_apply, map_add,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]

private theorem Test.const {a : ℂ} (ha : a ∈ K) :
    Test K (fun _ : Pair ι => a) :=
  ⟨regular_const, {a}, singleton_subset_iff.mpr ha, finite_singleton _,
    fun _ h _ => h a (mem_singleton _)⟩

private def tests (K : IntermediateField qbar ℂ) : Subsemiring (Pair ι → ℂ) where
  carrier := {f | Test K f}
  add_mem' := Test.add
  mul_mem' := Test.mul
  one_mem' := Test.const (one_mem K)
  zero_mem' := Test.const (zero_mem K)

private theorem test_entry (b : Bool × ι × ι) :
    Test K (fun x : Pair ι => glEntries x.1 b) := by
  constructor
  · rcases b with ⟨(_|_), i, j⟩
    · exact regular_fst.units_val.matrix_apply i j
    · exact regular_fst.inv.units_val.matrix_apply i j
  · refine ⟨∅, empty_subset _, finite_empty, fun σ _ x => ?_⟩
    rw [twist_fst, twist_gl_eq_map, glEntries_map]
    rfl

private theorem test_entries (f : MvPolynomial (Bool × ι × ι) K) :
    Test K (fun x : Pair ι => MvPolynomial.aeval (glEntries x.1) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact Test.const a.prop
  | add _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X _ i hf =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hf.mul (test_entry _)

private theorem test_value : Test K (fun x : Pair ι => (x.2 : ℂ)) :=
  ⟨regular_snd.units_val, ∅, empty_subset _, finite_empty, fun _ _ _ => rfl⟩

open IntermediateField in
private theorem finite_test_of_algebraic
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ)) :
    ∃ f, Test K f ∧ f (p, y) = 0 ∧ {z : ℂˣ | f (p, z) = 0}.Finite := by
  obtain ⟨q, ne, hy⟩ := hy
  have le : K ⊔ matrixField qbar p ≤ K.adjoinSet (Set.range (glEntries p)) :=
    sup_le (le_adjoinSet ..) (matrixField_le_iff.mpr
      fun i j => subset_adjoinSet _ _ ⟨(false, i, j), rfl⟩)
  let n := q.natDegree + 1
  obtain ⟨d, hd, a, ha⟩ := clear_of_adjoin (K := K) (x := glEntries p)
    (z := fun i : Fin n => (q.coeff i.val : ℂ)) (fun i => le (q.coeff i.val).prop)
  let f : Pair ι → ℂ :=
    ∑ i : Fin n, (fun x => MvPolynomial.aeval (glEntries x.1) (a i))
      * (fun x => (x.2 : ℂ)) ^ i.val
  have eq (z : ℂˣ) :
      f (p, z) = MvPolynomial.aeval (glEntries p) d * Polynomial.aeval (z : ℂ) q := by
    rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    simp only [f, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, ← ha, mul_assoc]
    rfl
  refine ⟨f, ?_, by rw [eq, hy, mul_zero], ?_⟩
  · change f ∈ tests K
    unfold f
    apply sum_mem
    intro i _
    apply mul_mem
    · exact test_entries _
    apply pow_mem
    exact test_value
  · apply Finite.of_injOn (f := fun z : ℂˣ => (z : ℂ)) _ _ (q.rootSet_finite ℂ)
    · intro z hz
      simp only [mem_ofPred_eq, eq, mul_eq_zero] at hz
      exact Polynomial.mem_rootSet.mpr ⟨ne, hz.resolve_left hd⟩
    · exact fun _ _ _ _ => Units.ext

/-! ## Lift groups -/

/-- For a given period-value pair, any test equation that it satisfies
also holds along its right orbit under some algebraic subgroup H of
GL × Gm surjecting onto G. -/
private def Lifts (G : Subgroup (GL ι ℂ)) (K : IntermediateField qbar ℂ)
    (a : Pair ι) : Prop :=
  ∀ f, Test K f → f a = 0 →
    ∃ H : Subgroup (Pair ι), ZClosed (H : Set (Pair ι)) ∧
      DefinedOver qbar (H : Set (Pair ι)) ∧
      Prod.fst '' (H : Set (Pair ι)) = G ∧
      ∀ x ∈ H, f (a * x) = 0

private def rawGroup (G : Subgroup (GL ι ℂ)) (s : Set ℂ) (a : Pair ι) :
    Subgroup (Pair ι) where
  carrier := {x | x.1 ∈ G ∧ IsRationalPoint qbar x ∧
    ∃ σ : GalC, Fixes σ qbar ∧ (∀ z ∈ s, σ z = z) ∧ twist σ a = a * x}
  one_mem' :=
    ⟨G.one_mem, isRationalPoint_one, .refl _, Fixes.refl _, fun _ _ => rfl,
      by rw [twist_refl, mul_one]⟩
  mul_mem' := by
    rintro x y ⟨hx, rx, σ, hσ, sσ, ax⟩ ⟨hy, ry, τ, hτ, sτ, ay⟩
    refine ⟨G.mul_mem hx hy, rx.mul ry, τ.trans σ, hτ.trans hσ,
      fun z hz => by rw [RingEquiv.trans_apply, sτ _ hz, sσ _ hz], ?_⟩
    rw [twist_trans, ay, twist_mul, ry σ hσ, ax, mul_assoc]
  inv_mem' := by
    rintro x ⟨hx, rx, σ, hσ, sσ, ax⟩
    exact ⟨G.inv_mem hx, rx.inv, σ.symm, hσ.symm,
      fun z hz => σ.injective (by rw [RingEquiv.apply_symm_apply, sσ _ hz]),
      by rw [← rx σ.symm hσ.symm, eq_mul_inv_iff_mul_eq,
        ← twist_mul, ← ax, twist_symm_twist]⟩

private structure Setting (G : Subgroup (GL ι ℂ)) : Prop where
  facts : CharacterGroupInputs ι
  closed : ZClosed (G : Set (GL ι ℂ))
  connected : ZConnected (G : Set (GL ι ℂ))
  defined : DefinedOver qbar (G : Set (GL ι ℂ))

private theorem lifts_of_powers (hG : Setting G) {a : Pair ι}
    (lift : ∀ s ⊆ (K : Set ℂ), s.Finite →
      ∃ n : ℕ, 0 < n ∧ ∀ g ∈ G, IsRationalPoint qbar g →
        ∃ c, (g ^ n, c) ∈ rawGroup G s a) :
    Lifts G K a := by
  intro f hf hfa
  obtain ⟨s, hs, fs, supp⟩ := hf.support
  let R := rawGroup G s a
  obtain ⟨H, he⟩ := hG.facts.closure_subgroup R
  have le : (R : Set (Pair ι)) ⊆ H := he.symm ▸ subset_zClosure
  have hc : ZClosed (H : Set (Pair ι)) := he.symm ▸ zClosed_zClosure
  refine ⟨H, hc, ?_, Subset.antisymm ?_ ?_, ?_⟩
  · rw [he]
    exact (DefinedOver.of_isRationalPoint fun _ hx => hx.2.1).zClosure
  · rw [he, image_subset_iff]
    exact zClosure_minimal (fun _ hx => hx.1) (hG.closed.preimage regular_fst)
  · obtain ⟨n, hn, lift'⟩ := lift s hs fs
    refine (hG.facts.powers G hG.closed hG.connected hG.defined n hn).trans
      (zClosure_minimal ?_ (hG.facts.fst_closed H hc))
    rintro _ ⟨g, ⟨hg, rat⟩, rfl⟩
    obtain ⟨c, h⟩ := lift' g hg rat
    exact ⟨_, le h, rfl⟩
  · have reg : Regular (fun x => f (a * x)) :=
      hf.regular.comp (regular_const.mul regular_id)
    change (H : Set (Pair ι)) ⊆ {x | f (a * x) = 0}
    rw [he]
    refine zClosure_minimal ?_ reg.zClosed_eq_zero
    rintro x ⟨-, -, σ, -, sσ, ax⟩
    rw [mem_ofPred_eq, ← ax, ← supp σ sσ, hfa, map_zero]

private theorem rational_iff_mem (z : ℂ) :
    IsRationalPoint qbar z ↔ z ∈ qbar :=
  ⟨fun h => (Fields.fixed_iff_mem qbar _).mp fun σ => h _ (fixes_algEquiv σ),
    fun h _ hσ => hσ ⟨z, h⟩⟩

private theorem entries_mem (hp : IsRationalPoint qbar p) :
    ∀ i j, p i j ∈ qbar := by
  simpa only [isRationalPoint_gl_iff, isRationalPoint_matrix_iff, rational_iff_mem] using hp

private theorem lifts_of_no_witness (hG : Setting G) (hk : K ≤ S)
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ))
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ,
        Witness G (glueCoords (M * p).val z) (c * (y : ℂ) ^ m) → False) :
    Lifts G K (p, y) := by
  apply lifts_of_powers hG
  intro s hs fin
  obtain ⟨n, hn, lift⟩ := lift_matrix_of_no_witness (G := G) (p := p)
    hS (hy.mono_base (sup_le_sup hk le_rfl)) h fin (fun _ ha => hk (hs ha))
  refine ⟨n, hn, fun g hg rat => ?_⟩
  obtain ⟨σ, pσ, ⟨c, hc, ne, yσ⟩, sσ⟩ := lift g hg (entries_mem rat)
  have rat' : IsRationalPoint qbar (g ^ n) :=
    fun τ hτ => by rw [twist_pow, rat τ hτ]
  exact ⟨Units.mk0 c ne, G.pow_mem hg _,
    isRationalPoint_prod_iff.mpr ⟨rat', isRationalPoint_units_iff.mpr
      ((rational_iff_mem _).mpr hc)⟩,
    σ.toRingEquiv, fixes_algEquiv σ, sσ, Prod.ext pσ
      (Units.ext (yσ.trans (mul_comm ..)))⟩

/-! ## Genericity from lifts -/

private theorem generic (hG : Setting G)
    (lift : Lifts G K (p, y)) (hp : p ∈ G) :
    zClosureOver K {p} = (G : Set (GL ι ℂ)) := by
  refine Subset.antisymm (zClosureOver_minimal (singleton_subset_iff.mpr hp)
    hG.closed (hG.defined.mono K)) (fun q hq => ?_)
  apply hG.facts.equations
  intro f hf
  obtain ⟨H, -, -, surj, rel⟩ := lift _ (test_entries f) (hf p (mem_singleton _))
  obtain ⟨x, hx, hx'⟩ := surj.symm.subset (G.mul_mem (G.inv_mem hp) hq)
  simpa only [Prod.fst_mul, hx', mul_inv_cancel_left] using rel x hx

/-! ## Character from finite-fiber lifts -/

variable {H : Subgroup (Pair ι)}

private theorem character_of_finite_kernel (hG : Setting G)
    (hc : ZClosed (H : Set (Pair ι))) (hd : DefinedOver qbar (H : Set (Pair ι)))
    (im : Prod.fst '' (H : Set (Pair ι)) = G)
    (fin : {c | (1, c) ∈ H}.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      ∀ (g : G) (c), (g.val, c) ∈ H → χ g = c ^ n := by
  let ker := H.comap (MonoidHom.inr (GL ι ℂ) ℂˣ)
  have : Finite ker := fin.to_subtype
  let n := Nat.card ker
  let φ : H →* G := ((MonoidHom.fst _ _).domRestrict H).codRestrict G
    (fun x => im.subset (mem_image_of_mem _ x.prop))
  let ψ : H →* ℂˣ := (powMonoidHom n).comp ((MonoidHom.snd _ _).domRestrict H)
  have surj : Function.Surjective φ := fun g => by
    obtain ⟨x, hx, e⟩ := im.symm.subset g.prop
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have le : φ.ker ≤ ψ.ker := by
    rintro ⟨⟨g, c⟩, hx⟩ eq
    have : g = 1 := congrArg Subtype.val (show φ _ = _ from eq)
    subst g
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hx⟩ : ker)))
  obtain ⟨χ, reg, eq⟩ := hG.facts.descend H G φ ψ hc hG.closed
    (regular_subtype_iff.mpr ((regular_subgroup_subtype H).fst))
    ((regular_subgroup_subtype H).snd.pow n) surj le
  have spec (g : G) (c) (h : (g.val, c) ∈ H) : χ g = c ^ n := eq ⟨_, h⟩
  refine ⟨n, Nat.card_pos, χ, reg, ?_, spec⟩
  intro σ hσ g hg hg'
  obtain ⟨⟨g, c⟩, hc', rfl⟩ := im.symm.subset hg
  rw [spec _ _ hc', spec _ (twist σ c) (hd σ hσ hc'), twist_pow]

private theorem character [Uncountable ℂ] (hG : Setting G) (p : G)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p.val) (y : ℂ))
    (lift : Lifts G K (p.val, y)) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      IsAlgebraic K ((y ^ n / χ p : ℂˣ) : ℂ) := by
  obtain ⟨f, test, van, fin⟩ := finite_test_of_algebraic hy
  obtain ⟨H, hc, hd, im, rel⟩ := lift f test van
  have ker : {c | (1, c) ∈ H}.Finite := by
    refine fin.of_injOn (f := (y * ·)) ?_ (fun _ _ _ _ => mul_left_cancel)
    intro c h
    have e := rel (1, c) h
    rwa [Prod.mk_mul_mk, mul_one] at e
  obtain ⟨n, hn, χ, reg, rat, spec⟩ := character_of_finite_kernel hG hc hd im ker
  refine ⟨n, hn, χ, reg, rat, Fields.isAlgebraic_of_countable_orbit _ ?_⟩
  refine (fin.image (fun z => ((z ^ n / χ p : ℂˣ) : ℂ))).countable.mono ?_
  rintro _ ⟨τ, rfl⟩
  let σ := τ.toRingEquiv
  have hσ : Fixes σ K := fixes_algEquiv τ
  have hσ' : Fixes σ qbar := hσ.of_tower _
  let g : G := p⁻¹ * ⟨_, hG.defined _ hσ'.symm p.prop⟩
  have pg : twist σ (p.val * g.val) = p.val := by
    change twist σ (p.val * (p.val⁻¹ * twist σ.symm p.val)) = _
    rw [mul_inv_cancel_left, twist_twist_symm]
  obtain ⟨⟨g', c⟩, hm, hg⟩ := im.symm.subset g.prop
  change g' = g.val at hg
  subst g'
  refine ⟨twist σ (y * c), ?_, ?_⟩
  · have eq := congrArg σ (rel (g.val, c) hm)
    rw [test.fixed hσ, Prod.mk_mul_mk, map_zero] at eq
    change f (twist σ (p.val * g.val), twist σ (y * c)) = 0 at eq
    rw [pg] at eq
    exact eq
  · have eq : twist σ (χ (p * g)) = χ p := rat.twist_eq hσ' pg
    suffices e : twist σ (y * c) ^ n / χ p = twist σ (y ^ n / χ p) from
      congrArg (fun z : ℂˣ => (z : ℂ)) e
    calc
      _ = twist σ ((y * c) ^ n / χ (p * g)) := by rw [twist_div, twist_pow, eq]
      _ = _ := by rw [mul_pow, map_mul, spec g c hm, mul_div_mul_right_eq_div]

/-! ## Application at a scale -/

private theorem cancel_shift (b : GL ι ℂ) (rat : IsRationalPoint qbar b)
    (h : Cancels G (b * p)) :
    Cancels G p := by
  intro σ M hm ν _ z hz β a ha x y hx hy
  let φ := GeneralLinearGroup.map (n := ι) σ.ι.toRingHom
  have ob : φ b = b :=
    Units.ext (Matrix.ext fun i j => σ.ι.commutes ⟨_, entries_mem rat i j⟩)
  apply h σ (M * b⁻¹) _ z hz β a ha x y _ hy
  · intro i j
    exact sum_mem fun k _ => mul_mem (hm i k)
      (σ.S.algebraMap_mem ⟨_, entries_mem rat.inv k j⟩)
  · change x = glueCoords ((M * b⁻¹) * φ (b * p)).val z
    rw [map_mul, ob, mul_assoc, inv_mul_cancel_left]
    exact hx

private theorem auto_map (σ : Scale) (p : GL ι ℂ) (z : ℂ) :
    ∃ τ : GalC, Fixes τ qbar ∧
      twist τ p = GeneralLinearGroup.map σ.ι.toRingHom p ∧ τ z = σ.ι z := by
  obtain ⟨τ, eq⟩ := Fields.exists_auto_eqOn σ.ι ((finite_range (glEntries p)).insert z)
  exact ⟨τ.toRingEquiv, fixes_algEquiv τ,
    Units.ext (Matrix.ext fun i j => eq (x := p i j) (.inr ⟨(false, i, j), rfl⟩)),
    eq (.inl rfl)⟩

private theorem scale_result (hG : Setting G) (p : G)
    (σ : Scale) (hS : ¬ (σ.S : Set ℂ).Countable)
    (hk : K ≤ σ.S) (h : Cancels G p.val) :
    CharObstructionAt G p σ.ι K := by
  have : Uncountable ℂ := not_countable_iff.mp (fun _ => hS (to_countable _))
  have hp : GeneralLinearGroup.map σ.ι.toRingHom p.val ∈ G := by
    obtain ⟨τ, hτ, ht, -⟩ := auto_map σ p.val 0
    rw [← ht]
    exact hG.defined τ hτ p.prop
  let q : G := ⟨_, hp⟩
  have lift (y : ℂˣ) (β : qbar) (eq : (y : ℂ) = σ.ι (Complex.exp β))
      (hy : IsAlgebraic ↥(K ⊔ matrixField qbar q.val) (y : ℂ)) :
      Lifts G K (q.val, y) := by
    apply lifts_of_no_witness hG hk hS hy
    intro M hm ν _ z hz c hc m
    apply h σ M hm z hz ((m : qbar) * β) c hc _ _ rfl
    simp [eq, Complex.exp_nat_mul]
  constructor
  · exact generic hG (lift 1 0 (by simp) isAlgebraic_one) hp
  · intro β hy
    rw [← matrixField_map] at hy
    let y := Units.mk0 (σ.ι (Complex.exp β)) ((map_ne_zero _).mpr (Complex.exp_ne_zero _))
    obtain ⟨n, hn, χ, reg, rat, alg⟩ :=
      character hG q (y := y) hy (lift y β rfl hy)
    obtain ⟨τ, hτ, ht, he⟩ := auto_map σ p.val (χ p : ℂ)
    have hc : σ.ι (χ p : ℂ) = (χ q : ℂ) :=
      he.symm.trans (congrArg (fun z : ℂˣ => (z : ℂ))
        (rat.twist_eq (x := p) (x' := q) hτ ht))
    refine ⟨n, hn, χ, reg, rat, ?_⟩
    rw [map_div₀, map_pow, hc]
    simpa [y] using alg

end Character

public theorem CancelToChar.assemblyStep : CharacterInputs → CancelToChar := by
  intro input ι _ _ G P closed connected defined h p rp σ K hk
  apply Character.scale_result
    ⟨input.groups ι, closed, connected, defined⟩ p σ (input.uncountable σ) hk
  apply Character.cancel_shift _ rp
  rwa [mul_assoc, inv_mul_cancel, mul_one]

end OAI.NumberTheory.Transcendence.Exponential.Displacement
