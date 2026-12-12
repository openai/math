module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Torus
public import OAI.NumberTheory.Transcendence.Exponential.MClass
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

import OAI.NumberTheory.Transcendence.Groups.Group.Regular
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist

/-!
# The CM monomial-label argument

`CMValues` abstracts a system of period classes in ℂ*/qbar* indexed
by CM types and places. It has two required local identities: polarization
and holomorphic rectangles. Working at one field at a time, we show:

* By the two identities and compatibility under pullback, all relations
  between labels imply relations between the monomial classes.
* Therefore at each giant field, realizing the classes of the distinguished
  type by a point of the CM torus also realizes **all** monomial classes
  at that field, by characters up to positive multiples.
* With genericity (here: no nontrivial character has algebraic value),
  we get the exact converse: all relations between monomial classes are
  relations between labels.

The directedness in CM fields makes these assertions for arbitrary finite
families, not just those initially indexed at one field.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential

open NumberField CMType

structure CMValues where
  value : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E],
    CMType E → (E →+* ℂ) → MClass
  pull {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
      [IsCMField E] [IsCMField F] (f : E →+* F) (p y) :
    value (p.pull f) y = value p (y.comp f)
  polarization {E : Type} [Field E] [NumberField E] [IsCMField E]
      (p : CMType E) (x) : value p x + value pᶜ x = mclass tatePeriod
  rectangle {E : Type} [Field E] [NumberField E] [IsCMField E]
      (p q r s : CMType E) (x) :
    x ∈ p → x ∈ q → x ∈ r → x ∈ s →
    p.delta + q.delta = r.delta + s.delta →
    value p x + value q x = value r x + value s x

namespace CMValues

variable (v : CMValues)
variable {E F : Type} [Field E] [NumberField E] [IsCMField E]
  [Field F] [NumberField F] [IsCMField F]

lemma value_star (p : CMType E) (x) :
    v.value p (star x) = v.value pᶜ x := by
  rw [star_emb, ← v.pull, pull_conj]

lemma linearize_giant (G : GiantField) :
    ∃ L : (GQ → ℚ) →ₗ[ℚ] MClass, (∀ (p : CMType G.K) x, L (p.label x) = v.value p x) ∧
        L 1 = mclass tatePeriod := by
  obtain ⟨L, hL, ht⟩ := linearize_label G.inc (fun p => v.value p G.inc) _
    (fun p => v.polarization p _) (fun p q r s => v.rectangle p q r s G.inc)
  refine ⟨L, fun p x => ?_, ht⟩
  obtain ⟨σ, rfl⟩ := G.exists_inc_comp x
  rw [← label_pull, hL, v.pull]

/-! ## Graph submodules -/

/-- Classes and labels at one field. -/
def graphAt (G : GiantField) : Submodule ℚ ((GQ → ℚ) × MClass) :=
  Submodule.span ℚ (Set.range (fun x => (G.giant.label x, v.value G.giant x)))

lemma graphAt_le_graph (G : GiantField) :
    ∃ L : (GQ → ℚ) →ₗ[ℚ] MClass, v.graphAt G ≤ L.graph := by
  obtain ⟨L, hL, _⟩ := v.linearize_giant G
  refine ⟨L, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (L.mem_graph_iff _).mpr (hL G.giant x).symm

lemma mem_graphAt (G : GiantField) (p : CMType G.K) (x) :
    (p.label x, v.value p x) ∈ v.graphAt G := by
  obtain ⟨L, hL, _⟩ := v.linearize_giant G
  have sub : Submodule.span ℚ (Set.range G.giant.label) ≤
      (v.graphAt G).comap (LinearMap.id.prod L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    change (_, L (G.giant.label y)) ∈ v.graphAt G
    rw [hL]
    exact Submodule.subset_span (Set.mem_range_self y)
  rw [← hL]
  exact sub (G.label_mem_span p x)

lemma tate_mem_graphAt (G : GiantField) : (1, mclass tatePeriod) ∈ v.graphAt G := by
  have h := (v.graphAt G).add_mem (v.mem_graphAt G G.giant G.inc)
    (v.mem_graphAt G G.giantᶜ G.inc)
  simpa [Prod.mk_add_mk, v.polarization] using h

lemma mem_graphAt_of_comp (G : GiantField) (f : E →+* G.K) (p : CMType E)
    (y : G.K →+* ℂ) :
    (p.label (y.comp f), v.value p (y.comp f)) ∈ v.graphAt G := by
  rw [← label_pull, ← v.pull]
  exact v.mem_graphAt G _ _

lemma graphAt_mono {G H : GiantField} (le : G.K ≤ H.K) :
    v.graphAt G ≤ v.graphAt H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨σ, rfl⟩ := G.exists_inc_comp x
  let f : G.K →+* H.K := (IntermediateField.inclusion le).toRingHom.comp σ
  have he : G.inc.comp σ = H.inc.comp f := by ext; rfl
  change (G.giant.label (G.inc.comp σ), v.value G.giant (G.inc.comp σ)) ∈ v.graphAt H
  rw [he]
  exact v.mem_graphAt_of_comp H f G.giant H.inc

lemma graphAt_directed : Directed (· ≤ ·) v.graphAt := by
  intro G H
  obtain ⟨I, hg, hh⟩ := GiantField.directed G H
  exact ⟨I, v.graphAt_mono hg, v.graphAt_mono hh⟩

/-- Classes and labels in the limit. -/
def graph : Submodule ℚ ((GQ → ℚ) × MClass) := ⨆ G, v.graphAt G

lemma mem_graph_iff (q) : q ∈ v.graph ↔ ∃ G, q ∈ v.graphAt G :=
  Submodule.mem_iSup_of_directed _ v.graphAt_directed

lemma tate_mem_graph : (1, mclass tatePeriod) ∈ v.graph := by
  obtain ⟨G⟩ : Nonempty GiantField := inferInstance
  exact (v.mem_graph_iff _).mpr ⟨G, v.tate_mem_graphAt G⟩

lemma value_mem_graph (p : CMType E) (x) : (p.label x, v.value p x) ∈ v.graph := by
  obtain ⟨G, h⟩ := GiantField.exists_ge_range x
  exact (v.mem_graph_iff _).mpr ⟨G, v.mem_graphAt_of_comp G (x.codRestrict G.K h) p G.inc⟩

lemma graph_zero_fst {c} (h : (0, c) ∈ v.graph) : c = 0 := by
  obtain ⟨G, hG⟩ := (v.mem_graph_iff _).mp h
  obtain ⟨L, hL⟩ := v.graphAt_le_graph G
  exact ((L.mem_graph_iff _).mp (hL hG)).trans (map_zero _)

/-- The space generated by the classes. -/
def space : Submodule ℚ MClass := v.graph.map (LinearMap.snd ..)

lemma tate_mem_space : mclass tatePeriod ∈ v.space := ⟨_, v.tate_mem_graph, rfl⟩

lemma value_mem_space (p : CMType E) (x) : v.value p x ∈ v.space :=
  ⟨_, v.value_mem_graph p x, rfl⟩

lemma space_le (S : Submodule ℚ MClass)
    (h : ∀ (G : GiantField) x, v.value G.giant x ∈ S) : v.space ≤ S := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply iSup_le
  intro G
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact h G x

lemma capture_space {ι : Type*} [Finite ι] (c : ι → MClass)
    (h : ∀ i, c i ∈ v.space) :
    ∃ G, ∀ i, ∃ l, (l, c i) ∈ v.graphAt G := by
  have hex (i) : ∃ G l, (l, c i) ∈ v.graphAt G := by
    obtain ⟨⟨l, c'⟩, h', he⟩ := h i
    obtain ⟨G, hg⟩ := (v.mem_graph_iff _).mp h'
    change c' = c i at he
    exact ⟨G, l, he ▸ hg⟩
  choose G l hG using hex
  obtain ⟨H, hH⟩ := v.graphAt_directed.finite_le G
  exact ⟨H, fun i => ⟨_, hH i (hG i)⟩⟩

/-! ## Character argument -/

open CMTorus Groups
variable (G : GiantField)
variable {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n ℚ G.K)
variable (p : torus b)

/-- A realization of the classes by the values of the diagonal characters. -/
def Realizes : Prop :=
  ∀ x, mclass (eigenChar b x p) = v.value G.giant x

private def Encoded (q : (GQ → ℚ) × MClass) : Prop :=
  ∃ χ : torus b →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧ mclass (χ p) = q.2 ∧
    ∀ g, ∃ z : ℤ, q.1 g = z ∧ ∀ u,
      χ ⟨cochar b (G.giant.shift g) u, cochar_mem ..⟩ = u ^ z

variable {v G b p}

private lemma Encoded.zero : Encoded G b p 0 := by
  refine ⟨1, regular_const, fun σ _ _ _ _ => twist_one σ,
    mclass_one, fun _ => ⟨0, by simp, by simp⟩⟩

private lemma Encoded.add {q r}
    (h : Encoded G b p q) (h' : Encoded G b p r) : Encoded G b p (q + r) := by
  obtain ⟨χ, reg, rat, e, eval⟩ := h
  obtain ⟨χ', reg', rat', e', eval'⟩ := h'
  refine ⟨χ * χ', reg.monoidHom_mul reg', ?_, ?_, ?_⟩
  · intro σ hσ x hx hx'
    rw [MonoidHom.mul_apply, twist_mul, rat σ hσ x hx hx', rat' σ hσ x hx hx']
    rfl
  · rw [MonoidHom.mul_apply, Units.val_mul, mclass_mul (Units.ne_zero _) (Units.ne_zero _), e, e']
    rfl
  · intro g
    obtain ⟨z, hz, he⟩ := eval g
    obtain ⟨z', hz', he'⟩ := eval' g
    exact ⟨z + z', by simp [hz, hz'], by simp [he, he', zpow_add]⟩

private lemma Encoded.smul {q} (a : ℤ) (h : Encoded G b p q) :
    Encoded G b p (a • q) := by
  obtain ⟨χ, reg, rat, e, eval⟩ := h
  refine ⟨χ ^ a, ?_, ?_, ?_, ?_⟩
  · exact (reg.zpow a).congr (by simp)
  · intro σ hσ x hx hx'
    rw [MonoidHom.zpow_apply, MonoidHom.zpow_apply, twist_zpow, rat σ hσ x hx hx']
  · rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, mclass_zpow, e]
    rfl
  · intro g
    obtain ⟨z, hz, he⟩ := eval g
    exact ⟨z * a, by simp [hz, mul_comm], by simp [he, zpow_mul]⟩

private lemma encode (rep : Realizes v G b p) {q} (hq : q ∈ v.graphAt G) :
    ∃ m : ℕ, 0 < m ∧ Encoded G b p (m • q) := by
  obtain ⟨m, hm, hw⟩ := mem_span_rat_iff.mp hq
  refine ⟨m, hm, Submodule.span_induction (p := fun x _ => Encoded G b p x)
    ?_ Encoded.zero (fun _ _ _ _ => Encoded.add) (fun a _ _ => Encoded.smul a) hw⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨eigenChar b x, regular_eigenChar .., rationalOn_eigenChar b x, rep x,
    fun g => ⟨_, label_eq_delta_shift .., fun u => eigenChar_cochar ..⟩⟩

lemma Realizes.character (rep : Realizes v G b p) {l c} (h : (l, c) ∈ v.graphAt G) :
    ∃ m : ℕ, 0 < m ∧ ∃ χ : torus b →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      mclass (χ p) = m • c := by
  obtain ⟨m, hm, χ, reg, rat, e, _⟩ := encode rep h
  exact ⟨m, hm, χ, reg, rat, e⟩

lemma Realizes.zero_snd (rep : Realizes v G b p)
    (gen : ∀ χ : torus b →* ℂˣ, Regular χ → RationalOn qbar χ → mclass (χ p) = 0 → χ = 1)
    {l} (h : (l, 0) ∈ v.graphAt G) : l = 0 := by
  obtain ⟨m, hm, χ, reg, rat, e, eval⟩ := encode rep h
  have one := gen χ reg rat (e.trans (smul_zero _))
  funext g
  obtain ⟨z, hz, he⟩ := eval g
  have eq2 := congrArg Units.val (he (Units.mk0 2 (by norm_num)))
  rw [one, Units.val_zpow_eq_zpow_val] at eq2
  have hz0 : z = 0 := by
    apply (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    dsimp only
    rw [zpow_zero]
    apply Complex.ofReal_injective
    push_cast
    exact eq2.symm
  have ne : (m:ℚ) ≠ 0 := by positivity
  simpa [hz0, ne] using hz

variable (v)

/-- Thus once the previous lemma has been applied at each giant field, the
classes in ℂ*/qbar* admit a faithful label map (extend it linearly to
the ambient space for convenience, not canonically). -/
lemma exists_label (zero_snd : ∀ G l, (l, 0) ∈ v.graphAt G → l = 0) :
    ∃ L : MClass →ₗ[ℚ] (GQ → ℚ),
      (∀ ⦃l c⦄, (l, c) ∈ v.graph → L c = l) ∧ Set.InjOn L v.space := by
  let f := (LinearMap.fst ..).comp v.graph.subtype
  let g := (LinearMap.snd ..).comp v.graph.subtype
  have ker : g.ker = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨⟨l, c⟩, h⟩ e
    change c = 0 at e
    subst c
    obtain ⟨G, hG⟩ := (v.mem_graph_iff _).mp h
    have := zero_snd G l hG
    subst l; exact Submodule.zero_mem _
  obtain ⟨j, hj⟩ := g.exists_leftInverse_of_injective ker
  let L := f.comp j
  have val {l c} (h : (l, c) ∈ v.graph) : L c = l :=
    congrArg f (LinearMap.congr_fun hj ⟨_, h⟩)
  refine ⟨L, @val, ?_⟩
  intro c hc d hd e
  rcases hc with ⟨⟨l, c⟩, hc, rfl⟩
  rcases hd with ⟨⟨l', d⟩, hd, rfl⟩
  change c = d
  have : l = l' := (val hc).symm.trans (e.trans (val hd))
  apply sub_eq_zero.mp
  apply v.graph_zero_fst
  rw [← sub_eq_zero.mpr this]
  exact v.graph.sub_mem hc hd

end CMValues

/-! ## Class lines

An element of MClass also specifies a line over qbar in ℂ.
Useful to track classes without choosing nonzero pivots.
-/

namespace MClass

variable {x y : ℂ} {a b : MClass}

/-- Membership predicate for the line. -/
def Has (x : ℂ) (a : MClass) : Prop := x ≠ 0 → mclass x = a

lemma has_iff (hy : y ≠ 0) : Has x (mclass y) ↔ x / y ∈ qbar := by
  unfold Has
  by_cases hx : x = 0
  · simp [hx]
  · simpa [hx] using mclass_eq_iff hx hy

lemma Has.self (x) : Has x (mclass x) := fun _ => rfl

lemma Has.zero (a) : Has 0 a := fun hx => False.elim (hx rfl)

@[simp] lemma has_zero : Has x 0 ↔ x ∈ qbar := by
  simpa using (has_iff (x := x) one_ne_zero)

lemma Has.unique (hx : Has x a) (hy : Has x b) (ne : x ≠ 0) : a = b :=
  (hx ne).symm.trans (hy ne)

lemma Has.mul (hx : Has x a) (hy : Has y b) : Has (x * y) (a + b) := by
  intro ne
  obtain ⟨nx, ny⟩ := mul_ne_zero_iff.mp ne
  rw [mclass_mul nx ny, hx nx, hy ny]

lemma Has.mul_left (hy : Has y a) (hx : x ∈ qbar) : Has (x * y) a := by
  simpa using (has_zero.mpr hx).mul hy

lemma Has.mul_right (hx : Has x a) (hy : y ∈ qbar) : Has (x * y) a := by
  simpa using hx.mul (has_zero.mpr hy)

lemma Has.inv (hx : Has x a) : Has x⁻¹ (-a) := by
  intro ne
  rw [mclass_inv, hx (by simpa using ne)]

lemma Has.div (hx : Has x a) (hy : Has y b) : Has (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

lemma Has.conjugate (hx : Has x a) : Has (starRingEnd ℂ x) (MClass.conj a) := by
  intro ne
  rw [mclass_conj, hx ((map_ne_zero _).mp ne)]

lemma Has.neg (hx : Has x a) : Has (-x) a := by
  intro ne
  rw [mclass_neg]
  exact hx (neg_ne_zero.mp ne)

lemma Has.add (hx : Has x a) (hy : Has y a) : Has (x + y) a := by
  obtain ⟨z, hz, rfl⟩ := exists_mclass a
  rw [has_iff hz] at *
  rw [add_div]
  exact qbar.add_mem hx hy

/-- The line attached to a class. -/
def line (a : MClass) : Submodule qbar ℂ where
  carrier := {x | Has x a}
  add_mem' := Has.add
  zero_mem' := Has.zero _
  smul_mem' c _ h := Has.mul_left h c.prop

lemma mem_line : x ∈ line a ↔ Has x a := Iff.rfl

lemma line_eq_span (hy : Has y a) (ne : y ≠ 0) :
    line a = Submodule.span qbar {y} := by
  apply le_antisymm
  · intro x hx
    have : x / y ∈ qbar := (has_iff ne).mp (by rw [hy ne]; exact hx)
    exact Submodule.mem_span_singleton.mpr ⟨⟨_, this⟩, div_mul_cancel₀ x ne⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy)

lemma Has.sum {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (h : ∀ i ∈ s, Has (f i) a) : Has (∑ i ∈ s, f i) a :=
  (line a).sum_mem h

open Matrix
variable {n : Type*} [Fintype n] {v w : n → ℂ}

lemma Has.dot (hv : ∀ i, Has (v i) a) (hw : ∀ i, Has (w i) b) :
    Has (v ⬝ᵥ w) (a + b) :=
  Has.sum (fun i _ => (hv i).mul (hw i))

lemma Has.mulVec {m : Type*} {A : Matrix m n ℂ}
    (hA : ∀ i j, A i j ∈ qbar) (hv : ∀ i, Has (v i) a) (j) :
    Has ((A *ᵥ v) j) a :=
  Has.sum (fun i _ => (hv i).mul_left (hA j i))

end MClass

/-! ## Normalization of a comparison matrix

Given a matrix comparing on each eigenvector with class `v.value`,
normalize the scalars keeping the pair-products exactly Tate. This factors
the matrix as an algebraic matrix times a realizing point of the torus.
-/

namespace CMValues

open Matrix Module Groups CMTorus MClass
variable {n E : Type} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
variable (b : Basis n ℚ E)

lemma rational_of_images (P : GL n ℂ)
    (h : ∀ x : E →+* ℂ, ∀ i, (P.val *ᵥ (x ∘ b)) i ∈ qbar) :
    IsRationalPoint qbar P := by
  intro σ hσ
  apply Units.ext
  apply ext_matrix b
  intro x
  have fix (z) (hz : z ∈ qbar) : σ.toRingHom z = z := hσ ⟨z, hz⟩
  have e : σ.toRingHom ∘ x ∘ b = x ∘ b :=
    funext (fun i => fix _ (emb_mem_qbar x (b i)))
  funext i
  calc
    _ = (P.val.map σ.toRingHom *ᵥ (σ.toRingHom ∘ x ∘ b)) i := by rw [e]; rfl
    _ = _ := by rw [← RingHom.map_mulVec]; exact fix _ (h x i)

lemma normalize_matrix (P : GL n ℂ) (p : CMType E)
    (c : (E →+* ℂ) → MClass)
    (pol : ∀ x, c x + c (star x) = mclass tatePeriod)
    (h : ∀ x : E →+* ℂ, ∀ i, Has ((P.val *ᵥ (x ∘ b)) i) (c x)) :
    ∃ g : torus b, IsRationalPoint qbar (P * g.val⁻¹) ∧
      (∀ x, mclass (eigenChar b x g) = c x) ∧
      ∀ x, eigenChar b x g * eigenChar b (star x) g = tatePeriodUnit := by
  classical
  have ex (x) : ∃ u : ℂˣ, mclass u = c x := by
    obtain ⟨z, nz, hz⟩ := exists_mclass (c x)
    exact ⟨Units.mk0 z nz, hz⟩
  choose u hu using ex
  let d x := if x ∈ p then u x else tatePeriodUnit / u (star x)
  have val (x) : mclass (d x) = c x := by
    unfold d
    split
    · exact hu x
    · rw [Units.val_div_eq_div_val, val_tatePeriodUnit,
        mclass_div tatePeriod_ne_zero (Units.ne_zero _), hu, ← pol x, add_sub_cancel_right]
  have pair (x) : d x * d (star x) = tatePeriodUnit := by
    by_cases x ∈ p <;> simp [d, *]
  have bal : d ∈ balanced E := fun x y => (pair x).trans (pair y).symm
  let g : torus b := ⟨glSpectral b d, glSpectral_mem b bal⟩
  have eg (x) : eigenChar b x g = d x := eigenChar_glSpectral b x bal
  refine ⟨g, ?_, fun x => by rw [eg, val], fun x => by rw [eg, eg, pair]⟩
  apply rational_of_images b
  intro x i
  change (((P * (glSpectral b d)⁻¹).val *ᵥ _) i) ∈ qbar
  rw [← map_inv, Units.val_mul, ← mulVec_mulVec, glSpectral_mulVec, mulVec_smul,
    Pi.inv_apply, Units.val_inv_eq_inv_val, Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact (has_iff (d x).ne_zero).mp (by rw [val]; exact h x i)

lemma exists_realizes (v : CMValues) (G : GiantField)
    (b : Basis n ℚ G.K) (P : GL n ℂ)
    (h : ∀ x : G.K →+* ℂ, ∀ i, Has ((P.val *ᵥ (x ∘ b)) i) (v.value G.giant x)) :
    ∃ g : torus b, IsRationalPoint qbar (P * g.val⁻¹) ∧ v.Realizes G b g := by
  obtain ⟨g, hg, hv, _⟩ := normalize_matrix b P G.giant (v.value G.giant)
    (fun x => by rw [value_star, polarization]) h
  exact ⟨g, hg, hv⟩

end CMValues
end OAI.NumberTheory.Transcendence.Exponential
