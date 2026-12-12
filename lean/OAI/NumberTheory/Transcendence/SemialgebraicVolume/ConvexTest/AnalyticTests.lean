module

public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.Decidability
public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.Basic
public import OAI.NumberTheory.Transcendence.Geo.SA.QE
import OAI.NumberTheory.Transcendence.SemialgebraicVolume.BoxIntegrals
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier

/-!
# Tests based on globally analytic box functions

Tests are projections of zero sets of globally analytic box functions.
The class contains the semialgebraic predicates over ℚ and is closed
under conjunction, disjunction and existential quantification.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest

open Geo

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A globally analytic real box function (real restriction
of a *single* complex box integral). -/
def GlobalBox (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ g, BoxOn (Set.range cplx) g ∧ ∀ x, g (cplx x) = f x

/-- Existential test. -/
def Test (p : (ι → ℝ) → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (f : (ι ⊕ κ → ℝ) → ℝ),
    GlobalBox f ∧ ∀ x, p x ↔ ∃ w, f (Sum.elim x w) = 0

/-- Node: every formula in the language can be expressed
by such a test. -/
def AllTests : Prop :=
  ∀ {n} (φ : Fml VLang n), Test φ.veval

variable {f g : (ι → ℝ) → ℝ}

namespace GlobalBox

lemma proj (i : ι) : GlobalBox (fun x => x i) :=
  ⟨_, BoxOn.proj i, fun _ => rfl⟩

lemma one : GlobalBox (fun _ : ι → ℝ => 1) :=
  ⟨_, BoxOn.one, by simp⟩

lemma intCast (z : ℤ) : GlobalBox (fun _ : ι → ℝ => z) :=
  ⟨_, BoxOn.ratCast (z : ℚ), by simp⟩

lemma neg (hf : GlobalBox f) : GlobalBox (fun x => -f x) := by
  obtain ⟨_, hf, e⟩ := hf
  exact ⟨_, hf.neg, by simp [e]⟩

lemma add (hf : GlobalBox f) (hg : GlobalBox g) : GlobalBox (fun x => f x + g x) := by
  obtain ⟨_, hf, ef⟩ := hf
  obtain ⟨_, hg, eg⟩ := hg
  exact ⟨_, hf.add hg, by simp [ef, eg]⟩

lemma sub (hf : GlobalBox f) (hg : GlobalBox g) : GlobalBox (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : GlobalBox f) (hg : GlobalBox g) : GlobalBox (fun x => f x * g x) := by
  obtain ⟨_, hf, ef⟩ := hf
  obtain ⟨_, hg, eg⟩ := hg
  exact ⟨_, hf.mul hg, by simp [ef, eg]⟩

lemma sq (hf : GlobalBox f) : GlobalBox (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

lemma reindex (hf : GlobalBox f) (i : ι → κ) :
    GlobalBox (fun x => f (x ∘ i)) := by
  obtain ⟨_, hf, e⟩ := hf
  refine ⟨_, hf.comp (p := fun x => x ∘ i) (by unfold Function.comp; sadef) ?_ ?_,
    fun x => e (x ∘ i)⟩
  · exact fun _ _ => analyticAt_pi_iff.mpr fun _ =>
      analyticAt_pi_iff.mp analyticAt_id _
  · rintro _ ⟨x, rfl⟩
    exact ⟨x ∘ i, rfl⟩

lemma poly (P : MvPolynomial ι ℤ) :
    GlobalBox (fun x => P.eval₂ (Int.castRingHom ℝ) x) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact intCast a
  | add _ _ hp hq => simpa only [MvPolynomial.eval₂_add] using hp.add hq
  | mul_X _ i hp =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.mul (proj i)

end GlobalBox

namespace Test

variable {p q : (ι → ℝ) → Prop}

lemma congr (hp : Test p) (e : ∀ x, p x ↔ q x) : Test q := by
  rwa [← funext fun i => propext (e i)]

lemma zero (hf : GlobalBox f) : Test (fun x => f x = 0) := by
  refine ⟨Unit, inferInstance, _, hf.reindex Sum.inl, fun x => ?_⟩
  change f x = 0 ↔ ∃ _ : Unit → ℝ, f x = 0
  simp

lemma reindex (hp : Test p) (i : ι → κ) : Test (fun x => p (x ∘ i)) := by
  obtain ⟨_, inst, f, hf, e⟩ := hp
  refine ⟨_, inst, _, hf.reindex (Sum.map i id), fun x => ?_⟩
  simp only [e, Sum.elim_comp_map, Function.comp_id]

private lemma split_ex {α β : Type} (P : (α ⊕ β → ℝ) → Prop) :
    (∃ w, P w) ↔ ∃ a b, P (Sum.elim a b) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w ∘ Sum.inl, w ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
  · rintro ⟨_, _, h⟩; exact ⟨_, h⟩

lemma ex {P : (ι ⊕ κ → ℝ) → Prop} (h : Test P) :
    Test (fun x => ∃ y, P (Sum.elim x y)) := by
  obtain ⟨ν, _, f, hf, e⟩ := h
  refine ⟨κ ⊕ ν, inferInstance, _, hf.reindex (Equiv.sumAssoc ..), fun x => ?_⟩
  rw [split_ex]
  refine exists_congr fun y => (e _).trans (exists_congr fun z => ?_)
  rw [show Sum.elim (Sum.elim x y) z =
      Sum.elim x (Sum.elim y z) ∘ (Equiv.sumAssoc ι κ ν) from
      funext (by rintro ((_ | _) | _) <;> rfl)]

lemma and (hp : Test p) (hq : Test q) : Test (fun x => p x ∧ q x) := by
  obtain ⟨α, _, f, hf, ef⟩ := hp
  obtain ⟨β, _, g, hg, eg⟩ := hq
  refine ⟨α ⊕ β, inferInstance, _,
    (hf.reindex (Sum.map id Sum.inl)).sq.add (hg.reindex (Sum.map id Sum.inr)).sq,
    fun x => ?_⟩
  dsimp only
  rw [split_ex, ef, eg]
  simp only [add_eq_zero_iff_of_nonneg (sq_nonneg (_ : ℝ)) (sq_nonneg _), sq_eq_zero_iff,
    Sum.elim_comp_map]
  rw [← exists_and_right]
  exact exists_congr fun _ => exists_and_left.symm

lemma or (hp : Test p) (hq : Test q) : Test (fun x => p x ∨ q x) := by
  obtain ⟨α, _, f, hf, ef⟩ := hp
  obtain ⟨β, _, g, hg, eg⟩ := hq
  refine ⟨α ⊕ β, inferInstance, _,
    (hf.reindex (Sum.map id Sum.inl)).mul (hg.reindex (Sum.map id Sum.inr)),
    fun x => ?_⟩
  dsimp only
  rw [split_ex, ef, eg]
  simp only [mul_eq_zero, Sum.elim_comp_map]
  change _ ↔ ∃ a b, f (Sum.elim x a) = 0 ∨ g (Sum.elim x b) = 0
  simp only [exists_or, exists_const]

lemma nonneg (hf : GlobalBox f) : Test (fun x => 0 ≤ f x) := by
  refine ⟨Unit, inferInstance, _,
    (GlobalBox.proj (Sum.inr ())).sq.sub (hf.reindex Sum.inl), fun x => ?_⟩
  simp only [sub_eq_zero]
  change 0 ≤ f x ↔ ∃ y : Unit → ℝ, y () ^ 2 = f x
  refine ⟨fun h => ⟨fun _ => Real.sqrt (f x), Real.sq_sqrt h⟩, ?_⟩
  rintro ⟨y, e⟩; exact e ▸ sq_nonneg _

lemma nonzero (hf : GlobalBox f) : Test (fun x => f x ≠ 0) := by
  refine ⟨Unit, inferInstance, _,
    ((hf.reindex Sum.inl).mul (GlobalBox.proj (Sum.inr ()))).sub .one, fun x => ?_⟩
  simp only [sub_eq_zero]
  change f x ≠ 0 ↔ ∃ y : Unit → ℝ, f x * y () = 1
  refine ⟨fun h => ⟨fun _ => (f x)⁻¹, mul_inv_cancel₀ h⟩, ?_⟩
  rintro ⟨y, e⟩ h
  rw [h, zero_mul] at e
  exact zero_ne_one e

lemma pos (hf : GlobalBox f) : Test (fun x => 0 < f x) :=
  ((nonneg hf).and (nonzero hf)).congr fun _ => lt_iff_le_and_ne'.symm

private lemma of_qf (hp : SA.QF (Int.castRingHom ℝ) p) : Test p ∧ Test (fun x => ¬p x) := by
  induction hp with
  | pos f =>
    have h := GlobalBox.poly f
    exact ⟨pos h, by simpa only [neg_nonneg, not_lt] using nonneg h.neg⟩
  | and _ _ ih jh =>
    exact ⟨ih.1.and jh.1, (ih.2.or jh.2).congr fun _ => not_and_or.symm⟩
  | not _ ih =>
    exact ⟨ih.2, ih.1.congr fun _ => not_not.symm⟩

lemma of_sa [SA.QE] (hp : SA ∅ p) : Test p :=
  (of_qf (hp.qf_empty _)).1

/-- Tests are stable under arbitrary semialgebraic substitution. -/
lemma comp [SA.QE] (hp : Test p) {g : (κ → ℝ) → ι → ℝ} (hg : SA ∅ g) :
    Test (fun x => p (g x)) := by
  have e : SA ∅ (fun z : κ ⊕ ι → ℝ => g (z ∘ Sum.inl) = z ∘ Sum.inr) := by
    unfold Function.comp
    sadef
  refine ((of_sa e).and (hp.reindex Sum.inr)).ex.congr fun x => ?_
  change (∃ y, g x = y ∧ p y) ↔ _
  simp

end Test

/-! ### More flexible coordinates -/

variable {X Y : Type} [SACoord X] [SACoord Y]

/-- Tests on more general spaces (we want products). -/
def ET (p : X → Prop) : Prop :=
  ∀ (ι : Type) [Fintype ι] {g : (ι → ℝ) → X}, SA ∅ g → Test (fun x => p (g x))

lemma Test.et [SA.QE] {p : (ι → ℝ) → Prop} (hp : Test p) : ET p :=
  fun _ => fun hg => hp.comp hg

namespace ET

lemma test {p : (ι → ℝ) → Prop} (hp : ET p) : Test p := hp _ SA.self

variable {p q : X → Prop}

lemma congr (hp : ET p) (e : ∀ x, p x ↔ q x) : ET q := by
  rwa [← funext fun x => propext (e x)]

lemma of_sa [SA.QE] (hp : SA ∅ p) : ET p :=
  fun _ => fun hg => Test.of_sa (hp.comp hg)

lemma const [SA.QE] (b : Prop) : ET (fun _ : X => b) :=
  of_sa (by sadef)

lemma and (hp : ET p) (hq : ET q) : ET (fun x => p x ∧ q x) :=
  fun _ => fun hg => (hp _ hg).and (hq _ hg)

lemma or (hp : ET p) (hq : ET q) : ET (fun x => p x ∨ q x) :=
  fun _ => fun hg => (hp _ hg).or (hq _ hg)

lemma comp (hp : ET p) (g : Y → X) (hg : SA ∅ g) : ET (fun y => p (g y)) :=
  fun _ => fun h => hp _ (hg.comp h)

variable {α : Type} [Finite α]

lemma ex {P : X × (α → ℝ) → Prop} (h : ET P) : ET (fun x => ∃ y, P (x, y)) := by
  let := Fintype.ofFinite α
  intro ν _ g hg
  have s : SA ∅ (fun z : ν ⊕ α → ℝ => (g (z ∘ Sum.inl), z ∘ Sum.inr)) := by
    unfold Function.comp
    sadef
  exact (h _ s).ex

lemma ex_real {P : X × ℝ → Prop} (h : ET P) : ET (fun x => ∃ y, P (x, y)) := by
  refine (h.comp (fun z : X × (Unit → ℝ) => (z.1, z.2 ())) (by sadef)).ex.congr fun x => ?_
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨y, h⟩ => ⟨fun _ => y, h⟩⟩

variable [SA.QE]

lemma ex_fin {P : α → X → Prop} (h : ∀ i, ET (P i)) :
    ET (fun x => ∃ i, P i x) := by
  classical
  let := Fintype.ofFinite α
  suffices ∀ s : Finset α, ET (fun x => ∃ i ∈ s, P i x) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (const False)
  | insert i _ _ ih => simpa using (h i).or ih

lemma all_fin {P : α → X → Prop} (h : ∀ i, ET (P i)) :
    ET (fun x => ∀ i, P i x) := by
  classical
  let := Fintype.ofFinite α
  suffices ∀ s : Finset α, ET (fun x => ∀ i ∈ s, P i x) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (const True)
  | insert i _ _ ih => simpa using (h i).and ih

end ET

/-- Function whose graph is a test. -/
def GraphOK (f : X → ℝ) : Prop :=
  ET (fun z : X × ℝ => f z.1 = z.2)

namespace GraphOK

lemma graph {g : X → ℝ} (h : GraphOK g) : ET (fun z : X × ℝ => g z.1 = z.2) := h

lemma of_sa [SA.QE] {g : X → ℝ} (hg : SA ∅ g) : GraphOK g :=
  ET.of_sa (by sadef)

lemma of_globalBox [SA.QE] (hf : GlobalBox f) : GraphOK f := by
  have t := Test.zero ((hf.reindex Sum.inl).sub (GlobalBox.proj (Sum.inr ())))
  let join (z : (ι → ℝ) × ℝ) := Sum.elim z.1 (fun _ : Unit => z.2)
  have s : SA ∅ join := by
    unfold join
    apply SA.pi
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> sadef
  exact (t.et.comp join s).congr fun _ => sub_eq_zero

lemma precomp {f : X → ℝ} (hf : GraphOK f) (g : Y → X) (hg : SA ∅ g) :
    GraphOK (fun y => f (g y)) :=
  hf.graph.comp (fun z : Y × ℝ => (g z.1, z.2)) (by sadef)

/-- Substitution of the function into a relation. -/
lemma bind {g : X → ℝ} (hg : GraphOK g) {P : X × ℝ → Prop} (h : ET P) :
    ET (fun x => P (x, g x)) :=
  (hg.graph.and h).ex_real.congr fun x => by simp

lemma relation [SA.QE] {f g : X → ℝ} (hf : GraphOK f) (hg : GraphOK g)
    (P : ℝ × ℝ → Prop) (h : SA ∅ P) : ET (fun x => P (f x, g x)) := by
  have e : ET (fun z : (X × ℝ) × ℝ => P (z.1.2, z.2)) := ET.of_sa (by sadef)
  exact hf.bind ((hg.precomp Prod.fst (by sadef)).bind e)

lemma comp [SA.QE] {α : Type} [Finite α]
    {f : (α → ℝ) → ℝ} {g : α → X → ℝ} (hf : GraphOK f) (hg : ∀ i, GraphOK (g i)) :
    GraphOK (fun x => f (fun i => g i x)) := by
  have v : ET (fun z : (X × ℝ) × (α → ℝ) => (fun i => g i z.1.1) = z.2) := by
    have : ET (fun z : (X × ℝ) × (α → ℝ) => ∀ i, g i z.1.1 = z.2 i) :=
      ET.all_fin fun i => (hg i).graph.comp (fun z : (X × ℝ) × (α → ℝ) => (z.1.1, z.2 i)) (by sadef)
    exact this.congr fun _ => funext_iff.symm
  refine (v.and (hf.graph.comp (fun z => (z.2, z.1.2)) (by sadef))).ex.congr fun _ => ?_
  simp

end GraphOK

end OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest
