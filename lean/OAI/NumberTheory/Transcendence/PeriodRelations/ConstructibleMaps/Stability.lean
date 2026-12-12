module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # A logical relation for fixed-format geometric computation

For fixed input/output arities, algebraically constructible functions on ℂ over ℚ are
polytime on algebraic arguments. One can quantify over ℂ and treat objects such as
algebraic subgroups *extensionally* in such computations. This library provides an
interface to this technique.

The first layer is pure (not computational). To avoid juggling syntactic presentations
and bounds, we detect constructibility by interplay with ultrapowers. Concretely,
`Sync L x` says the family `x : Option ℕ → α` is well behaved along the isomorphism
`L` from a countable ultrapower of ℂ back to ℂ. The *target* is `x none`. Behavior is
type-directed:
* complex: the ultraproduct corresponds to the target;
* Prop: target truth value equals eventual one;
* arrow: sends synced arguments to synced results;
* etc.

`Stable x` means the constant family is well behaved along every such isomorphism.
Stable predicates on finite tuples will be precisely constructible predicates over ℚ.
Typical examples: field operations, quantification over ℂ, many linear algebra operations.

The second layer (later files) treats a value of any supported type as computationally
available if one can obtain a presentation as the result of a static Stable function
on some finite tuple of algebraic parameters. Extracting this presentation (function static,
parameters dynamic) must be polytime. The arity and even type may vary statically.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps

open Filter

def uf : Ultrafilter (Option ℕ) :=
  Ultrafilter.map some (hyperfilter ℕ)

def edge : Filter (Option ℕ) := uf.toFilter

def total : Filter (Option ℕ) := pure none ⊔ edge

lemma total_iff {p : Option ℕ → Prop} :
    (∀ᶠ i in total, p i) ↔ p none ∧ ∀ᶠ i in edge, p i := by
  rw [total, eventually_sup, eventually_pure]

instance : edge.NeBot := by unfold edge; infer_instance
instance : total.NeBot := neBot_of_le (show edge ≤ total from le_sup_right)

lemma edge_not {p : Option ℕ → Prop} :
    (∀ᶠ i in edge, ¬ p i) ↔ ¬ ∀ᶠ i in edge, p i := Ultrafilter.eventually_not

lemma edge_ne : ∀ᶠ i in edge, i ≠ none :=
  show ∀ᶠ n : ℕ in (hyperfilter ℕ), some n ≠ none from
    .of_forall (by simp)

/-- Identification with a countable ultrapower; no requirement fixing algebraic numbers. -/
structure Lens where
  q : (Option ℕ → ℂ) →+* ℂ
  surj : Function.Surjective q
  eq_iff (x y) : q x = q y ↔ x =ᶠ[edge] y

class Rel (α : Type*) where
  test : Lens → (Option ℕ → α) → Prop
  localize : ∀ {L x y}, test L x → x =ᶠ[total] y → test L y

variable {α β γ : Type*} [Rel α] [Rel β] [Rel γ] {L : Lens}

def Sync (L : Lens) (x : Option ℕ → α) : Prop := Rel.test L x

class Stable (x : α) : Prop where
  sync_all (L : Lens) : Sync L (fun _ => x)

lemma Stable.sync {a : α} (ha : Stable a) (L : Lens) : Sync L (fun _ => a) :=
  ha.sync_all L

lemma stable (x : α) [h : Stable x] : Stable x := h

lemma constant (x : α) (L : Lens) [Stable x] : Sync L (fun _ => x) :=
  (stable x).sync L

lemma Sync.congr {x y : Option ℕ → α} (hx : Sync L x) (e : x =ᶠ[total] y) : Sync L y :=
  Rel.localize hx e

lemma Sync.congr' {x y : Option ℕ → α} (hx : Sync L x) (e : ∀ i, x i = y i) : Sync L y :=
  hx.congr (.of_forall e)

/-! ## Function space -/

instance : Rel (α → β) where
  test M f := ∀ x, Sync M x → Sync M (fun i => f i (x i))
  localize hf e x hx :=
    (hf x hx).congr (e.mono fun _ h => congrFun h _)

lemma Sync.ap {f : Option ℕ → α → β} {x} (hf : Sync L f) (hx : Sync L x) :
    Sync L (fun i => f i (x i)) :=
  hf x hx

lemma Stable.ap {f : α → β} {x} (hf : Stable f) (hx : Stable x) : Stable (f x) :=
  ⟨fun M => (hf.sync M).ap (hx.sync M)⟩

lemma Sync.map {x : Option ℕ → α} (hx : Sync L x) (f : α → β) [Stable f] :
    Sync L (fun i => f (x i)) :=
  (constant f L).ap hx

/-! ## Discrete types -/

/-- Use `letI := ConstructibleMaps.plain ι` to treat an opaque index type as discrete. -/
abbrev plain (ι : Type*) : Rel ι where
  test _ x := ∀ᶠ i in total, x i = x none
  localize hx e := (hx.and e).mono fun _ h =>
    h.2.symm.trans (h.1.trans (total_iff.mp e).1)

class Discrete (α : Type*) [Rel α] : Prop where
  test {L : Lens} {x : Option ℕ → α} : Sync L x ↔ ∀ᶠ i in total, x i = x none

instance (ι : Type*) : @Discrete ι (plain ι) := @Discrete.mk ι (plain ι) .rfl

lemma discrete_iff [Discrete α] {x : Option ℕ → α} :
    Sync L x ↔ ∀ᶠ i in total, x i = x none :=
  Discrete.test

class AllStable (α : Type*) [Rel α] : Prop where
  all (a : α) : Stable a

attribute [instance low] AllStable.all

instance (priority := low) [Discrete α] : AllStable α where
  all _ := ⟨fun _ => discrete_iff.mpr (.of_forall fun _ => rfl)⟩

lemma Sync.flat [Discrete α] {x : Option ℕ → α} (hx : Sync L x) :
    ∀ᶠ i in total, x i = x none := discrete_iff.mp hx

lemma sync_pi [Discrete α] {x : Option ℕ → α → β}
    (h : ∀ a, Sync L (fun i => x i a)) :
    Sync L x := by
  intro a ha
  exact (h (a none)).congr (ha.flat.mono fun _ e => congrArg _ e.symm)

instance [Discrete α] [Finite α] [Discrete β] : Discrete (α → β) where
  test {M} {x} := by
    refine ⟨fun hx => ?_, fun h => sync_pi fun a =>
      discrete_iff.mpr (h.mono fun _ e => congrFun e a)⟩
    exact (eventually_all.mpr fun a => (hx.ap (constant a M)).flat).mono fun _ e => funext e

/-! ## Prop -/

instance : Rel Prop := plain _

variable {p : Option ℕ → Prop}

lemma Sync.target (hp : Sync L p) : p none ↔ ∀ᶠ i in edge, p i := by
  rw [eventually_congr ((total_iff.mp hp.flat).2.mono fun _ => iff_of_eq),
    eventually_const]

lemma Sync.pass (hp : Sync L p) (h : p none) : ∀ᶠ i in total, p i :=
  total_iff.mpr ⟨h, hp.target.mp h⟩

lemma sync_prop (h : p none ↔ ∀ᶠ i in edge, p i) : Sync L p := by
  refine discrete_iff.mpr (total_iff.mpr ⟨rfl, ?_⟩)
  by_cases hn : p none
  · exact (h.mp hn).mono fun _ hi => propext (iff_of_true hi hn)
  · exact (edge_not.mpr (h.not.mp hn)).mono fun _ hi => propext (iff_of_false hi hn)

lemma Sync.equiv {p' : Option ℕ → Prop} (hp : Sync L p) (e : ∀ i, p i ↔ p' i) :
    Sync L p' := hp.congr' fun i => propext (e i)

lemma Sync.negate (hp : Sync L p) : Sync L (fun i => ¬ p i) := hp.map Not

lemma sync_if {x y : Option ℕ → α} [DecidablePred p]
    (hp : Sync L p) (hx : Sync L x) (hy : Sync L y) :
    Sync L (fun i => if p i then x i else y i) := by
  by_cases h : p none
  · exact hx.congr ((hp.pass h).mono fun _ hi => (ite_eq_left hi).symm)
  · exact hy.congr ((hp.negate.pass h).mono fun _ hi => (ite_eq_right hi).symm)

instance [Discrete α] [AllStable β] : AllStable (α → β) where
  all f := ⟨fun M => sync_pi fun a => constant (f a) M⟩

/-! ## Full types: enable quantification -/

class Full (α : Type*) [Rel α] : Prop where
  fill (L : Lens) (a : α) : ∃ x, Sync L x ∧ x none = a
  extend (L : Lens) (x : Option ℕ → α) : ∃ y, Sync L y ∧ y =ᶠ[edge] x

lemma edge_witness {δ : Type*} {r : Option ℕ → δ → Prop}
    (h : ∀ᶠ i in edge, ∃ z, r i z) :
    ∃ z : Option ℕ → δ, ∀ᶠ i in edge, r i (z i) := by
  classical
  obtain ⟨_, d, _⟩ := h.exists
  refine ⟨fun i => if hi : ∃ z, r i z then hi.choose else d, h.mono fun i hi => ?_⟩
  dsimp only
  rw [dite_eq_left hi]; exact hi.choose_spec

lemma sync_exists [Full α] {r : Option ℕ → α → Prop} (hr : Sync L r) :
    Sync L (fun i => ∃ a, r i a) := by
  apply sync_prop
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, hx, rfl⟩ := Full.fill L a
    exact ((hr.ap hx).target.mp ha).mono fun i hi => ⟨x i, hi⟩
  · intro h
    obtain ⟨z, hz⟩ := edge_witness h
    obtain ⟨x, hx, he⟩ := Full.extend L z
    exact ⟨_, (hr.ap hx).target.mpr ((hz.and he).mono fun _ h => h.2.symm ▸ h.1)⟩

instance [Full α] : Stable (@Exists α) := ⟨fun _ _ => sync_exists⟩

lemma sync_forall [Full α] {r : Option ℕ → α → Prop} (hr : Sync L r) :
    Sync L (fun i => ∀ a, r i a) :=
  (sync_exists (L := L) (r := fun i a => ¬ r i a)
    (fun _ hx => (hr.ap hx).negate)).negate.equiv (by simp)

lemma sync_imp {p' : Option ℕ → Prop} (hp : Sync L p) (hp' : Sync L p') :
    Sync L (fun i => p i → p' i) :=
  ((constant (fun p q : Prop => p → q) L).ap hp).ap hp'

lemma sync_by_unique [Full α] {r : Option ℕ → α → Prop} {x : Option ℕ → α}
    (hr : Sync L r) (h : ∀ᶠ i in total, ∀ a, r i a ↔ a = x i) :
    Sync L x := by
  obtain ⟨y, hy, ey⟩ := Full.fill L (x none)

  exact hy.congr ((((hr.ap hy).pass (((total_iff.mp h).1 _).mpr ey)).and h).mono fun _ hi =>
    (hi.2 _).mp hi.1)

lemma sync_graph [Full α] {r : Option ℕ → α → Prop} {x : Option ℕ → α}
    (hr : Sync L r) (h : ∀ i a, r i a ↔ a = x i) :
    Sync L x := sync_by_unique hr (.of_forall h)

lemma pick_finite {ι : Type*} [Finite ι] {r : Option ℕ → ι → Prop}
    (h : ∀ᶠ i in edge, ∃ a, r i a) :
    ∃ a, ∀ᶠ i in edge, r i a := by
  by_contra he
  rw [not_exists] at he
  obtain ⟨i, ⟨a, ha⟩, hi⟩ :=
    (h.and (eventually_all.mpr fun a => edge_not.mpr (he a))).exists
  exact hi a ha

instance (priority := low) [Discrete α] [Finite α] : Full α where
  fill M a := ⟨_, constant a M, rfl⟩
  extend M x := by
    obtain ⟨a, ha⟩ := pick_finite (r := fun i a => a = x i) (.of_forall fun _ => ⟨_, rfl⟩)
    exact ⟨_, constant a M, ha⟩

instance [Discrete α] [Finite α] [Full β] : Full (α → β) where
  fill M f := by
    choose g hg h using fun a => Full.fill M (f a)
    exact ⟨fun i a => g a i, sync_pi hg, funext h⟩
  extend M f := by
    choose g hg h using fun a => Full.extend M (fun i => f i a)
    exact ⟨fun i a => g a i, sync_pi hg,
      (eventually_all.mpr h).mono fun _ => funext⟩

/-! ## Rigid types: equality allowed -/

class Rigid (α : Type*) [Rel α] : Prop where
  stable_eq : Stable (@Eq α)

attribute [instance] Rigid.stable_eq

lemma Sync.eq [Rigid α] {x y : Option ℕ → α} (hx : Sync L x) (hy : Sync L y) :
    Sync L (fun i => x i = y i) :=
  ((constant (@Eq α) L).ap hx).ap hy

instance [Rigid α] : Stable (@Ne α) :=
  ⟨fun _ _ hx _ hy => (hx.eq hy).negate⟩

instance (priority := low) [Discrete α] : Rigid α where
  stable_eq := ⟨fun _ _ hx _ hy => discrete_iff.mpr ((hx.flat.and hy.flat).mono fun _ hi =>
    congrArg₂ Eq hi.1 hi.2)⟩

instance [Full α] [Rigid β] : Rigid (α → β) where
  stable_eq := ⟨fun M f hf g hg =>
    (sync_forall (L := M) (r := fun i a => f i a = g i a)
      (fun _ hx => (hf.ap hx).eq (hg.ap hx))).equiv fun _ => funext_iff.symm⟩

/-! ## Transport -/

lemma discrete_of_injective [Discrete β] (f : α → β) (inj : Function.Injective f)
    (hf : ∀ {M x}, Sync M x ↔ Sync M (fun i => f (x i))) :
    Discrete α where
  test := hf.trans (discrete_iff.trans (eventually_congr (.of_forall fun _ => inj.eq_iff)))

lemma rigid_of_injective [Rigid β] (f : α → β) (inj : Function.Injective f)
    (hf : Stable f) : Rigid α where
  stable_eq := ⟨fun M _ hx _ hy =>
    (((hf.sync M).ap hx).eq ((hf.sync M).ap hy)).equiv fun _ => inj.eq_iff⟩

lemma full_of_surjective [Full β] (f : β → α) (surj : Function.Surjective f)
    (hf : Stable f) : Full α where
  fill M a := by
    obtain ⟨b, rfl⟩ := surj a
    obtain ⟨x, hx, rfl⟩ := Full.fill M b
    exact ⟨_, (hf.sync M).ap hx, rfl⟩
  extend M x := by
    choose y hy using fun i => surj (x i)
    obtain ⟨z, hz, ez⟩ := Full.extend M y
    exact ⟨_, (hf.sync M).ap hz, ez.mono fun i e => (congrArg f e).trans (hy i)⟩

abbrev via {δ : Type*} (f : δ → α) : Rel δ where
  test M x := Sync M (fun i => f (x i))
  localize hx e := hx.congr (e.mono fun _ => congrArg f)

/-! ## Subtypes -/

instance {P : α → Prop} : Rel (Subtype P) := via Subtype.val

section

variable {P : α → Prop}

instance : Stable (@Subtype.val α P) := ⟨fun _ _ hx => hx⟩

instance [Rigid α] : Rigid (Subtype P) :=
  rigid_of_injective Subtype.val Subtype.val_injective (stable _)

instance [Discrete α] : Discrete (Subtype P) :=
  discrete_of_injective Subtype.val Subtype.val_injective .rfl

lemma sync_subtype {x : Option ℕ → α} (h : ∀ i, P (x i)) (hx : Sync L x) :
    Sync L (fun i => Subtype.mk _ (h i)) := hx

instance [Full α] [Stable P] : Full (Subtype P) where
  fill M a := by
    classical
    obtain ⟨x, hx, h⟩ := Full.fill M a.val
    have hp := (hx.map P).pass (h.symm ▸ a.property)
    let y (i) : Subtype P := if hi : P (x i) then ⟨x i, hi⟩ else a
    have e : x =ᶠ[total] (fun i => (y i).val) := hp.mono fun i hi => by simp [y, hi]
    exact ⟨y, hx.congr e, Subtype.ext ((total_iff.mp e).1.symm.trans h)⟩
  extend M x := by
    obtain ⟨y, hy, ey⟩ := Full.extend M (fun i => (x i).val)
    have hp : P (y none) := (hy.map P).target.mpr (ey.mono fun i e =>
      e.symm ▸ (x i).property)
    let z (i) : Subtype P := if i = none then ⟨_, hp⟩ else x i
    refine ⟨z, ?_, edge_ne.mono fun _ hi => ite_eq_right hi⟩
    change Sync M (fun i => (z i).val)
    exact hy.congr (total_iff.mpr ⟨by simp [z],
      (ey.and edge_ne).mono fun _ h => h.1.trans (congrArg Subtype.val (ite_eq_right h.2).symm)⟩)

end

/-! ## Complex numbers -/

instance : Rel ℂ where
  test M x := M.q x = x none
  localize {M _ _} hx e :=
    ((M.eq_iff ..).mpr (total_iff.mp e).2).symm.trans (hx.trans (total_iff.mp e).1)

lemma sync_complex {x : Option ℕ → ℂ} : Sync L x ↔ L.q x = x none := .rfl

lemma Lens.lift (M : Lens) (x : Option ℕ → ℂ) :
    ∃ y, Sync M y ∧ y none = M.q x ∧ y =ᶠ[edge] x := by
  let y i := if i = none then M.q x else x i
  have ey : y =ᶠ[edge] x := edge_ne.mono fun _ h => ite_eq_right h
  have e : y none = M.q x := ite_eq_left rfl
  exact ⟨y, ((M.eq_iff ..).mpr ey).trans e.symm, e, ey⟩

instance : Full ℂ where
  fill M a := by
    obtain ⟨x, rfl⟩ := M.surj a
    obtain ⟨y, hy, e, _⟩ := M.lift x
    exact ⟨y, hy, e⟩
  extend M x := by
    obtain ⟨y, hy, _, e⟩ := M.lift x
    exact ⟨y, hy, e⟩

instance : Rigid ℂ where
  stable_eq := ⟨fun M x hx y hy => sync_prop (by
    dsimp only
    rw [← sync_complex.mp hx, ← sync_complex.mp hy, M.eq_iff]; rfl)⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps
