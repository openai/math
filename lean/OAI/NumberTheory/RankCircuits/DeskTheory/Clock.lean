module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Filter
open scoped Topology

abbrev Clock := ℕ → ℝ

namespace Clock

/-- Latest, slowest scale. -/
def now (x : Clock) := x 0

def rest (x : Clock) : Clock := fun n => x (n+1)

def cons (t : ℝ) (x : Clock) : Clock
  | 0 => t
  | n+1 => x n

variable (x y : Clock) (s t : ℝ)

@[simp] lemma now_cons : (cons t x).now = t := rfl
@[simp] lemma rest_cons : (cons t x).rest = x := rfl
@[simp] lemma cons_eta : cons x.now x.rest = x := by funext n; cases n <;> rfl

@[simp]
lemma cons_le_cons : cons s x ≤ cons t y ↔ s ≤ t ∧ x ≤ y := by
  constructor
  · exact fun h => ⟨h 0,fun n => h (n+1)⟩
  · rintro ⟨h,k⟩ (_|n)
    · exact h
    · exact k n

lemma le_iff : x ≤ y ↔ x.now ≤ y.now ∧ x.rest ≤ y.rest :=
  (cons_eta x).symm ▸ (cons_eta y).symm ▸ cons_le_cons ..

lemma parts_nonneg : 0 ≤ x ↔ 0 ≤ x.now ∧ 0 ≤ x.rest := le_iff 0 x

@[simp] lemma now_zero : now 0 = 0 := rfl
@[simp] lemma rest_zero : rest 0 = 0 := rfl
@[simp] lemma now_add : now (x+y) = x.now + y.now := rfl
@[simp] lemma rest_add : rest (x+y) = x.rest + y.rest := rfl
@[simp] lemma now_sub : now (x-y) = x.now - y.now := rfl
@[simp] lemma rest_sub : rest (x-y) = x.rest - y.rest := rfl
@[simp] lemma now_smul : now (t • x) = t * x.now := rfl
@[simp] lemma rest_smul : rest (t • x) = t • x.rest := rfl

def slow : Ultrafilter ℝ := Ultrafilter.of atTop

lemma slow_le : (slow : Filter ℝ) ≤ atTop := Ultrafilter.of_le _

def tick (f : Filter Clock) : Filter Clock :=
  (slow : Filter ℝ).bind fun t => f.map (cons t)

instance tick_neBot (f : Filter Clock) [NeBot f] : NeBot (tick f) := by
  refine ⟨fun h => ?_⟩
  have h₀ : ∅ ∈ tick f := h.symm ▸ mem_bot
  change ∀ᶠ _ in (slow : Filter ℝ), ∅ ∈ f at h₀
  exact empty_notMem _ h₀.exists.choose_spec

lemma tick_mono : Monotone tick := by
  intro _ _ h
  exact bind_mono le_rfl (Eventually.of_forall fun _ => map_mono h)

lemma tick_le : tick atTop ≤ atTop := by
  refine le_iInf (fun a => le_principal_iff.mpr ?_)
  change ∀ᶠ t in slow, ∀ᶠ x in atTop, a ≤ cons t x
  filter_upwards [(eventually_ge_atTop a.now).filter_mono slow_le] with t ht
  filter_upwards [eventually_ge_atTop a.rest] with x hx
  exact (le_iff ..).mpr ⟨ht,hx⟩

lemma exists_fixed : ∃ f : Filter Clock, f ≤ atTop ∧ NeBot f ∧ f = tick f := by
  let s : Set (Filter Clock) := {f | NeBot f ∧ tick f ≤ f}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c,
      ∃ z ∈ s, ∀ f ∈ c, z ≤ f := by
    intro c sub ord _ _
    refine ⟨sInf c, ⟨?_,?_⟩, fun _ => sInf_le⟩
    · exact sInf_neBot_of_directed ord.directedOn (fun h => (sub h).1.ne rfl)
    · exact le_sInf fun _ h => (tick_mono (sInf_le h)).trans (sub h).2
  obtain ⟨f,le,⟨n,t⟩,mx⟩ := zorn_le_nonempty₀ (α := OrderDual (Filter Clock)) s chain
    (atTop : Filter Clock) ⟨inferInstance, tick_le⟩
  have nt : NeBot (tick f) := @tick_neBot f n
  exact ⟨f,le,n,(show tick f = f from le_antisymm t (mx ⟨nt,tick_mono t⟩ t)).symm⟩

/-- Invariant under prepending a new slowest scale. This positive-orthant
filter is also an ultrafilter on cylinder events. -/
def horizon : Filter Clock := exists_fixed.choose

instance : NeBot horizon := exists_fixed.choose_spec.2.1

lemma horizon_le : horizon ≤ atTop := exists_fixed.choose_spec.1

lemma eventually_ge : ∀ᶠ y in horizon, x ≤ y :=
  (eventually_ge_atTop x).filter_mono horizon_le

lemma horizon_cons {p : Clock → Prop} :
    (∀ᶠ x in horizon, p x) ↔ ∀ᶠ t in slow, ∀ᶠ x in horizon, p (cons t x) := by
  change (∀ᶠ x in _, _) ↔ ∀ᶠ x in tick horizon, p x
  rw [← show horizon = tick horizon from exists_fixed.choose_spec.2.2]

lemma rest_tendsto : Tendsto rest horizon horizon := by
  intro p h
  change ∀ᶠ x in horizon, x.rest ∈ p
  exact horizon_cons.mpr (Eventually.of_forall fun _ => h)

lemma tendsto_cons {A : Type*} [TopologicalSpace A] {a : A} {f : Clock → A} {g : ℝ → A}
    (h : ∀ᶠ t : ℝ in slow, Tendsto (fun x => f (cons t x)) horizon (𝓝 (g t)))
    (ha : Tendsto g slow (𝓝 a)) :
    Tendsto f horizon (𝓝 a) := by
  intro U hU
  obtain ⟨V,hv,hopen,haV⟩ := mem_nhds_iff.mp hU
  change ∀ᶠ x in horizon, f x ∈ U
  rw [horizon_cons]
  filter_upwards [h,ha.eventually (hopen.mem_nhds haV)] with t h gt
  exact h.eventually (mem_of_superset (hopen.mem_nhds gt) hv)

/-- Depending on boundedly many coordinates, or even adaptively. -/
inductive Light {A : Type*} : (Clock → A) → Prop
  | const (a) : Light (fun _ => a)
  | step {g} : (∀ t, Light (fun x => g (cons t x))) → Light g

namespace Light

variable {A B C : Type*} {f : Clock → A}

lemma map (h : Light f) (g : A → B) : Light (fun x => g (f x)) := by
  induction h with
  | const => exact .const _
  | step _ ih => exact .step ih

lemma partial_left (h : Light f) (t : ℝ) : Light (fun x => f (cons t x)) := by
  cases h with
  | const => exact .const _
  | step h => exact h t

lemma tail (h : Light f) : Light (fun x => f x.rest) := .step (fun _ => h)

lemma combine (h : Light f) {g : Clock → B} (k : Light g) (u : A → B → C) :
    Light (fun x => u (f x) (g x)) := by
  induction h generalizing g with
  | const => exact k.map _
  | step _ ih => exact .step (fun t => ih t (k.partial_left t))

lemma ultra (h : Light f) (p : A → Prop) :
    (∀ᶠ x in horizon, p (f x)) ∨ (∀ᶠ x in horizon, ¬p (f x)) := by
  induction h with
  | const a =>
    exact (em (p a)).imp (fun h => Eventually.of_forall (fun _ => h))
      (fun h => Eventually.of_forall (fun _ => h))
  | step _ ih =>
    rw [horizon_cons, horizon_cons (p := fun x => ¬p _)]
    exact Ultrafilter.eventually_or.mp (Eventually.of_forall ih)

lemma compact [TopologicalSpace A] (h : Light f) {s : Set A} (k : IsCompact s)
    (e : ∀ᶠ x in horizon, f x ∈ s) :
    ∃ a ∈ s, Tendsto f horizon (𝓝 a) := by
  obtain ⟨a,ha,t⟩ := k.ultrafilter_le_nhds ((Ultrafilter.of horizon).map f)
    (le_principal_iff.mpr (Ultrafilter.of_le horizon e))
  refine ⟨a,ha, fun U hU => ?_⟩
  rcases h.ultra (· ∈ U) with g|g
  · exact g
  · have v : ∀ᶠ x in Ultrafilter.of horizon, f x ∈ U := t hU
    obtain ⟨_,m,n⟩ := (v.and (g.filter_mono (Ultrafilter.of_le _))).exists
    exact (n m).elim

end Light

end Clock
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
