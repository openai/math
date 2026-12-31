module

public import OAI.NumberTheory.Langlands.Near.Row
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Deck action and finite levels on rows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open Function

abbrev Column (X H B : Type) [NormedCommRing B] := Row (X × H) B

variable {X H B : Type} [NormedCommRing B]

/-- Constant in each fiber. -/
def base : Row X B →ₐ[B] Column X H B :=
  Row.pull Prod.fst

@[simp] lemma base_apply (f : Row X B) (x : X × H) : base f x = f x.1 := rfl

lemma norm_base [Nonempty H] (f : Row X B) : ‖base (H := H) f‖ = ‖f‖ :=
  Row.norm_pull Prod.fst_surjective f

def atH (h : H) : Column X H B →ₐ[B] Row X B :=
  Row.pull (·, h)

@[simp] lemma atH_apply (h : H) (f : Column X H B) (x : X) : atH h f x = f (x,h) := rfl

section change

variable {Y : Type}

def changeBase (p : Y → X) : Column X H B →ₐ[B] Column Y H B :=
  Row.pull (fun t => (p t.1,t.2))

@[simp] lemma change_apply (p : Y → X) (f : Column X H B) (t : Y × H) :
    changeBase p f t = f (p t.1,t.2) := rfl

lemma norm_change {p : Y → X} (hp : Surjective p) (f : Column X H B) :
    ‖changeBase p f‖ = ‖f‖ :=
  Row.norm_pull (hp.prodMap surjective_id) f

end change

section group

variable [Group H]

/-- Deck action on columns, acting via right multiplication on the domain. -/
def deck (h : H) : Column X H B →ₐ[B] Column X H B :=
  Row.pull (fun t => (t.1, t.2*h))

@[simp] lemma deck_apply (h : H) (f : Column X H B) (t : X × H) :
    deck h f t = f (t.1,t.2*h) := rfl

lemma deck_mul (g h : H) (f : Column X H B) :
    deck (g*h) f = deck g (deck h f) := by ext; simp [mul_assoc]

@[simp] lemma deck_one (f : Column X H B) : deck 1 f = f := by ext; simp

@[simp] lemma deck_base (h : H) (f : Row X B) : deck h (base f) = base f := rfl

lemma norm_deck (h : H) (f : Column X H B) : ‖deck h f‖ = ‖f‖ :=
  Row.norm_pull (surjective_id.prodMap (Equiv.mulRight h).surjective) f

section infl

variable {L : Type} [Group L] (r : H →* L)

/-- Inflation from a quotient of the deck group. -/
def infl : Column X L B →ₐ[B] Column X H B :=
  Row.pull (fun t => (t.1,r t.2))

@[simp] lemma infl_apply (f : Column X L B) (t : X × H) :
    infl r f t = f (t.1,r t.2) := rfl

lemma deck_infl (h : H) (f : Column X L B) :
    deck h (infl r f) = infl r (deck (r h) f) := by ext; simp

variable {r}

lemma norm_infl (hr : Surjective r) (f : Column X L B) :
    ‖infl r f‖ = ‖f‖ :=
  Row.norm_pull (surjective_id.prodMap hr) f

lemma isometry_infl (hr : Surjective r) : Isometry (infl (X := X) (B := B) r) :=
  Row.isometry_pull (surjective_id.prodMap hr)

lemma down_infl (hr : Surjective r) {f : Column X H B}
    (hf : ∀ h, r h = 1 → deck h f = f) :
    ∃ g, infl r g = f := by
  apply Row.factor (surjective_id.prodMap hr)
  rintro ⟨x,h⟩ ⟨y,k⟩ e
  change (x,r h) = (y,r k) at e
  obtain ⟨rfl, ek⟩ := Prod.mk.inj e
  simpa using DFunLike.congr_fun (hf (k⁻¹*h) (by simp [ek])) (x,k)

end infl

variable [TopologicalSpace H]

abbrev Levels (H : Type) [Group H] [TopologicalSpace H] := OpenNormalSubgroup H

section
variable (U : Levels H)

abbrev Cell := H ⧸ U.toSubgroup

def code : H →* Cell U := QuotientGroup.mk' _

lemma code_surj : Surjective (code U) := QuotientGroup.mk'_surjective _

lemma code_one (h : H) : code U h = 1 ↔ h ∈ U := QuotientGroup.eq_one_iff _

lemma continuous_code : Continuous (code U) := QuotientGroup.continuous_mk

def rep (c : Cell U) : H := (code_surj U c).choose

@[simp] lemma code_rep (c : Cell U) : code U (rep U c) = c := (code_surj U c).choose_spec

scoped instance [IsTopologicalGroup H] [CompactSpace H] : Fintype (Cell U) :=
  Fintype.ofFinite _

end

scoped instance : Nonempty (Levels H) := ⟨⟨⊤, Subgroup.normal_top⟩⟩

def Level (U : Levels H) (f : Column X H B) : Prop :=
  ∀ h ∈ U, deck h f = f

lemma level_infl (U : Levels H) (f : Column X (Cell U) B) :
    Level U (infl (code U) f) :=
  fun h hh => by rw [deck_infl, (code_one ..).mpr hh, deck_one]

lemma level_base (U : Levels H) (f : Row X B) : Level U (base f) := fun _ _ => rfl

namespace Level

variable {U V : Levels H} {f g : Column X H B}

lemma mono (hf : Level U f) (h : V ≤ U) : Level V f := fun _ ha => hf _ (h ha)

lemma down (hf : Level U f) : ∃ a, infl (code U) a = f :=
  down_infl (code_surj U) fun h hh => hf h ((code_one ..).mp hh)

lemma point (hf : Level U f) (x : X) {h k : H} (e : code U h = code U k) :
    f (x,h) = f (x,k) := by
  obtain ⟨a,rfl⟩ := hf.down
  simp only [infl_apply, e]

lemma shift (hf : Level U f) {h k : H} (e : code U h = code U k) :
    deck h f = deck k f := by
  obtain ⟨a,rfl⟩ := hf.down
  rw [deck_infl, deck_infl, e]

lemma add (hf : Level U f) (hg : Level U g) : Level U (f + g) :=
  fun h hh => by rw [map_add, hf h hh, hg h hh]

lemma mul (hf : Level U f) (hg : Level U g) : Level U (f * g) :=
  fun h hh => by rw [map_mul, hf h hh, hg h hh]

lemma moved (hf : Level U f) (h : H) : Level U (deck h f) := by
  obtain ⟨a,rfl⟩ := hf.down
  rw [deck_infl]
  exact level_infl U _

lemma change {Y : Type} (hf : Level U f) (p : Y → X) : Level U (changeBase p f) :=
  fun h hh => congrArg (changeBase p) (hf h hh)

/-- Locally constant on fibers. -/
lemma open_fiber [IsTopologicalGroup H] (hf : Level U f) (x : X) (s : Set B) :
    IsOpen {h | f (x,h) ∈ s} := by
  obtain ⟨a,rfl⟩ := hf.down
  exact (isOpen_discrete {c | a (x,c) ∈ s}).preimage (continuous_code U)

end Level

end group

/-! ### Trace -/

variable {ι : Type} [Fintype ι] (r : ι → H)

/-- Sum over given deck elements, typically representatives of a quotient. -/
def sumAt : Column X H B →ₗ[B] Row X B :=
  ∑ i, (atH (r i)).toLinearMap

lemma sumAt_col (f : Column X H B) : sumAt r f = ∑ i, atH (r i) f := by
  simp [sumAt]

lemma sumAt_apply (f : Column X H B) (x : X) :
    sumAt r f x = ∑ i, f (x,r i) := by simp [sumAt_col]

lemma sumAt_base (f : Row X B) :
    sumAt r (base f) = Fintype.card ι • f := by
  simp [sumAt_col, show ∀ h : H, atH h (base f) = f from fun _ => rfl]

lemma sumAt_mul (f : Row X B) (g : Column X H B) :
    sumAt r (base f * g) = f * sumAt r g := by
  ext
  simp [sumAt_apply, Finset.mul_sum]

lemma sumAt_change {Y : Type} (p : Y → X) (f : Column X H B) :
    sumAt r (changeBase p f) = Row.pull p (sumAt r f) := by
  ext
  simp [sumAt_apply]

lemma norm_sumAt [IsUltrametricDist B] (f : Column X H B) :
    ‖sumAt r f‖ ≤ ‖f‖ := by
  rw [sumAt_col]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    fun _ _ => Row.pull_le _ _

lemma continuous_sumAt [IsUltrametricDist B] :
    Continuous (sumAt (X := X) (B := B) r) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f => by simpa using norm_sumAt r f

variable [Group H]

lemma base_sum [Fintype H] (f : Column X H B) :
    base (sumAt id f) = ∑ h, deck h f := by
  ext ⟨x,h⟩
  simp only [base_apply, sumAt_apply, id_eq, Row.sum_apply, deck_apply]
  exact (Equiv.sum_comp (Equiv.mulLeft h) (fun k => f (x,k))).symm

variable [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

lemma sum_rep_infl (U : Levels H) (f : Column X (Cell U) B) :
    sumAt (rep U) (infl (code U) f) = sumAt id f := by
  ext
  simp [sumAt_apply]

lemma Level.base_rep {U : Levels H} {f : Column X H B} (hf : Level U f) :
    base (sumAt (rep U) f) = ∑ i, deck (rep U i) f := by
  obtain ⟨a,rfl⟩ := hf.down
  simp only [sum_rep_infl, deck_infl, code_rep, ← map_sum, ← base_sum]
  rfl
