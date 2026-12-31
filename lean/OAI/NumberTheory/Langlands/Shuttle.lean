module

public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.Meter.TagOps
public import OAI.NumberTheory.Langlands.Meter.Joint
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A finite wreath construction

With the group law of the wreath step of P2 Picard,
for induced cocycle targets. We include direct algebra
definitions so we can use exactly the right-action conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

/-- Imprimitive wreath target: finite tag shifts, with coordinates
indexed by the tags themselves. -/
def Shuttle (A B : Type*) := A × (A → B)

namespace Shuttle

variable {A B : Type*}

def make (a : A) (x : A → B) : Shuttle A B := (a, x)
def tag (r : Shuttle A B) : A := Prod.fst r
def atTag (r : Shuttle A B) (i : A) : B := Prod.snd r i

@[ext] lemma ext {r s : Shuttle A B} (ht : r.tag = s.tag) (h : ∀ i, r.atTag i = s.atTag i) : r = s :=
  Prod.ext ht (funext h)

section
variable [Group A] [Group B]

instance : Mul (Shuttle A B) where
  mul r s := make (r.tag * s.tag) fun i => r.atTag i * s.atTag (i * r.tag)

instance : Inv (Shuttle A B) where
  inv r := make r.tag⁻¹ fun i => (r.atTag (i * r.tag⁻¹))⁻¹

instance : One (Shuttle A B) where
  one := make 1 fun _ => 1

@[simp] lemma tag_mul (r s : Shuttle A B) : (r*s).tag = r.tag * s.tag := rfl
@[simp] lemma tag_inv (r : Shuttle A B) : (r⁻¹).tag = r.tag⁻¹ := rfl
@[simp] lemma tag_one : (1 : Shuttle A B).tag = 1 := rfl

@[simp] lemma atTag_mul (r s : Shuttle A B) (i) :
    (r*s).atTag i = r.atTag i * s.atTag (i * r.tag) := rfl
@[simp] lemma atTag_inv (r : Shuttle A B) (i) :
    (r⁻¹).atTag i = (r.atTag (i * r.tag⁻¹))⁻¹ := rfl
@[simp] lemma atTag_one (i : A) : (1 : Shuttle A B).atTag i = 1 := rfl

instance : Group (Shuttle A B) where
  one_mul r := by ext <;> simp
  mul_one r := by ext <;> simp
  mul_assoc r s t := by ext <;> simp [mul_assoc]
  inv_mul_cancel r := by ext <;> simp

/-- Coordinate in the ratio x y⁻¹. -/
lemma ratio (x y : Shuttle A B) (i) :
    (x * y⁻¹).atTag i = x.atTag i * (y.atTag (i * (x.tag * y.tag⁻¹)))⁻¹ := by
  simp [mul_assoc]

lemma tag_eq_mul_pow {r : Shuttle A B} (h : r.tag = 1) (i : A) (n : ℤ) :
    (r ^ n).atTag i = r.atTag i ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, atTag_mul]
    rw [zpow_one,h,mul_one,ih]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add]
    rw [zpow_neg_one,zpow_neg_one, atTag_mul, tag_inv, atTag_inv, h, inv_one, mul_one]
    rw [ih]

end

variable [TopologicalSpace A] [TopologicalSpace B]

instance : TopologicalSpace (Shuttle A B) :=
  inferInstanceAs (TopologicalSpace (A × (A → B)))

variable {X : Type*} [TopologicalSpace X]

lemma continuous_tag : Continuous (@tag A B) := continuous_fst
lemma continuous_atTag (i) : Continuous (fun x : Shuttle A B => x.atTag i) :=
  (continuous_apply i).comp continuous_snd

lemma continuous {f : X → Shuttle A B} (ht : Continuous (fun x => (f x).tag))
    (hi : ∀ i, Continuous (fun x => (f x).atTag i)) :
    Continuous f :=
  ht.prodMk (continuous_pi hi)

private lemma continuous_coord [DiscreteTopology A] {f : X → Shuttle A B} {i : X → A}
    (hf : Continuous f) (hi : Continuous i) :
    Continuous fun x => (f x).atTag (i x) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply ((continuous_atTag (i x)).comp hf).continuousAt.congr_of_eventuallyEq
  filter_upwards [hi.continuousAt.eventually (by simp :
    ∀ᶠ y in nhds (i x), y = i x)] with y h
  rw [h, Function.comp_apply]

variable [DiscreteTopology A] [Finite A] [Group A] [Group B] [IsCompactLie B]

instance : IsTopologicalGroup (Shuttle A B) where
  continuous_mul := by
    refine continuous ((continuous_tag.comp continuous_fst).mul <|
      continuous_tag.comp continuous_snd) ?_
    intro i
    simp_rw [atTag_mul]
    exact ((continuous_atTag i).comp continuous_fst).mul <|
      continuous_coord continuous_snd (continuous_const.mul (continuous_tag.comp continuous_fst))
  continuous_inv := by
    refine continuous continuous_tag.inv fun i => ?_
    simp_rw [atTag_inv]
    exact (continuous_coord continuous_id (continuous_const.mul continuous_tag.inv)).inv

instance : IsLie (Shuttle A B) := by
  obtain ⟨V,v,nss⟩ := IsLie.nss_zpow B
  have ev : ∀ᶠ r : Shuttle A B in nhds 1, r.tag = 1 ∧ ∀ i, r.atTag i ∈ V :=
    Filter.Eventually.and
      ((continuous_tag.continuousAt (x := (1 : Shuttle A B))).eventually (p := fun y => y = 1)
        (show ∀ᶠ y in nhds (1 : A), y = 1 by simp)) <|
      Filter.eventually_all.mpr fun i => (continuous_atTag i).continuousAt.preimage_mem_nhds v
  apply IsLie.of_zpow (U := {r : Shuttle A B | r.tag = 1 ∧ ∀ i, r.atTag i ∈ V}) ev
  intro r h
  have rt : r.tag = 1 := by simpa using (h 1).1
  refine ext rt fun i => nss _ fun n => ?_
  exact tag_eq_mul_pow rt i n ▸ (h n).2 i

instance : IsCompactLie (Shuttle A B) :=
  letI : CompactSpace (Shuttle A B) := inferInstanceAs (CompactSpace (A × (A → B)))
  letI : T2Space (Shuttle A B) := inferInstanceAs (T2Space (A × (A → B)))
  letI : SecondCountableTopology (Shuttle A B) :=
    inferInstanceAs (SecondCountableTopology (A × (A → B)))
  { }

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Picard

namespace OAI.NumberTheory.Langlands.Meter
open _root_.MeasureTheory Set
open scoped ENNReal

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]
  {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
  {T : Type*} [MeasurableSpace T]
  (m : Meter α A) (P : IndepPair α β γ) (f : A → Meter β T)

private lemma finite_isTag (x : A → β) : m.IsTag P x (m.tag P x) := by
  have h := m.isTag_simpleTag P (.ofFinite x)
  change m.IsTag P x _ at h
  exact h.tag_eq.symm ▸ h

/-- Finite switch, using one right-hand meter for each left-hand outcome;
no need for different meters of `f` to split one another. -/
def switch : Meter γ T :=
  ofCell (fun s => m.tag P fun a => (f a).cell s)
    (m.measure.bind fun a => (f a).measure)
    (by simp_rw [cell_empty]; exact (m.isTag_bot P).tag_eq)
    (by simp_rw [cell_univ]; exact (m.isTag_top P).tag_eq)
    (by
      intro s t hs ht
      simp_rw [cell_inter _ hs ht]
      exact ((m.finite_isTag P _).inf (m.finite_isTag P _)).tag_eq)
    (by
      intro s t hs ht
      simp_rw [cell_union _ hs ht]
      exact ((m.finite_isTag P _).sup (m.finite_isTag P _)).tag_eq)
    (by
      intro s hs
      rw [Measure.bind_apply hs (measurable_of_countable _).aemeasurable]
      simp_rw [measure_apply _ hs, (m.finite_isTag P _).rk_sub]
      rw [ofReal_integral_eq_lintegral_ofReal]
      · exact (SimpleFunc.ofFinite (fun a => rk ((f a).cell s) - rk (⊥ : β))).integrable_of_isFiniteMeasure
      · exact Filter.Eventually.of_forall fun _ => sub_nonneg.mpr (rk_mono bot_le))

lemma switch_only {s : Set T} (hs : MeasurableSet s) (a : A)
    (h : ∀ b, b ≠ a → (f b).cell s = ⊥) :
    (m.switch P f).cell s = P.rect (m.cell {a}) ((f a).cell s) := by
  classical
  unfold switch
  rw [cell_ofCell hs]
  apply IsTag.tag_eq
  unfold IndepPair.rect
  rw [inf_comm]
  refine ((m.isTag_const P _).inf_cell (measurableSet_singleton a)).congr ?_
  exact Filter.Eventually.of_forall fun b => by
    by_cases e : b = a
    · subst b; simp
    · simp [e, h b e]

end OAI.NumberTheory.Langlands.Meter

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Shuttle
open Set
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Generating windows (also used with edge outputs). -/
def slot (a i : A) (s : Set B) : Set (Shuttle A B) :=
  {x | x.tag = a ∧ x.atTag i ∈ s}

instance : MeasurableSpace (Shuttle A B) :=
  inferInstanceAs (MeasurableSpace (A × (A → B)))

lemma measurable_tag : Measurable (@tag A B) := measurable_fst
lemma measurable_atTag (i : A) : Measurable fun x : Shuttle A B => x.atTag i :=
  (measurable_pi_apply i).comp measurable_snd

lemma measurable_make (a : A) : Measurable (make (B := B) a) :=
  measurable_const.prodMk measurable_id

instance [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Finite A]
    [TopologicalSpace B] [BorelSpace B] [SecondCountableTopology B] :
    BorelSpace (Shuttle A B) :=
  inferInstanceAs (BorelSpace (A × (A → B)))

variable [MeasurableSingletonClass A]

lemma measurableSet_slot (a i : A) {s : Set B} (hs : MeasurableSet s) :
    MeasurableSet (slot a i s) :=
  (measurable_tag <| measurableSet_singleton a).inter (measurable_atTag i hs)

variable [Finite A]

open MeasurableSpace

def fan (i : A) (s : A → Set B) : Set (Shuttle A B) :=
  {x | x.atTag i ∈ s x.tag}

lemma measurableSet_fan (i : A) {s : A → Set B} (hs : ∀ a, MeasurableSet (s a)) :
    MeasurableSet (fan i s) := by
  have : fan i s = ⋃ a, slot a i (s a) := by ext; simp [fan, slot]
  rw [this]
  exact MeasurableSet.iUnion fun _ => measurableSet_slot _ _ (hs _)

lemma generate_fan [Nonempty A] :
    generateFrom {w | ∃ i s, (∀ a, MeasurableSet (s a)) ∧ w = fan i s} =
    (inferInstance : MeasurableSpace (Shuttle A B)) := by
  classical
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨_,_,hs,rfl⟩; exact measurableSet_fan _ hs
  let gen : MeasurableSpace (Shuttle A B) :=
    generateFrom {w | ∃ i s, (∀ a, MeasurableSet (s a)) ∧ w = fan i s}
  have mt : Measurable (@tag A B) := by
    intro s _
    obtain ⟨i⟩ := ‹Nonempty A›
    refine GenerateMeasurable.basic _ ⟨i, fun a => if a ∈ s then univ else ∅, ?_, ?_⟩
    · intro a; by_cases h : a ∈ s <;> simp [h]
    · ext x; by_cases h : x.tag ∈ s <;> simp [fan,h]
  have ma (i : A) : Measurable (fun x : Shuttle A B => x.atTag i) :=
    fun s hs => GenerateMeasurable.basic _ ⟨i,fun _ => s,fun _ => hs,rfl⟩
  intro s hs
  exact (mt.prodMk (Measurable.of_eval ma)) hs

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]

/-- With one commuting array of meters for *each* tag (no
commutation across tag values required), build a shuttle-meter. -/
theorem pack [RankCC β] [StandardBorelSpace B]
    (m : Meter α A) (P : IndepPair α β γ)
    (Y : A → A → Meter β B) (h : ∀ a i j, (Y a i).Commute (Y a j)) :
    ∃ r : Meter γ (Shuttle A B), ∀ a i s, MeasurableSet s →
      r.cell (slot a i s) = P.rect (m.cell {a}) ((Y a i).cell s) := by
  let f a := Meter.pi (Y a) (h a)
  refine ⟨m.switch P (fun a => (f a).map _ (measurable_make a)), ?_⟩
  intro a i s hs
  have hw := measurableSet_slot a i hs
  rw [Meter.switch_only _ _ _ hw a]
  · rw [Meter.cell_map _ hw]
    have : make a ⁻¹' slot a i s = (fun x => x i) ⁻¹' s := by
      ext; exact and_iff_right rfl
    rw [this, ← (f a).cell_marginal i hs, Meter.marginal_pi]
  · intro b e
    have : make b ⁻¹' slot a i s = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx => e hx.1
    rw [Meter.cell_map _ hw, this, Meter.cell_empty]

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Shuttle
