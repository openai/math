module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Order.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

namespace OAI

/-!
# Working at the limiting block stratification

We construct families indexed by `R` large (and the freely varying threshold D).
The topology of the blocks does not change, and we do not need a geometric
subdivision at every intermediate pin scale: we glue along the *limiting*
stratification of fixed block points. Every verification can be made separately
at interior points, face points, and corners with R large and the variable
point close enough (`near`).

Our formulas specify **ambient germs** along closed sets; this matters because
we later descend through seam maps identifying ambient neighborhoods. Agreement
on a region always means agreement of these germs (`Same`, `Agrees`).
-/

@[expose] public section
open Filter Topology Set
namespace Yamabe.Surgery.BlockGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X} {L : Set Y}
  {z : X} {F : X → Y}

/-- With the first variable R large and second variable in K near z. -/
abbrev near (K : Set X) (z : X) : Filter (ℝ × X) :=
  atTop ×ˢ 𝓝[K] z

theorem time {p : ℝ → Prop} (hp : ∀ᶠ R in atTop, p R) :
    ∀ᶠ t in near K z, p t.1 :=
  tendsto_fst.eventually hp

theorem space {p : X → Prop} (hp : ∀ᶠ x in 𝓝 z, p x) :
    ∀ᶠ t in near K z, p t.2 :=
  tendsto_snd.eventually (hp.filter_mono nhdsWithin_le_nhds)

theorem here : ∀ᶠ t in near K z, t.2 ∈ K :=
  tendsto_snd.eventually self_mem_nhdsWithin

theorem around {p : ℝ × X → Prop} (hp : ∀ᶠ t in atTop ×ˢ 𝓝 z, p t) :
    ∀ᶠ t in near K z, p t :=
  hp.filter_mono (prod_mono le_rfl nhdsWithin_le_nhds)

theorem within_iff (p : ℝ × X → Prop) :
    (∀ᶠ t in near K z, p t) ↔ (∀ᶠ t in atTop ×ˢ 𝓝 z, t.2 ∈ K → p t) := by
  constructor
  · intro h
    obtain ⟨q, hq, r, hr, h⟩ := eventually_prod_iff.mp h
    filter_upwards [tendsto_fst.eventually hq,
      tendsto_snd.eventually (eventually_nhdsWithin_iff.mp hr)] with ⟨R, x⟩ hR hx hK
    exact h hR (hx hK)
  · intro h
    filter_upwards [here, around h] with t ht h using h ht

/-- Transport an eventual statement from the target chart. -/
theorem on_map (hF : ContinuousAt F z) (hK : ∀ᶠ x in 𝓝 z, x ∈ K → F x ∈ L)
    {p : ℝ × Y → Prop} (hp : ∀ᶠ t in near L (F z), p t) :
    ∀ᶠ t in near K z, p (t.1, F t.2) :=
  (tendsto_id.prodMap (tendsto_nhdsWithin_iff.mpr ⟨hF.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_iff.mpr hK⟩)).eventually hp

/-- Transport from the source through a local homeomorphism. -/
theorem via (hm : map F (𝓝 z) = 𝓝 (F z)) (hK : ∀ᶠ x in 𝓝 z, F x ∈ L → x ∈ K)
    {p : ℝ × Y → Prop} (hp : ∀ᶠ t in near K z, p (t.1, F t.2)) :
    ∀ᶠ t in near L (F z), p t := by
  rw [within_iff, ← hm, ← map_id (f := (atTop : Filter ℝ)), prod_map_map_eq, eventually_map]
  rw [within_iff] at hp
  filter_upwards [hp, tendsto_snd.eventually hK] with t ht hs hL
  exact ht (hs hL)

/-- Compactness extracts the uniform eventual global conclusion. -/
theorem global (hK : IsCompact K) {p : ℝ → X → Prop}
    (hp : ∀ z ∈ K, ∀ᶠ t in near K z, p t.1 t.2) :
    ∀ᶠ R in atTop, ∀ x ∈ K, p R x := by
  have h : ∀ᶠ t : ℝ × X in atTop ×ˢ 𝓝ˢ K, t.2 ∈ K → p t.1 t.2 :=
    hK.mem_prod_nhdsSet_of_forall (fun z hz => (within_iff _).mp (hp z hz))
  exact h.curry.mono fun _ hx x hKx => hx.self_of_nhdsSet x hKx hKx

/-- Variant with an existential loss constant. -/
theorem global_bound (hK : IsCompact K) {p : ℝ → ℝ → X → Prop}
    (mono : ∀ {C C' : ℝ} {R x}, 1 ≤ C → C ≤ C' → p C R x → p C' R x)
    (hp : ∀ z ∈ K, ∃ C, 1 ≤ C ∧ ∀ᶠ t in near K z, p C t.1 t.2) :
    ∃ C, 1 ≤ C ∧ ∀ᶠ R in atTop, ∀ x ∈ K, p C R x := by
  refine hK.induction_on (p := fun s => ∃ C, 1 ≤ C ∧ ∀ᶠ R in atTop, ∀ x ∈ s, p C R x)
    ?_ ?_ ?_ ?_
  · exact ⟨1, le_rfl, Eventually.of_forall fun _ _ h => h.elim⟩
  · rintro _ _ h ⟨C, hC, hR⟩
    exact ⟨C, hC, hR.mono fun _ r x hx => r x (h hx)⟩
  · rintro _ _ ⟨C, hC, hR⟩ ⟨D, hD, hS⟩
    refine ⟨max C D, hC.trans (le_max_left ..), ?_⟩
    filter_upwards [hR, hS] with R h h' x hx
    exact Or.elim hx (fun hy => mono hC (le_max_left ..) (h x hy))
      (fun hy => mono hD (le_max_right ..) (h' x hy))
  · intro x hx
    obtain ⟨C, hC, h⟩ := hp x hx
    obtain ⟨q, hq, r, hr, h⟩ := eventually_prod_iff.mp h
    exact ⟨{x | r x}, hr, C, hC, hq.mono fun _ hs _ hx => h hs hx⟩

variable {Z : Type}

/-- Agreement as ambient germs, uniformly in the threshold. -/
def Same (z : X) (f g : ℝ → X → Z) : Prop :=
  ∀ᶠ x in 𝓝 z, ∀ D, f D x = g D x

namespace Same
variable {f g h : ℝ → X → Z}

@[refl] theorem refl (z : X) (f : ℝ → X → Z) : Same z f f :=
  Eventually.of_forall fun _ _ => rfl

@[symm] theorem symm (h : Same z f g) : Same z g f :=
  Eventually.mono h fun _ h D => (h D).symm

theorem trans (h₁ : Same z f g) (h₂ : Same z g h) : Same z f h :=
  (Eventually.and h₁ h₂).mono fun _ h D => (h.1 D).trans (h.2 D)

theorem eq (h : Same z f g) (D : ℝ) : f D z = g D z :=
  mem_of_mem_nhds h D

theorem joint (h : Same z f g) [TopologicalSpace ℝ] (D : ℝ) :
    ∀ᶠ t in 𝓝 (D, z), f t.1 t.2 = g t.1 t.2 :=
  ((continuous_snd.tendsto (D, z)).eventually (p := fun x => ∀ D, f D x = g D x) h).mono
    fun _ h => h _

end Same

/-- Limiting germ agreement. -/
def Agrees (K : Set X) (z : X) (f g : ℝ → ℝ → X → Z) : Prop :=
  ∀ᶠ t in near K z, Same t.2 (f t.1) (g t.1)

namespace Agrees
variable {f g h : ℝ → ℝ → X → Z}

theorem ev (h : Agrees K z f g) :
    ∀ᶠ t in near K z, Same t.2 (f t.1) (g t.1) := h

@[refl] theorem refl (K : Set X) (z : X) (f : ℝ → ℝ → X → Z) :
    Agrees K z f f :=
  Eventually.of_forall fun _ => Same.refl ..

@[symm] theorem symm (h : Agrees K z f g) : Agrees K z g f :=
  h.ev.mono fun _ h => h.symm

theorem trans (h₁ : Agrees K z f g) (h₂ : Agrees K z g h) : Agrees K z f h :=
  (h₁.ev.and h₂.ev).mono fun _ h => h.1.trans h.2

end Agrees

/-- Glue formulas specified at limiting points. -/
theorem glue [RegularSpace X] (hK : IsCompact K) (formula : X → ℝ → ℝ → X → Z)
    (hag : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, y ∈ K → Agrees K y (formula z) (formula y)) :
    ∃ f, ∀ z ∈ K, Agrees K z f (formula z) := by
  classical
  -- Take a finite closed shrinking.
  have (z : X) (hz : z ∈ K) :
      ∃ s ∈ 𝓝 z, IsClosed s ∧
        ∀ y ∈ s, y ∈ K → Agrees K y (formula z) (formula y) :=
    (exists_mem_nhds_isClosed_subset (hag z hz)).imp fun _ ⟨hs, hc, h⟩ =>
      ⟨hs, hc, fun _ hy => h hy⟩
  choose! s hs hc ha using this
  obtain ⟨I, hI, hcover⟩ := hK.elim_nhds_subcover_nhdsSet hs
  -- At each point choose any covering formula.
  let pick (x : X) := if h : ∃ z ∈ I, x ∈ s z then h.choose else x
  have hpick : ∀ x ∈ ⋃ z ∈ I, s z, pick x ∈ I ∧ x ∈ s (pick x) := by
    intro x hx
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp hx
    have h : ∃ z ∈ I, x ∈ s z := ⟨z, hz, hx⟩
    simpa only [pick, dite_eq_left h] using h.choose_spec
  refine ⟨fun R D x => formula (pick x) R D x, fun z hz => ?_⟩
  -- Near z, the chosen formula *also* covers z (by closedness).
  have hz' : ∀ᶠ x in 𝓝 z, pick x ∈ I ∧ z ∈ s (pick x) := by
    have hs' : ∀ᶠ x in 𝓝 z, ∀ i ∈ I, x ∈ s i → z ∈ s i := by
      refine (eventually_all_finset I).mpr fun i hi => ?_
      by_cases h : z ∈ s i
      · exact Eventually.of_forall fun _ _ => h
      exact ((hc i (hI i hi)).isOpen_compl.eventually_mem h).mono fun _ hx hy => (hx hy).elim
    filter_upwards [hs', (mem_nhdsSet_iff_forall.mp hcover) z hz] with x h hx
    exact ⟨(hpick x hx).1, h _ (hpick x hx).1 (hpick x hx).2⟩
  -- Every formula covering z agrees.
  have hall : ∀ᶠ t in near K z, ∀ i ∈ I, z ∈ s i →
      Same t.2 (formula i t.1) (formula z t.1) := by
    refine (eventually_all_finset I).mpr fun i hi => ?_
    by_cases h : z ∈ s i
    · exact (ha i (hI i hi) z h hz).ev.mono fun _ ha _ => ha
    exact Eventually.of_forall fun _ hi => (h hi).elim
  unfold Agrees Same
  filter_upwards [hall, space (eventually_eventually_nhds.mpr hz')] with t hall ht
  have hu : ∀ᶠ x in 𝓝 t.2, ∀ i ∈ I, z ∈ s i →
      ∀ D, formula i t.1 D x = formula z t.1 D x := by
    refine (eventually_all_finset I).mpr fun i hi => ?_
    by_cases h : z ∈ s i
    · exact Eventually.mono (hall i hi h) fun _ ha _ => ha
    exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [hu, ht] with x h h'
  exact h _ h'.1 h'.2

/-- Conclusion when formulas coincide for all parameters near z. -/
theorem agree_nbhd {X Z : Type} [TopologicalSpace X]
    {K : Set X} {z : X} {f g : ℝ → ℝ → X → Z}
    (h : ∀ᶠ x in 𝓝 z, ∀ R D, f R D x = g R D x) :
    Agrees K z f g :=
  (space (eventually_eventually_nhds.mpr h)).mono fun _ h =>
    h.mono fun _ h => h _

end Yamabe.Surgery.BlockGeometry

end

end OAI
