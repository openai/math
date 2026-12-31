module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Sandbar
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Controlling panel price and denominator

Global player such that over any compact set of requests, clocks
are compactly contained in the strict chamber and width output
has finite range.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Set Filter Topology

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg) (p : ℕ) (l : List Leg)

abbrev Request := (c.Panel → ℝ) × ℝ

structure Legit (d : Request c) : Prop where
  range : c.PitchRange p l d.1
  pos : 0 < d.2
  dim : c.totalDim = 0 → d.2 = 1

def chamber : Set c.Color :=
  {t | c.Strict l t ∧ c.Spread (Real.log p) t}

/-- Compact containment in the chamber. -/
def Enclosed (t : Set c.Color) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ chamber c p l ∧ t ⊆ K

structure Player where
  z : Request c → ℝ
  pos : ∀ d, 0 < z d
  color : Request c → c.Color
  plays {d} (h : Legit c p l d) : c.Played p l d.1 d.2 (z d) (color d)
  controls {K : Set (Request c)} (hc : IsCompact K)
    (hl : ∀ d ∈ K, Legit c p l d) :
    (z '' K).Finite ∧ Enclosed c p l (color '' K)

private lemma compact_choice
    {X J : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (U : J → Set X) (hu : ∀ j, IsOpen (U j)) (j₀ : J) :
    ∃ f : X → J, (∀ x ∈ ⋃ j, U j, x ∈ U (f x)) ∧
      ∀ K, IsCompact K → K ⊆ ⋃ j, U j → (f '' K).Finite := by
  classical
  obtain ⟨T,hT,e⟩ := TopologicalSpace.isOpen_iUnion_countable U hu
  obtain ⟨g,hg⟩ := (hT.insert j₀).exists_eq_range (insert_nonempty _ _)
  have hits (x) (hx : x ∈ ⋃ j, U j) : ∃ n, x ∈ U (g n) := by
    rw [← e] at hx
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hx
    obtain ⟨n,rfl⟩ : j ∈ range g := hg ▸ mem_insert_of_mem j₀ hj
    exact ⟨n,h⟩
  refine ⟨fun x => if h : x ∈ ⋃ j, U j then g (Nat.find (hits x h)) else j₀,
    fun x h => by simp only [dite_eq_left h]; exact Nat.find_spec (hits x h), ?_⟩
  intro K hc hsub
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (U ∘ g) (fun _ => hu _)
    (fun x hx => mem_iUnion.mpr (hits x (hsub hx)))
  refine ((finite_Iic (s.sup id)).image g).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  simp only [dite_eq_left (hsub hx)]
  obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_image_of_mem g ((Nat.find_min' _ h).trans (Finset.le_sup hn))

private structure Patch where
  U : Set (Request c)
  op : IsOpen U
  z : ℝ
  pos : 0 < z
  color : Request c → c.Color
  K : Set c.Color
  compact : IsCompact K
  inside : K ⊆ chamber c p l
  good : ∀ d ∈ U, Legit c p l d → color d ∈ K ∧ c.Played p l d.1 d.2 z (color d)

variable (pp : 0 < p) (two : ∀ i, c.onsetLeg i ≠ (c.onsetLeg i).rev)
include pp two

private lemma covers (d) (hd : Legit c p l d) :
    d ∈ ⋃ r : Patch c p l, r.U := by
  have op : IsOpen (chamber c p l) :=
    isOpen_iff_mem_nhds.mpr fun _ h => h.1.eventually.and h.2.eventually
  obtain ⟨z,t,h⟩ := hd.range.play pp hd.dim hd.pos
  obtain ⟨K,hK,ht,hsub⟩ := exists_compact_subset op (x := t) ⟨h.strict,h.spread⟩
  obtain ⟨f,he,hf,path⟩ := h.path two
  have nt : K ∈ 𝓝 (f d) := mem_interior_iff_mem_nhds.mp (he.symm ▸ ht)
  obtain ⟨U,hu,hou,hdu⟩ := mem_nhds_iff.mp (inter_mem (hf nt) path)
  exact mem_iUnion.mpr ⟨⟨U,hou,z,h.width,f,K,hK,hsub,
    fun x hx leg => ⟨(hu hx).1, (hu hx).2 leg.dim⟩⟩, hdu⟩

theorem player_exists : Nonempty (Player c p l) := by
  let j₀ : Patch c p l :=
    ⟨∅, isOpen_empty, 1, zero_lt_one, 0, ∅, isCompact_empty, empty_subset _, fun _ h => h.elim⟩
  obtain ⟨f,wins,compact⟩ := compact_choice Patch.U Patch.op j₀
  have play {d} (hd : Legit c p l d) :=
    (f d).good d (wins d (covers c p l pp two d hd)) hd
  refine ⟨⟨Patch.z ∘ f, fun d => (f d).pos, fun d => (f d).color d, fun h => (play h).2, ?_⟩⟩
  intro K hc hl
  have fin := compact K hc (fun d hd => covers c p l pp two d (hl d hd))
  rw [image_comp]
  refine ⟨fin.image _, _, fin.isCompact_biUnion (fun r _ => r.compact),
    iUnion₂_subset (fun r _ => r.inside), ?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact mem_iUnion₂.mpr ⟨_, mem_image_of_mem f hd, (play (hl d hd)).1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
