module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bank.Layout
public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Compact plaque compression on tiers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Topology.Langlands

open Plaque MGL Filter Set FieldSetup
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p)

local instance : MulAction l.Jᵐᵒᵖ (AutoSpace S.n F) := l.action

/-- An album of finitely many marked arch plaques at compact-open level.
We include even mask edges in the pictures. `Reads` ensures injectivity
of the frames even when including noise and the marking level. -/
structure Album where
  K : Subgroup l.J
  level : IsCO K
  cards : Finset l.geometry.Foot
  reads : ∀ a ∈ cards, a.Reads K

namespace Album
variable {l}

def pictures (x : Album l) : Set (AutoSpace S.n F) :=
  ⋃ a ∈ x.cards, l.geometry.shift a.base '' closure (a.mask : Set (Offset S.n F))

def tubes (x : Album l) : Set (AutoSpace S.n F) :=
  ⋃ a ∈ x.cards, a.tube x.K

private lemma compact_union {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
    [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
    [Group H] [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
    {G : Geo J D H} (ok : G.OK) (s : Finset G.Foot) :
    IsCompact (⋃ a ∈ s, G.shift a.base '' closure (a.mask : Set H)) := by
  apply s.finite_toSet.isCompact_biUnion
  intro a _
  exact a.mask.property.compact.image (ok.continuous_shift.comp
    (continuous_const.prodMk continuous_id))

variable (ok : l.geometry.OK)
include ok

lemma cover [LocallyCompactSpace l.J] [SecondCountableTopology l.J]
    [T2Space (AutoSpace S.n F)] [BorelSpace (AutoSpace S.n F)] (K : Subgroup l.J) (hK : IsCO K)
    {s : Set (AutoSpace S.n F)} (hs : IsCompact s) :
    ∃ x : Album l, x.K = K ∧ s ⊆ x.tubes := by
  classical
  choose m hm using fun d => ok.nhds_reads hK d univ_mem
  let card := fun d => (⟨d,m d⟩ : l.geometry.Foot)
  obtain ⟨t, _, h⟩ := hs.elim_nhds_subcover (fun d => (card d).tube K) (fun d _ => (hm d).2.2)
  refine ⟨⟨K,hK,t.image card,?_⟩, rfl, h.trans ?_⟩
  · intro a ha
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp ha
    exact (hm d).2.1
  · exact iUnion₂_subset fun d hd =>
      subset_iUnion₂ (s := fun a _ => a.tube K) _ (Finset.mem_image_of_mem card hd)

lemma compact (x : Album l) : IsCompact x.pictures := by
  exact compact_union ok x.cards

lemma compress (x : Album l) {d} (hd : d ∈ x.tubes) :
    ∃ (j : l.J) (_ : j ∈ x.K) (v : l.geometry.V),
      l.view d (1,j,v) ∈ x.pictures := by
  obtain ⟨a, ha, hd⟩ := mem_iUnion₂.mp hd
  rcases hd with ⟨⟨g,j,v⟩, ⟨hg,hj,_⟩,rfl⟩
  refine ⟨j⁻¹, x.K.inv_mem hj, v⁻¹, mem_iUnion₂.mpr ⟨a,ha,g,subset_closure hg,?_⟩⟩
  change _ = l.geometry.view _ _
  rw [ok.act, ← ok.as_shift]
  simp

end Album

structure Preserves (n : ℕ) (K : Subgroup l.J) : Prop where
  co : IsCO K
  bound {j} (hj : j ∈ K) {q : l.Quake} {s} (x : q.String s) :
    x.Bounded n → (q.shift j x).Bounded n
  anchor {j} (hj : j ∈ K) {q : l.Quake} {s} (x : q.String s) :
    x.Bounded n → x.Anchored ((n:ℝ)+1)⁻¹ n → (q.shift j x).Anchored ((n:ℝ)+1)⁻¹ n

variable {l} {y : ℕ → S.QuakeShape} {I : Type}

structure Reframe {v : Venue l y} {Z} (x x' : v.Pose Z) : Prop where
  slot (z : Z) : ∃ j w, x'.pair z = (x.pair z).window (1,j,w)
  offset : x'.offset = x.offset

/-- Every point in a tier is, up to the labelling action, already on
those finitely many compact plaques, in a fixed tier (possibly larger).
No limit in `i`. -/
def Postcards (l : S.Scope p) :=
  ∀ n : ℕ, ∃ (x : Album l) (m : ℕ), IsCompact x.pictures ∧
    ∀ {I : Type} {y} (b : Bank) (r : Station I l y) (A : Badges) (i : I) (u : r.poses A i),
      ⟨i,u⟩ ∈ b.tier r A n → ∃ u' : r.poses A i,
        Reframe u u' ∧ (∀ z, (u'.pair z).label ∈ x.pictures) ∧
        ⟨i,u'⟩ ∈ b.tier r A m

private lemma side_imp (b : Bank) (z) {f g : Bool → Prop} (h : b.sideCount z f)
    (step : ∀ i, f i → g i) : b.sideCount z g := by
  cases b with
  | facing => exact step _ h
  | joint => obtain ⟨i,hi⟩ := h; exact ⟨i, step i hi⟩
  | double => exact fun i => step i (h i)

theorem postcards [LocallyCompactSpace l.J] [SecondCountableTopology l.J]
    [T2Space (AutoSpace S.n F)] [BorelSpace (AutoSpace S.n F)]
    (ok : l.geometry.OK) (h : ∀ n, ∃ K, Preserves l n K) :
    Postcards l := by
  intro n
  obtain ⟨K, p⟩ := h n
  obtain ⟨x, rfl, ht⟩ := Album.cover ok K p.co (S.levels.isCompact n)
  obtain ⟨N,hN⟩ := S.levels.exists_superset_of_isCompact (x.compact ok)
  refine ⟨x, max n N, x.compact ok, ?_⟩
  intro I y b r A i u hu
  have t : u.Tier n := hu.1.tier
  choose j hj w hw using fun z => x.compress ok (ht (t z).label)
  let u' : r.poses A i := ⟨fun z => (u.pair z).window (1,j z,w z), u.offset⟩
  refine ⟨u', ⟨fun z => ⟨j z,w z,rfl⟩,rfl⟩, hw, ⟨?_,hu.1.inside⟩, ?_⟩
  · intro z
    refine ⟨S.levels.subset (le_max_right _ _) (hN (hw z)), fun s => ?_⟩
    exact (p.bound (x.K.inv_mem (hj z)) _ ((t z).bound s)).weaken
      (by exact_mod_cast le_max_left n N)
  · intro z
    refine side_imp _ _ (hu.2 z) (fun s hs => ?_)
    exact (p.anchor (x.K.inv_mem (hj z)) _ ((t z).bound s) hs).mono
      (by gcongr; exact le_max_left _ _) (le_max_left _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
