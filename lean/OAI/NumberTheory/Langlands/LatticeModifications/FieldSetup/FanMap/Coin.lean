module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Root
import OAI.NumberTheory.Langlands.GeoOne
import OAI.NumberTheory.Langlands.Plaque.Geo.Cartogram.Trim

/-!
# Observation set of a fan map and its mass
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap

open Set

open MGL Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  (s : S.FanMap) (l : S.Scope p)

/-- The lifted small plaque in unary actual labels. -/
def panel : Set (l.setting Unit).D := (· ()) ⁻¹' s.land

/-- Synthetic-label observation set, the coin spending on this plaque. -/
def coin :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.extend (s.panel l)

def mass : ℝ := (markMeasure S.n F).real s.land

lemma mass_nonneg : 0 ≤ s.mass := MeasureTheory.measureReal_nonneg

variable [HaveLocale]

lemma small_panel :
    letI := (l.setting Unit).action
    s.panel l ∈ (l.setting Unit).plaques.small := by
  let := l.action
  exact l.geometry_OK.one_small.mpr ((l.smallUnram_iff _).mpr (s.land_unram l)).1

lemma fixed_panel :
    letI := (l.setting Unit).action
    Plaques.Fixed (l.roster Unit).JBox (s.panel l) := by
  let := l.action
  let := (l.setting Unit).action
  intro j hj
  ext d
  exact Set.ext_iff.mp
    (((l.smallUnram_iff _).mpr (s.land_unram l)).2 _ ((l.roster Unit).mem_JBox.mp hj ())) (d ())

lemma coin_mass :
    letI := (l.setting Unit).action
    (l.setting Unit).plaques.μ (s.panel l) = s.mass := by
  let := l.action
  exact (l.geometry_OK.one_mass s.land).trans (l.geometry_OK.matches.μ s.land)

lemma large_panel :
    letI := (l.setting Unit).action
    s.panel l ∈ (l.setting Unit).plaques.large :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.sub (s.small_panel l)

lemma diagram_preimage_coin :
    letI := (l.setting Unit).action
    (l.setting Unit).plaques.diagram ⁻¹' s.coin l = s.panel l :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.diagram_preimage_extend (s.large_panel l)

lemma represents_coin : s.Represents l (s.coin l) :=
  Set.ext_iff.mp (s.diagram_preimage_coin l)

lemma clopen_coin : IsClopen (s.coin l) :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.clopen_extend (s.large_panel l)

omit [HaveLocale] in
lemma ext_coin {U}
    (hu : IsClopen U) (h : s.Represents l U) :
    U = s.coin l := by
  let := (l.setting Unit).action
  have e : (l.setting Unit).plaques.diagram ⁻¹' U = s.panel l := Set.ext h
  rw [← (l.setting Unit).plaques.extend_preimage_diagram hu,e]
  rfl

lemma fixed_coin : Plaques.Fixed (l.roster Unit).JBox (s.coin l) := by
  let := (l.setting Unit).action
  intro j hj
  apply s.ext_coin l ((s.clopen_coin l).preimage (continuous_const_smul _))
  intro d
  rw [mem_preimage, ← (l.setting Unit).plaques.diagram_smul, s.represents_coin l]
  exact Set.ext_iff.mp (s.fixed_panel l _ hj) d

lemma eq_coin_iff {U} (hu : IsClopen U) :
    U = s.coin l ↔ s.Represents l U := by
  refine ⟨?_, s.ext_coin l hu⟩
  rintro rfl
  exact s.represents_coin l

lemma coin_union_iff (a b : S.FanMap) :
    s.coin l = a.coin l ∪ b.coin l ↔ s.land = a.land ∪ b.land := by
  let := (l.setting Unit).action
  rw [eq_comm, s.eq_coin_iff l ((a.clopen_coin l).union (b.clopen_coin l))]
  constructor
  · intro h
    ext x
    exact (h (fun _ => x)).symm.trans
      (or_congr (a.represents_coin l (fun _ => x)) (b.represents_coin l (fun _ => x)))
  · intro h d
    rw [mem_union,a.represents_coin l,b.represents_coin l,h]
    rfl

lemma coin_subset_iff (a : S.FanMap) :
    s.coin l ⊆ a.coin l ↔ s.land ⊆ a.land := by
  simpa only [union_eq_right] using
    (eq_comm.trans ((a.coin_union_iff l s a).trans eq_comm))

lemma coin_disjoint_iff (a : S.FanMap) :
    Disjoint (s.coin l) (a.coin l) ↔ Disjoint s.land a.land := by
  let := (l.setting Unit).action
  rw [disjoint_left,disjoint_left]
  constructor
  · intro h x hs ha
    exact h ((s.represents_coin l (fun _ => x)).mpr hs)
      ((a.represents_coin l (fun _ => x)).mpr ha)
  · intro h x hs ha
    obtain ⟨d,hs,ha⟩ := (l.setting Unit).plaques.denseRange_diagram.exists_mem_open
      ((s.clopen_coin l).inter (a.clopen_coin l)).isOpen ⟨x,hs,ha⟩
    exact h ((s.represents_coin l d).mp hs) ((a.represents_coin l d).mp ha)

section
include l

lemma mass_union {a b : S.FanMap} (u : s.land = a.land ∪ b.land)
    (h : Disjoint a.land b.land) : s.mass = a.mass + b.mass := by
  let := (l.setting Unit).action
  rw [← coin_mass s l, ← coin_mass a l, ← coin_mass b l]
  have v : s.panel l = a.panel l ∪ b.panel l := by simp [panel,u]
  rw [v]
  exact (l.setting Unit).plaques.add (a.large_panel l) (b.large_panel l) (h.preimage _)

lemma sdiff (a : S.FanMap) : ∃ b : S.FanMap, b.Sub s ∧ b.land = s.land \ a.land := by
  let := l.action
  have c := (a.cart l).small_land l.geometry_OK l.unitK_co
  obtain ⟨b,i,e⟩ := (s.cart l).cut l.geometry_OK l.unitK_co c.toLarge.compl (by
    intro j hj; rw [preimage_compl,(a.cart l).fixed_land l.geometry_OK j hj])
  refine ⟨ofCart l b,i,?_⟩
  rw [← s.cart_land l, ← a.cart_land l, ← (ofCart l b).cart_land l]
  exact e

end

variable {s} {a : S.FanMap}

omit [HaveLocale] in
lemma slides_one : s.Slides a 1 ↔ s.Sub a := by
  simp [Slides,Sub,MapsTo,Set.subset_def]

omit [HaveLocale] in
lemma Slides.mul {b : S.FanMap} {g k} (h : s.Slides a g) (i : a.Slides b k) :
    s.Slides b (g*k) := by
  intro x hx
  dsimp
  rw [map_mul,mul_inv_rev,mul_smul]
  exact i (h hx)

include l

/-- Translate inside the larger plaque. Then one may e.g. take
`sdiff` to isolate the remainder. -/
lemma Slides.exists_sub {g} (h : s.Slides a g) :
    ∃ t : S.FanMap, t.Sub a ∧ s.Slides t g ∧ t.Slides s g⁻¹ ∧ t.mass = s.mass := by
  obtain ⟨t,b,c⟩ := s.exists_translate l g⁻¹
  rw [inv_inv] at c
  have i := b.mul h
  rw [inv_mul_cancel,slides_one] at i
  exact ⟨t,i,c,b,le_antisymm (b.le l) (c.le l)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap
