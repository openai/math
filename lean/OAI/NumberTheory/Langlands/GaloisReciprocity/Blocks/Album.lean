module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Component

public import OAI.NumberTheory.Langlands.LAG.CompactAPI

/-! Algebraic step of enlargement. Appending finite images at
the monodromy level. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

namespace Album
open LAG

variable {G Y : Type} [Group G] [Group Y] [Coord ℂ G] [Coord ℂ Y]
  [RegularGroup ℂ G] [RegularGroup ℂ Y] [Affine ℂ G]
variable (D : Subgroup (G × Y))

/-- Projection leaves the connected group unchanged; in fact
pairs in enlarged identity component exactly original identity
component paired with 1. -/
def Preserves : Prop :=
  Subtype.val '' (coreGroup D : Set D) = (coreGroup G : Set G) ×ˢ ({1} : Set Y)

variable {B : Type} [Group B] [Finite B]
  (i : B →* Pieces G) (e : B →* Y)

/-- Fibered description. -/
structure Fibered : Prop where
  onto : Function.Surjective i
  emb : Function.Injective e
  mem (g : G) (y : Y) : (g, y) ∈ D ↔ ∃ b, y = e b ∧ piece g = i b

variable {D i e} (h : Fibered D i e)
include h

omit [Coord ℂ Y] [RegularGroup ℂ Y] [Affine ℂ G] [Finite B] in
lemma Fibered.one (g : G) : (g, 1) ∈ D ↔ piece g = 1 := by
  rw [h.mem]
  refine ⟨?_, fun hg => ⟨1, by simp, by simpa⟩⟩
  rintro ⟨b, hb, hg⟩
  rw [hg, show b = 1 from h.emb (by simp [← hb]), map_one]

omit [Affine ℂ G] in
lemma Fibered.preserves : Preserves D := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have fin : (Set.range (fun x : D => x.val.2)).Finite := by
      refine (Set.finite_range e).subset ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨_, he, -⟩ := (h.mem ..).mp x.property
      exact ⟨_, he.symm⟩
    have hy : x.val.2 = 1 :=
      core_finite regular_subtype_val.snd fin (piece_id.mpr hx)
    exact ⟨piece_id.mp ((h.one _).mp (by rw [←hy]; exact x.property)), hy⟩
  · let j (g : coreGroup G) : D := ⟨(g.val, 1), (h.one _).mpr (piece_id.mpr g.property)⟩
    have rj : Regular ℂ j := regular_subtype_iff.mpr (regular_subtype_val.prodMk regular_const)
    have c : ZIrred ℂ (Set.univ : Set (coreGroup G)) :=
      zIrred_univ_subtype_iff.mpr GM.zIrred_idComp
    have d : j '' Set.univ ⊆ (coreGroup D : Set D) :=
      GM.subset_idComp (fun _ _ => trivial) (c.image rj) ⟨1, trivial, rfl⟩
    rintro ⟨g, y⟩ ⟨hg, (hy : y = 1)⟩
    subst y
    exact ⟨j ⟨g, hg⟩, d ⟨_, trivial, rfl⟩, rfl⟩

omit h

variable {Γ : Type} [Group Γ]
variable (r : Γ →* G) (p : Γ →* B)
variable (i e)

def append (r : Γ →* G) (s : Γ →* Y) : Subgroup (G × Y) :=
  zClosureGroup ℂ (r.prod s).range

omit [Affine ℂ G] [Finite B] in
lemma mem_append (x : Γ) :
    (r x, e (p x)) ∈ append r (e.comp p) :=
  le_zClosureGroup (S := (r.prod (e.comp p)).range) ⟨x, rfl⟩

omit [Affine ℂ G] in
private lemma anchor (hr : ZDense ℂ (Set.range r)) (g : G) (hg : piece g = 1) :
    (g, 1) ∈ append r (e.comp p) := by
  let S (b : B) := {g | (g, e b) ∈ append r (e.comp p)}
  have c (b) : ZClosed ℂ (S b) :=
    zClosed_zClosureGroup.preimage (regular_id.prodMk regular_const)
  have cover : (coreGroup G : Set G) ⊆ ⋃ b ∈ Set.univ, S b := by
    refine fun g _ => zClosure_minimal ?_ (zClosed_biUnion (Set.toFinite _) (fun b _ => c b))
      (hr.mem_zClosure g)
    rintro _ ⟨x, rfl⟩
    exact Set.mem_biUnion (Set.mem_univ (p x)) (mem_append ..)
  obtain ⟨b, -, hb⟩ := GM.zIrred_idComp.subset_of_biUnion
    (Set.toFinite _) (fun b _ => c b) cover
  simpa using (append r (e.comp p)).div_mem
    (hb (piece_id.mp hg))
    (hb ((coreGroup G).one_mem))

theorem fibered (hr : ZDense ℂ (Set.range r)) (hp : Function.Surjective p)
    (he : Function.Injective e) (comm : ∀ x, i (p x) = piece (r x)) :
    Fibered (append r (e.comp p)) i e where
  onto a := by
    obtain ⟨x, rfl⟩ := piece_surj hr a
    exact ⟨_, comm x⟩
  emb := he
  mem g y := by
    constructor
    · let S (b : B) : Set (G × Y) :=
        Prod.snd ⁻¹' {e b} ∩ Prod.fst ⁻¹' (piece ⁻¹' {i b})
      have c : ZClosed ℂ (⋃ b ∈ Set.univ, S b) :=
        zClosed_biUnion (Set.toFinite _) (fun _ _ =>
          (zClosed_singleton.preimage regular_snd).inter ((piece_closed _).preimage regular_fst))
      intro hx
      have : (g, y) ∈ ⋃ b ∈ Set.univ, S b := by
        refine zClosure_minimal (s := Set.range (r.prod (e.comp p))) ?_ c hx
        rintro _ ⟨x, rfl⟩
        exact Set.mem_biUnion (Set.mem_univ (p x)) ⟨rfl, (comm x).symm⟩
      rw [Set.mem_iUnion₂] at this
      obtain ⟨b, -, hb⟩ := this
      exact ⟨_, hb⟩
    · rintro ⟨b, rfl, hg⟩
      obtain ⟨x, rfl⟩ := hp b
      simpa using (append r (e.comp p)).mul_mem
        (anchor (e := e) (p := p) (r := r) hr (g / r x) (by simp [hg, comm]))
        (mem_append (x := x) ..)

end Album

namespace Album

open LAG

variable {G Y : Type} [Group G] [Group Y]
variable (D : Subgroup (G × Y))
variable {H : Subgroup G} (K : Subgroup H)

variable (H) in
/-- The analogue of G¹ in the enlarged group. -/
def crop : Subgroup (H × Y) := D.comap (H.subtype.prodMap (MonoidHom.id Y))

variable (H) in
abbrev front : crop D H →* H := (MonoidHom.fst ..).comp (crop D H).subtype

/-- Compact candidate in the enlarged group. -/
def film : Subgroup (crop D H) := K.comap (front D H)

def shrink : film D K →* K :=
  ((front D H).comp (film D K).subtype).codRestrict K (fun k => k.property)

def tail : film D K →* Y :=
  (MonoidHom.snd ..).comp ((crop D H).subtype.comp (film D K).subtype)

lemma entry (k : K) (y : Y) (h : (k.val.val, y) ∈ D) : (((k.val, y) : H × Y)) ∈ crop D H := h

def frame (k : K) (y : Y) (h : (k.val.val, y) ∈ D) : film D K :=
  ⟨⟨_, entry D K k y h⟩, k.property⟩

lemma in_mem (x : film D K) : ((shrink D K x).val.val, tail D K x) ∈ D :=
  x.val.property

variable [TopologicalSpace G] [TopologicalSpace Y]

variable (H) in
lemma front_ct : Continuous (front D H) :=
  continuous_subtype_val.fst

lemma shrink_ct : Continuous (shrink D K) :=
  ((front_ct ..).comp continuous_subtype_val).subtype_mk _

lemma tail_ct : Continuous (tail D K) :=
  (continuous_subtype_val.comp continuous_subtype_val).snd

lemma max (hm : MaximalCompact K) (hs : Function.Surjective (shrink D K))
    (hc : IsCompact (film D K : Set (crop D H))) :
    MaximalCompact (film D K) := by
  refine ⟨hc, fun L hl inc => ?_⟩
  have h : K ≤ L.map (front D H) := by
    intro k hk
    obtain ⟨x, hx⟩ := hs ⟨k, hk⟩
    exact ⟨_, inc x.property, congrArg Subtype.val hx⟩
  have hl : L.map (front D H) ≤ K :=
    hm.2 (hl.image (front_ct ..)) h
  intro x hx
  exact hl ⟨x, hx, rfl⟩

lemma compact (hk : IsCompact (K : Set H)) (hc : IsClosed (D : Set (G × Y)))
    (S : Set Y) (hs : IsCompact S) (bound : ∀ x, tail D K x ∈ S) :
    IsCompact (film D K : Set (crop D H)) := by
  have cp : IsClosed (crop D H : Set (H × Y)) :=
    hc.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have eq : (film D K : Set (crop D H)) = Subtype.val ⁻¹' ((K : Set H) ×ˢ S) := Set.ext (fun x =>
    ⟨fun hx => ⟨hx, bound ⟨x, hx⟩⟩, fun h => h.1⟩)
  rw [eq]
  exact cp.isClosedEmbedding_subtypeVal.isCompact_preimage (hk.prod hs)

/-- Compatibility and no change in the connected component. -/
structure Stills : Prop where
  max : MaximalCompact (film D K)
  onto : Function.Surjective (shrink D K)
  unchanged : Set.BijOn (shrink D K) (connectedComponent 1) (connectedComponent 1)
  still : Set.MapsTo (tail D K) (connectedComponent 1) {1}
  finite : Set.Finite (Set.range (tail D K))
  kernel : connectedComponent (1 : film D K) = (tail D K) ⁻¹' {1}

variable [Coord ℂ G] [RegularGroup ℂ G]
variable {B : Type} [Group B] {i : B →* Pieces G} {e : B →* Y}

abbrev prior : K →* Pieces G :=
  piece.comp (H.subtype.comp K.subtype)

variable {D}

omit [TopologicalSpace G] [TopologicalSpace Y] in
lemma Fibered.surj (h : Fibered D i e) : Function.Surjective (shrink D K) := by
  intro k
  obtain ⟨b, hb⟩ := h.onto (prior K k)
  exact ⟨frame D K k (e b) ((h.mem ..).mpr ⟨_, rfl, hb.symm⟩), rfl⟩

variable [T2Space Y]

lemma Fibered.extract [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (h : Fibered D i e) :
    ∃ f : film D K →* B, Continuous f ∧ ∀ x, tail D K x = e (f x) ∧
      prior K (shrink D K x) = i (f x) := by
  choose f he hi using (fun x => (h.mem ..).mp (in_mem D K x))
  let f' : film D K →* B := ⟨⟨f, h.emb (by rw [←he, map_one, map_one])⟩,
    fun x y => h.emb (by simp [←he])⟩
  refine ⟨f', ?_, fun x => ⟨he x, hi x⟩⟩
  apply (continuous_of_discreteTopology.isClosedEmbedding h.emb).isEmbedding.continuous_iff.mpr
  exact (tail_ct D K).congr he

omit [TopologicalSpace G] [TopologicalSpace Y] [Coord ℂ G] [RegularGroup ℂ G] [T2Space Y] in
lemma frame_ext (x x' : film D K)
    (h₁ : shrink D K x = shrink D K x')
    (h₂ : tail D K x = tail D K x') : x = x' :=
  Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val h₁) h₂))

lemma Fibered.stills [Finite B] [TopologicalSpace B] [DiscreteTopology B]
    (h : Fibered D i e) (hd : IsClosed (D : Set (G × Y)))
    (hk : MaximalCompact K)
    (hb : ∀ x, prior K x = 1 ↔ x ∈ connectedComponent (1 : K)) :
    Stills D K := by
  obtain ⟨f, cf, ef⟩ := h.extract K
  have bd : Set.range (tail D K) ⊆ Set.range e := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (ef x).1.symm⟩
  have fin := (Set.finite_range e).subset bd
  have mx := max D K hk (h.surj K)
    (compact D K hk.isCompact hd _ fin.isCompact (Set.mem_range_self ·))
  let j (x : connectedComponent (1 : K)) :=
    frame D K x.val 1 ((h.one _).mpr ((hb _).mpr x.property))
  have lift (x) : j x ∈ connectedComponent (1 : film D K) := by
    have cj : Continuous j :=
      (((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _).subtype_mk _
    have one : 1 ∈ Set.range j := ⟨⟨1, mem_connectedComponent⟩, rfl⟩
    have := Subtype.preconnectedSpace isPreconnected_connectedComponent (s := connectedComponent (1 : K))
    exact (isPreconnected_range cj).subset_connectedComponent one ⟨x, rfl⟩
  have still (x) (hx : x ∈ connectedComponent 1) : tail D K x = 1 := by
    have fx : f x = 1 := ((isClopen_discrete {1}).preimage cf).connectedComponent_subset (map_one f) hx
    rw [(ef x).1, fx, map_one]
  have low (x) (hx : tail D K x = 1) : shrink D K x ∈ connectedComponent 1 := by
    have fx : f x = 1 := h.emb (by rw [← (ef x).1, hx, map_one])
    exact (hb _).mp (by rw [(ef x).2, fx, map_one])
  refine ⟨mx, h.surj K, ⟨fun x hx => low x (still _ hx), ?_,
    fun x hx => ⟨j ⟨x, hx⟩, lift _, rfl⟩⟩, fun x => still x, fin,
    Set.ext fun x => ⟨still x, fun hx => ?_⟩⟩
  · intro x hx y hy h
    exact frame_ext K x y h (by rw [still x hx, still y hy])
  · exact (frame_ext K x (j ⟨_, low x hx⟩) rfl hx).symm ▸ lift _
