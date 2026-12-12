import OAI.Topology.PlotCovers

/-!
A group-valued cocycle on the pieces of a convex cell determines transport between arbitrary
points of the cell.
-/

namespace OAI

noncomputable section

namespace Topology.AffinePlot
open Set Filter _root_.Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E}

/-- A finite selection of pieces covering a set. -/
structure Mesh (s : Set E) where
  pieces : Set (Piece s)
  finite : pieces.Finite
  obtain_mem (x : s) : ∃ p ∈ pieces, x.val ∈ p.v

omit [FiniteDimensional ℝ E] in
lemma exists_mesh (hs : Cell s) {g : Piece s → Prop} (h : ∀ᶠ p in cover s, g p) :
    ∃ m : Mesh s, ∀ p ∈ m.pieces, g p := by
  obtain ⟨a, ha, hg, hu⟩ := cover_finite hs h
  refine ⟨⟨a, ha, fun x => ?_⟩, hg⟩
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp (hu.ge x.prop)
  exact ⟨p, hp, hx⟩

namespace Mesh
variable (m : Mesh s)

def star (x : s) : Set s :=
  {y | ∀ p ∈ m.pieces, y.val ∈ p.v → x.val ∈ p.v}

omit [FiniteDimensional ℝ E] in
lemma star_self (x : s) : x ∈ m.star x := fun _ _ h => h

omit [FiniteDimensional ℝ E] in
lemma isOpen_star (x : s) : IsOpen (m.star x) := by
  let a := {p | p ∈ m.pieces ∧ x.val ∉ p.v}
  have ha : a.Finite := m.finite.subset (fun _ h => h.1)
  have e : m.star x = ⋂ p ∈ ha.toFinset, ((Subtype.val : s → E) ⁻¹' p.vᶜ) := by
    ext y
    simp only [star, mem_ofPred_eq, mem_iInter, Finite.mem_toFinset, mem_preimage, mem_compl_iff]
    constructor
    · exact fun h p hp hy => hp.2 (h p hp.1 hy)
    · exact fun h p hp hy => by_contra fun hn => h p ⟨hp, hn⟩ hy
  rw [e]
  exact isOpen_biInter_finset fun p _ =>
    p.cell.compact.isClosed.isOpen_compl.preimage continuous_subtype_val

end Mesh

omit [FiniteDimensional ℝ E] in
lemma propagate (hs : Cell s) (R : s → s → Prop)
    (comp : ∀ x y z, R x y → R y z → R x z)
    (holds : ∀ᶠ p in cover s, ∀ x y, R (p.i x) (p.i y)) :
    ∀ x y, R x y := by
  obtain ⟨m, hm⟩ := exists_mesh hs holds
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs.convex.isPreconnected
  refine PreconnectedSpace.induction₂' R (fun x => ?_) ⟨comp⟩
  filter_upwards [(m.isOpen_star x).mem_nhds (m.star_self x)] with y hxy
  obtain ⟨p, hp, hy⟩ := m.obtain_mem y
  have hx := hxy p hp hy
  exact ⟨hm p hp ⟨_, hx⟩ ⟨_, hy⟩, hm p hp ⟨_, hy⟩ ⟨_, hx⟩⟩

namespace LocalCocycle

variable {G : Type*} [Group G]

def FlatOn {X : Type*} (w : X → X → G) (p : Set X) :=
  ∀ x ∈ p, ∀ y ∈ p, ∀ z ∈ p, w x y * w y z = w x z

lemma FlatOn.self {X : Type*} {w : X → X → G} {p : Set X}
    (flat : FlatOn w p) (x) (hx : x ∈ p) : w x x = 1 :=
  mul_left_cancel ((flat x hx x hx x hx).trans (mul_one _).symm)

section OpenCover

variable {X : Type*} [TopologicalSpace X]
  (w : X → X → G)

/-- w restricts locally to a 1-cocycle. -/
def Local := ∀ x : X, ∃ u : Set X, IsOpen u ∧ x ∈ u ∧ FlatOn w u

variable {Y : Type*} [TopologicalSpace Y]

/-- A function h admits a primitive of w pulled along h. -/
def HasPrimitive (h : Y → X) :=
  ∃ f : Y → G, ∀ x, ∀ᶠ y in 𝓝 x, f x * w (h x) (h y) = f y

def shareNeighborhood (x y : X) :=
  ∃ u : Set X, IsOpen u ∧ x ∈ u ∧ y ∈ u ∧ FlatOn w u

lemma open_shareNeighborhood : IsOpen {p : X × X | shareNeighborhood w p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x, y⟩ ⟨u, op, hx, hy, flat⟩
  exact mem_of_superset ((op.prod op).mem_nhds (show (x, y) ∈ u ×ˢ u from ⟨hx, hy⟩))
    fun _ h => ⟨u, op, h.1, h.2, flat⟩

lemma transfer {h k : Y → X} (ch : Continuous h) (ck : Continuous k)
    (step : ∀ x : Y, shareNeighborhood w (h x) (k x))
    (p : HasPrimitive w h) :
    HasPrimitive w k := by
  obtain ⟨f, hf⟩ := p
  refine ⟨fun x => f x * w (h x) (k x), fun x => ?_⟩
  obtain ⟨u, op, hx, kx, flat⟩ := step x
  filter_upwards [hf x,
    (ch.continuousAt (x := x)).preimage_mem_nhds (op.mem_nhds hx),
    (ck.continuousAt (x := x)).preimage_mem_nhds (op.mem_nhds kx)] with y e hy ky
  rw [mul_assoc, flat _ hx _ kx _ ky, ← flat _ hx _ hy _ ky, ← mul_assoc, e]

lemma through [CompactSpace Y] {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (good : Local w) {h : T → Y → X} (cont : Continuous (Function.uncurry h)) :
    ∀ a b : T, HasPrimitive w (h a) → HasPrimitive w (h b) := by
  have fiber (a : T) : Continuous (h a) :=
    cont.comp (continuous_const.prodMk continuous_id)
  refine PreconnectedSpace.induction₂' _ (fun a => ?_) ⟨fun _ _ _ ab bc p => bc (ab p)⟩
  have op : IsOpen {p : T × Y | shareNeighborhood w (h a p.2) (h p.1 p.2)} :=
    (open_shareNeighborhood w).preimage (((fiber a).comp continuous_snd).prodMk cont)
  obtain ⟨u, v, ou, _, ha, hv, step⟩ := generalized_tube_lemma
    (isCompact_singleton (x := a)) isCompact_univ op (by
      rintro ⟨t, y⟩ ⟨(ht : t = a), _⟩
      subst t
      obtain ⟨p, po, hy, pf⟩ := good (h a y)
      exact ⟨p, po, hy, hy, pf⟩)
  filter_upwards [ou.mem_nhds (ha rfl)] with b hb
  have near (y) : shareNeighborhood w (h a y) (h b y) :=
    step (show (b, y) ∈ u ×ˢ v from ⟨hb, hv (mem_univ _)⟩)
  refine ⟨transfer w (fiber a) (fiber b) near, transfer w (fiber b) (fiber a) (fun y => ?_)⟩
  obtain ⟨p, o, l, r, f⟩ := near y
  exact ⟨p, o, r, l, f⟩

end OpenCover

omit [FiniteDimensional ℝ E] in
lemma primitive (hs : Cell s) (w : s → s → G)
    (good : Local w) : HasPrimitive w id := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs.compact
  let a : s := ⟨_, hs.nonempty.choose_spec⟩
  let h (t : unitInterval) (x : s) : s :=
    ⟨_, hs.convex.mapsTo_lineMap a.prop x.prop t.prop⟩
  have c : Continuous (Function.uncurry h) :=
    (continuous_const.lineMap (continuous_subtype_val.comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have lift := through w good c 0 1
  have ha : h 0 = fun _ => a :=
    funext fun _ => Subtype.ext (AffineMap.lineMap_apply_zero ..)
  have hb : h 1 = id :=
    funext fun _ => Subtype.ext (AffineMap.lineMap_apply_one ..)
  rw [ha, hb] at lift
  obtain ⟨u, _, au, flat⟩ := good a
  exact lift ⟨fun _ => 1, fun _ => Eventually.of_forall fun _ =>
    (one_mul _).trans (flat.self _ au)⟩

abbrev region (p : Piece s) : Set s := {x | x.val ∈ p.v}

variable (w : s → s → G)

section Extend
variable {m : Mesh s} (good : ∀ p ∈ m.pieces, FlatOn w (region p))

/-- The extension to a star, via the center. -/
def localRatio (c x y : s) := (w c x)⁻¹ * w c y

include good

omit [FiniteDimensional ℝ E] in
lemma localRatio_consistent {c d x y : s} (cx : x ∈ m.star c) (cy : y ∈ m.star c)
    (dx : x ∈ m.star d) (dy : y ∈ m.star d) :
    localRatio w c x y = localRatio w d x y := by
  obtain ⟨p, hp, hx⟩ := m.obtain_mem x
  obtain ⟨q, hq, hy⟩ := m.obtain_mem y
  rw [localRatio,
    ← good p hp c (cx p hp hx) d (dx p hp hx) x hx,
    ← good q hq c (cy q hq hy) d (dy q hq hy) y hy,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rfl

omit [FiniteDimensional ℝ E] in
lemma primitive_germ (hs : Cell s) : HasPrimitive w id := by
  classical
  let u (x y : s) : G := if h : ∃ c, x ∈ m.star c ∧ y ∈ m.star c
    then localRatio w h.choose x y else 1
  have val {c x y} (hx : x ∈ m.star c) (hy : y ∈ m.star c) :
      u x y = localRatio w c x y := by
    have h := Exists.intro c (p := fun d => x ∈ m.star d ∧ y ∈ m.star d) ⟨hx, hy⟩
    exact (dite_eq_left h).trans (localRatio_consistent w good h.choose_spec.1 h.choose_spec.2 hx
        hy)
  have local_u : Local u := by
    intro c
    refine ⟨m.star c, m.isOpen_star c, m.star_self c, fun x hx y hy z hz => ?_⟩
    rw [val hx hy, val hy hz, val hx hz, localRatio, localRatio, mul_assoc, mul_inv_cancel_left]
    rfl
  obtain ⟨f, hf⟩ := primitive hs u local_u
  refine ⟨f, fun x => ?_⟩
  filter_upwards [hf x, (m.isOpen_star x).mem_nhds (m.star_self x)] with y e hy
  obtain ⟨p, hp, hx⟩ := m.obtain_mem x
  simpa only [id_eq, val (m.star_self x) hy, localRatio, (good p hp).self x hx, inv_one,
      one_mul] using e

end Extend

structure Transport where
  atPair : s → s → G
  comp (x y z) : atPair x y * atPair y z = atPair x z
  agree (p : Piece s) (good : FlatOn w (region p)) (x y : p.v) :
    atPair (p.i x) (p.i y) = w (p.i x) (p.i y)

omit [FiniteDimensional ℝ E] in
lemma transport_of_germ (h : HasPrimitive w id) : Nonempty (Transport w) := by
  obtain ⟨f, hf⟩ := h
  let u (x y : s) := (f x)⁻¹ * f y
  have comp (x y z) : u x y * u y z = u x z := by
    dsimp only [u]; rw [mul_assoc, mul_inv_cancel_left]
  refine ⟨u, comp, ?_⟩
  intro p good
  have : PreconnectedSpace p.v :=
    isPreconnected_iff_preconnectedSpace.mp p.cell.convex.isPreconnected
  refine PreconnectedSpace.induction₂' _ (fun x => ?_) ⟨fun x y z a b => ?_⟩
  · have c : Continuous p.i := continuous_inclusion p.sub
    filter_upwards [(c.continuousAt (x := x)).eventually (hf (p.i x))] with y e
    have xy : u (p.i x) (p.i y) = w (p.i x) (p.i y) := by
      dsimp only [u]
      rw [← e, inv_mul_cancel_left]
      rfl
    refine ⟨xy, mul_left_cancel (a := u (p.i x) (p.i y)) ?_⟩
    rw [comp, xy, good (p.i x) x.prop (p.i y) y.prop (p.i x) x.prop,
      good.self (p.i x) x.prop]
    exact inv_mul_cancel _
  · rw [← comp _ (p.i y), a, b]
    exact good _ x.prop _ y.prop _ z.prop

omit [FiniteDimensional ℝ E] in
lemma exists_transport (hs : Cell s) (h : ∀ᶠ p in cover s, FlatOn w (region p)) :
    Nonempty (Transport w) :=
  let ⟨_, hm⟩ := exists_mesh hs h
  transport_of_germ w (primitive_germ w hm hs)

end LocalCocycle

end Topology.AffinePlot

end

end OAI
