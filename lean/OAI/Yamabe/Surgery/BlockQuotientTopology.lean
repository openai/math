module

public import OAI.Yamabe.Manifolds.AtlasLocalHomeomorphism
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.Thickening

namespace OAI

/-!
# Gluing with closed domain

We construct a manifold as a quotient of a *closed* subset K of a manifold by
identifications along finitely many closed faces. The local criterion that the topology
and smooth structure are as expected is the existence of a "star" at each
point: i.e., on an abstract common parameter space, a finite family of petals
covering a full neighborhood after restricting each to K. Identification maps
are required as ambient germs along entire faces; they match petal germs.

Although only K is quotiented, we need the quotient map itself defined on the
whole ambient space and étale at points of K, intertwining identification germs. Such an
extension exists; we derive its properties, then construct it.
-/

@[expose] public section
noncomputable section

open Set Filter Topology TopologicalSpace Yamabe.Manifolds

namespace Yamabe.Surgery

structure StarGlue (Z : Type) [TopologicalSpace Z] where
  K : Set Z
  closedK : IsClosed K
  Label : Type
  [finite_label : Finite Label]
  d : Label → Set Z
  sub : ∀ l, d l ⊆ K
  closed : ∀ l, IsClosed (d l)
  f : Label → Z → Z
  reverse : ∀ {l x}, x ∈ d l → ∃ k, f l x ∈ d k ∧ f k (f l x) = x

namespace StarGlue

attribute [instance] finite_label

variable {Z : Type} [TopologicalSpace Z] (G : StarGlue Z)

def Edge (x y : Z) : Prop := ∃ l, x ∈ G.d l ∧ G.f l x = y

abbrev Rel := Relation.ReflTransGen G.Edge

theorem rel_symm {x y} (h : G.Rel x y) : G.Rel y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    rcases h with ⟨l, hl, rfl⟩
    exact ih.head (G.reverse hl)

def setoid : Setoid G.K where
  r x y := G.Rel x y
  iseqv := ⟨fun _ => .refl, fun h => G.rel_symm h, fun h h' => h.trans h'⟩

abbrev M := Quotient G.setoid

def proj : G.K → G.M := Quotient.mk _

theorem proj_eq_iff {x y} : G.proj x = G.proj y ↔ G.Rel x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Local certificate for the quotient. -/
structure Star where
  U : Type
  [top : TopologicalSpace U]
  t : U
  I : Type
  [finite : Finite I]
  h : I → U → Z
  lh : ∀ i, LocalHomeomorphismAt (h i) t
  mem : ∀ i, h i t ∈ G.K
  injective : Function.Injective (fun i => h i t)
  step : ∀ i l, h i t ∈ G.d l → ∃ j, G.f l ∘ h i =ᶠ[𝓝 t] h j
  cover : ∀ᶠ u in 𝓝 t, ∃ i, h i u ∈ G.K
  unique : ∀ᶠ u in 𝓝 t, ∀ i j, h i u ∈ G.K → h j u ∈ G.K → G.Rel (h i u) (h j u)

attribute [instance] Star.top Star.finite

/-- Existence of local certificates everywhere. -/
def Full : Prop := ∀ x ∈ G.K, ∃ (s : G.Star) (i : s.I), x = s.h i s.t

variable {G}

/-- Desired quotient extension property: the fiber over a petal projection
consists precisely of all petals in K at that same parameter. -/
structure QuotientConditions (q : Z → G.M) : Prop where
  full : G.Full
  fiber (s : G.Star) :
    ∀ᶠ u in 𝓝 s.t, ∀ i (y : G.K), G.proj y = q (s.h i u) ↔ ∃ j, s.h j u = y

namespace Star
variable (s : G.Star)

theorem center_rel (i j : s.I) : G.Rel (s.h i s.t) (s.h j s.t) :=
  s.unique.self_of_nhds i j (s.mem i) (s.mem j)

/-- Transfer of predicates along all petals, by checking the gluing generators only.
In particular applies to the predicate that y is reached from x by a word in the
generators, with steps allowed in given open neighborhoods of the faces. -/
theorem transfer (p : Z → Z → Prop)
    (trans : ∀ ⦃x y z⦄, p x y → p y z → p x z)
    (refl : ∀ x ∈ G.K, ∀ᶠ z in 𝓝 x, p z z)
    (edge : ∀ l, ∀ x ∈ G.d l, ∀ᶠ z in 𝓝 x, p z (G.f l z)) :
    ∀ᶠ u in 𝓝 s.t, ∀ i j, p (s.h i u) (s.h j u) := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have mid {y} (hy : G.Rel (s.h i s.t) y) :
      ∃ k, s.h k s.t = y ∧ ∀ᶠ u in 𝓝 s.t, p (s.h i u) (s.h k u) := by
    induction hy with
    | refl => exact ⟨i, rfl, (s.lh i).continuousAt.eventually (refl _ (s.mem i))⟩
    | tail _ h ih =>
      rcases ih with ⟨k, rfl, hk⟩
      rcases h with ⟨l, hl, rfl⟩
      obtain ⟨k', hk'⟩ := s.step k l hl
      refine ⟨k', hk'.self_of_nhds.symm, ?_⟩
      filter_upwards [hk, hk', (s.lh k).continuousAt.eventually (edge l _ hl)] with u huk he hp
      rw [← he]
      exact trans huk hp
  obtain ⟨k, hk, he⟩ := mid (s.center_rel i j)
  rwa [s.injective hk] at he

end Star

theorem quotient (G : StarGlue Z) : IsQuotientMap G.proj := isQuotientMap_quotient_mk'

namespace QuotientConditions
variable {q : Z → G.M} (g : QuotientConditions q)
include g

theorem eq_proj {x} (hx : x ∈ G.K) : q x = G.proj ⟨x, hx⟩ := by
  obtain ⟨s, i, rfl⟩ := g.full x hx
  exact ((g.fiber s |>.self_of_nhds i _).2 ⟨i, rfl⟩).symm

theorem eq_iff {x y} (hx : x ∈ G.K) (hy : y ∈ G.K) : q x = q y ↔ G.Rel x y := by
  rw [g.eq_proj hx, g.eq_proj hy]
  exact G.proj_eq_iff

theorem surjective (m : G.M) : ∃ x ∈ G.K, q x = m := by
  obtain ⟨x, rfl⟩ := G.quotient.surjective m
  exact ⟨_, x.property, g.eq_proj x.property⟩

theorem developedSector (s : G.Star) (i j) :
    q ∘ s.h i =ᶠ[𝓝 s.t] q ∘ s.h j := by
  filter_upwards [g.fiber s] with u hu
  obtain ⟨x, hx⟩ := G.quotient.surjective (q (s.h i u))
  exact hx.symm.trans ((hu j x).2 ((hu i x).1 hx))

theorem center_fiber (s : G.Star) (i) {y} (hy : y ∈ G.K) :
    q y = q (s.h i s.t) ↔ ∃ j, s.h j s.t = y := by
  rw [g.eq_proj hy]
  exact (g.fiber s).self_of_nhds i _

/-- Each generator is a local deck transformation for q around its entire face. -/
theorem step {l x} (hx : x ∈ G.d l) : q ∘ G.f l =ᶠ[𝓝 x] q := by
  obtain ⟨s, i, rfl⟩ := g.full x (G.sub l hx)
  obtain ⟨j, hj⟩ := s.step i l hx
  exact (s.lh i).eventually_iff.mpr ((hj.fun_comp q).trans (g.developedSector s j i))

/-- Transfer of predicates (e.g. "pushforwards of the candidate tensor at x and y are
equal") from pairs glued by a single face identification to all pairs on K projecting
to the same point. If we check on entire neighborhoods of each face, we obtain the
result on entire neighborhoods (in the x-variable) too. -/
theorem transfer (p : Z → Z → Prop)
    (trans : ∀ ⦃x y z⦄, p x y → p y z → p x z)
    (refl : ∀ x ∈ G.K, ∀ᶠ z in 𝓝 x, p z z)
    (edge : ∀ l, ∀ x ∈ G.d l, ∀ᶠ z in 𝓝 x, p z (G.f l z))
    {x} (hx : x ∈ G.K) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ G.K, q z = q y → p z y ∧ p y z := by
  obtain ⟨s, i, rfl⟩ := g.full x hx
  apply (s.lh i).eventually_iff.mpr
  filter_upwards [g.fiber s, s.transfer p trans refl edge] with u hu hp
  intro y hy he
  obtain ⟨j, hj⟩ := (hu i ⟨y, hy⟩).1 (he.trans (g.eq_proj hy)).symm
  change s.h j u = y at hj
  rw [← hj]
  exact ⟨hp i j, hp j i⟩

variable [T2Space Z]

private theorem compare (s t : G.Star) (P : s.U → t.U → Prop) (i j)
    (h : ∀ a b, s.h a s.t = t.h b t.t →
      ∀ᶠ uv in 𝓝 s.t ×ˢ 𝓝 t.t, s.h a uv.1 = t.h b uv.2 → P uv.1 uv.2) :
    ∀ᶠ uv in 𝓝 s.t ×ˢ 𝓝 t.t, q (s.h i uv.1) = q (t.h j uv.2) → P uv.1 uv.2 := by
  have : ∀ᶠ uv in 𝓝 s.t ×ˢ 𝓝 t.t, ∀ a b, s.h a uv.1 = t.h b uv.2 → P uv.1 uv.2 := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases he : s.h a s.t = t.h b t.t
    · exact h a b he
    have ht := ((s.lh a).continuousAt.tendsto.comp (tendsto_fst (g := 𝓝 t.t))).prodMk_nhds
      ((t.lh b).continuousAt.tendsto.comp tendsto_snd)
    exact (ht.eventually ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem he)).mono
      fun _ hn he => (hn he).elim
  filter_upwards [this, tendsto_fst.eventually (g.fiber s), tendsto_snd.eventually (g.fiber t)]
    with uv huv hu hv he
  obtain ⟨x, hx⟩ := G.quotient.surjective (q (s.h i uv.1))
  obtain ⟨a, ha⟩ := (hu i x).1 hx
  obtain ⟨b, hb⟩ := (hv j x).1 (hx.trans he)
  exact huv a b (ha.trans hb.symm)

/-- A star gives a local parametrization of the quotient, i.e., a local homeomorphism. -/
theorem chart (s : G.Star) (i) : LocalHomeomorphismAt (q ∘ s.h i) s.t := by
  obtain ⟨W, hW, hW'⟩ := mem_prod_self_iff.1 (g.compare s s Eq i i (by
    intro a b he
    obtain rfl := s.injective he
    obtain ⟨e, he, eq⟩ := s.lh a
    rw [eq]
    filter_upwards [tendsto_fst.eventually (e.open_source.eventually_mem he),
      tendsto_snd.eventually (e.open_source.eventually_mem he)] with uv hu hv
    exact e.injOn hu hv))
  have he : ∀ᶠ u in 𝓝 s.t, ∀ a, LocalHomeomorphismAt (s.h a) u := eventually_all.2 fun a => (s.lh a).eventually
  obtain ⟨V, hV, hVo, ht⟩ := mem_nhds_iff.1 (inter_mem hW (he.and (g.fiber s)))
  apply LocalHomeomorphismAt.iff_isOpenEmbedding_restrict.mpr
  refine ⟨V, hVo.mem_nhds ht,
    .of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · rw [continuous_iff_isClosed]
    intro C hC
    have hc := G.closedK.isClosedMap_subtype_val _ (hC.preimage G.quotient.continuous)
    have eq : V.domRestrict (q ∘ s.h i) ⁻¹' C =
        ⋃ a, V.domRestrict (s.h a) ⁻¹' (Subtype.val '' (G.proj ⁻¹' C)) := by
      ext x
      have hf := (hV x.2).2.2 i
      rw [mem_iUnion]
      change q (s.h i x) ∈ C ↔ _
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := G.quotient.surjective (q (s.h i x))
        obtain ⟨a, ha⟩ := (hf y).1 hy
        exact ⟨a, y, show G.proj y ∈ C from hy.symm ▸ hx, ha.symm⟩
      · rintro ⟨a, y, hy, ha⟩
        rw [← (hf y).2 ⟨a, ha.symm⟩]
        exact hy
    rw [eq]
    exact isClosed_iUnion_of_finite fun a =>
      hc.preimage (continuousOn_iff_continuous_domRestrict.mp <|
        continuousOn_of_forall_continuousAt fun _ hx => ((hV hx).2.1 a).continuousAt.tendsto)
  · intro x y h
    exact Subtype.ext (@hW' (x, y) ⟨(hV x.2).1, (hV y.2).1⟩ h)
  · intro S hS
    change IsOpen (G.proj ⁻¹' (V.domRestrict (q ∘ s.h i) '' S))
    have eq : G.proj ⁻¹' (V.domRestrict (q ∘ s.h i) '' S) =
        Subtype.val ⁻¹' (⋃ a, s.h a '' (Subtype.val '' S)) := by
      ext y
      rw [mem_preimage, mem_preimage, mem_iUnion]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨a, ha⟩ := ((hV x.2).2.2 i y).1 h.symm
        exact ⟨a, _, ⟨x, hx, rfl⟩, ha⟩
      · rintro ⟨a, z, ⟨x, hx, rfl⟩, ha⟩
        exact ⟨x, hx, (((hV x.2).2.2 i y).2 ⟨a, ha⟩).symm⟩
    rw [eq]
    refine isOpen_induced (isOpen_iUnion fun a =>
      LocalHomeomorphismAt.isOpen_image (hVo.isOpenMap_subtype_val _ hS) ?_)
    rintro _ ⟨x, _, rfl⟩
    exact (hV x.2).2.1 a

theorem lh {x} (hx : x ∈ G.K) : LocalHomeomorphismAt q x := by
  obtain ⟨s, i, rfl⟩ := g.full x hx
  exact (g.chart s i).of_comp_right (s.lh i)

theorem t2 : T2Space G.M := by
  rw [t2Space_iff_nhds]
  intro m n h
  obtain ⟨x, hx, rfl⟩ := g.surjective m
  obtain ⟨y, hy, rfl⟩ := g.surjective n
  obtain ⟨s, i, rfl⟩ := g.full x hx
  obtain ⟨t, j, rfl⟩ := g.full y hy
  obtain ⟨V, hV, W, hW, hne⟩ := mem_prod_iff.1 (g.compare s t (fun _ _ => False) i j (by
    intro a b he
    exact False.elim <| h <| (g.developedSector s i a).self_of_nhds.trans <|
      (congrArg q he).trans (g.developedSector t b j).self_of_nhds))
  refine ⟨(q ∘ s.h i) '' V, (g.chart s i).map_nhds_eq.ge (image_mem_map hV),
    (q ∘ t.h j) '' W, (g.chart t j).map_nhds_eq.ge (image_mem_map hW), disjoint_left.2 ?_⟩
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  exact @hne (u, v) ⟨hu, hv⟩ he.symm

theorem second [SecondCountableTopology Z] : SecondCountableTopology G.M := by
  let V := {x | LocalHomeomorphismAt q x}
  have hv : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hx => LocalHomeomorphismAt.eventually hx
  have hf : IsLocalHomeomorph (V.domRestrict q) :=
    fun x => LocalHomeomorphismAt.comp (f := Subtype.val) x.2 (hv.isOpenEmbedding_subtypeVal.isLocalHomeomorph x)
  have hs : Function.Surjective (V.domRestrict q) := by
    intro m
    obtain ⟨x, hx, rfl⟩ := g.surjective m
    exact ⟨⟨_, g.lh hx⟩, rfl⟩
  exact (show IsOpenQuotientMap _ from ⟨hs, hf.continuous, hf.isOpenMap⟩).secondCountableTopology

end QuotientConditions

theorem compact (G : StarGlue Z) (h : IsCompact G.K) : CompactSpace G.M := by
  let : CompactSpace G.K := isCompact_iff_compactSpace.mp h
  exact G.quotient.surjective.compactSpace G.quotient.continuous

/-! ### Stars with at most two petals -/

def Centers (G : StarGlue Z) (p : Z → Prop) : Prop :=
  ∃ s : G.Star, ∀ z, (∃ i, s.h i s.t = z) ↔ p z

theorem Centers.hasStar {p} (h : G.Centers p) {x} (hx : p x) :
    ∃ (s : G.Star) (i : s.I), x = s.h i s.t := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨i, rfl⟩ := (hs x).2 hx
  exact ⟨s, i, rfl⟩

theorem QuotientConditions.eq_centers {q : Z → G.M} (g : QuotientConditions q) {p} (h : G.Centers p)
    {x y} (hx : p x) (hy : y ∈ G.K) : q x = q y ↔ p y := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨i, rfl⟩ := (hs x).2 hx
  exact eq_comm.trans ((g.center_fiber s i hy).trans (hs y))

theorem Centers.singleton {x} (hx : x ∈ interior G.K) (hn : ∀ l, x ∉ G.d l) :
    G.Centers (x = ·) := by
  let s : G.Star := {
    U := Z
    t := x
    I := Unit
    h := fun _ => id
    lh := fun _ => (Homeomorph.refl _).isLocalHomeomorph _
    mem := fun _ => interior_subset hx
    injective := fun _ _ _ => Subsingleton.elim _ _
    step := fun _ l h => (hn l h).elim
    cover := (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx)).mono fun _ hz => ⟨(), hz⟩
    unique := Eventually.of_forall fun _ _ _ _ _ => .refl
  }
  exact ⟨s, fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩⟩

theorem Centers.pair {l k : G.Label} (hne : l ≠ k) {x}
    (hx : ∀ i, x ∈ G.d i ↔ i = l)
    (hy : ∀ i, G.f l x ∈ G.d i ↔ i = k)
    (lh : LocalHomeomorphismAt (G.f l) x)
    (left : ∀ᶠ z in 𝓝 x, G.f k (G.f l z) = z)
    (tile : ∀ᶠ z in 𝓝 x, (z ∈ G.K ∨ G.f l z ∈ G.K) ∧
      (z ∈ G.K → G.f l z ∈ G.K → z ∈ G.d l)) :
    G.Centers (fun z => x = z ∨ G.f l x = z) := by
  have ne : x ≠ G.f l x := by
    intro h
    apply hne
    apply (hy l).1
    rw [← h]
    exact (hx l).2 rfl
  let s : G.Star := {
    U := Z
    t := x
    I := Bool
    h := fun b => if b then G.f l else id
    lh := by
      rintro (_ | _)
      · exact (Homeomorph.refl _).isLocalHomeomorph _
      · exact lh
    mem := by
      rintro (_ | _)
      · exact G.sub l ((hx l).2 rfl)
      · exact G.sub k ((hy k).2 rfl)
    injective := by
      rintro (_ | _) (_ | _) h <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim
    step := by
      rintro (_ | _) i hi
      · rw [(hx i).1 hi]
        exact ⟨true, .rfl⟩
      · rw [(hy i).1 hi]
        exact ⟨false, left⟩
    cover := tile.mono fun _ h => h.1.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    unique := by
      refine tile.mono fun _ h => ?_
      rintro (_ | _) (_ | _) hx hy
      · exact .refl
      · exact .single ⟨l, h.2 hx hy, rfl⟩
      · exact G.rel_symm (.single ⟨l, h.2 hy hx, rfl⟩)
      · exact .refl
  }
  refine ⟨s, fun _ => ⟨?_, fun h => h.elim (fun e => ⟨false, e⟩) (fun e => ⟨true, e⟩)⟩⟩
  rintro ⟨(_ | _), e⟩
  · exact Or.inl e
  · exact Or.inr e

end StarGlue
end Yamabe.Surgery

end
end

/-!
## Extending the quotient map

At a general ambient point outside K, try following the gluing generators
to land inside K, using a uniform tolerance r for how close to each face we
must be to use the corresponding generator. The set of possible outcomes
in the quotient increases in r. Thus, if for some r there is exactly one
outcome, our answer is canonical.

This criterion holds locally around K: fix a star. The tolerance can be
chosen so small that every move sends petals to petals (without changing
the parameter). Now given the tolerance, sufficiently close to the center
every petal can reach every other petal. Hence there is exactly one outcome:
the one prescribed by any petal lying in K.
-/

open Set Filter Topology TopologicalSpace Yamabe.Manifolds

namespace Yamabe.Surgery.StarGlue

section
variable {Z : Type} [MetricSpace Z] (G : StarGlue Z)

/-- Thickened version of Edge. -/
def Move (r : ℝ) (x y : Z) : Prop :=
  ∃ l, x ∈ Metric.thickening r (G.d l) ∧ G.f l x = y

abbrev Reach (r : ℝ) := Relation.ReflTransGen (G.Move r)

theorem reach_mono {r r'} (h : r ≤ r') : G.Reach r ≤ G.Reach r' := by
  apply Relation.ReflTransGen.mono
  rintro _ _ ⟨l, hx, rfl⟩
  exact ⟨l, Metric.thickening_mono h _ hx, rfl⟩

theorem rel_le_reach {r} (h : 0 < r) : G.Rel ≤ G.Reach r := by
  apply Relation.ReflTransGen.mono
  rintro _ _ ⟨l, hx, rfl⟩
  exact ⟨l, Metric.self_subset_thickening h _ hx, rfl⟩

/-- At some tolerance, the reachable set in K is exactly one fiber. -/
def Match (x : Z) (m : G.M) : Prop :=
  ∃ r, ∀ y : G.K, G.proj y = m ↔ G.Reach r x y

theorem match_unique {x m n} (h : G.Match x m) (h' : G.Match x n) : m = n := by
  obtain ⟨r, h⟩ := h
  obtain ⟨r', h'⟩ := h'
  rcases le_total r r' with hle | hle
  · obtain ⟨y, rfl⟩ := G.quotient.surjective m
    exact (h' y).2 (G.reach_mono hle x y ((h y).1 rfl))
  · obtain ⟨y, rfl⟩ := G.quotient.surjective n
    exact ((h y).2 (G.reach_mono hle x y ((h' y).1 rfl))).symm

variable {G}

theorem Star.move_small (s : G.Star) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ u in 𝓝 s.t, ∀ i l, s.h i u ∈ Metric.thickening r (G.d l) →
      ∃ j, s.h j u = G.f l (s.h i u) := by
  -- finiteness swaps the quantifiers over i, l past the filter quantifiers
  simp only [eventually_all]
  intro i l
  by_cases hx : s.h i s.t ∈ G.d l
  · obtain ⟨j, hj⟩ := s.step i l hx
    exact Eventually.of_forall fun _ => hj.mono fun _ he _ => ⟨j, he.symm⟩

  · rw [← (G.closed l).closure_eq, Metric.closure_eq_iInter_cthickening] at hx
    simp only [mem_iInter, not_forall] at hx
    obtain ⟨δ, hδ, hx⟩ := hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr
    filter_upwards [(s.lh i).continuousAt.eventually
      (Metric.isClosed_cthickening.isOpen_compl.eventually_mem hx)] with u hu hz
    exact (hu (Metric.thickening_subset_cthickening _ _
      (Metric.thickening_mono (le_of_lt hr) _ hz))).elim

/-- Local description of the reachable relation. -/
theorem Star.reach_local (s : G.Star) :
    ∃ r, 0 < r ∧ ∀ᶠ u in 𝓝 s.t, ∀ i z, G.Reach r (s.h i u) z ↔ ∃ j, s.h j u = z := by
  obtain ⟨r, hr, h⟩ := (eventually_mem_nhdsWithin.and s.move_small).exists
  refine ⟨r, hr, ?_⟩
  have g := s.transfer (G.Reach r) (fun ⦃_ _ _⦄ h h' => h.trans h')
    (fun _ _ => Eventually.of_forall fun _ => .refl)
    (fun l _ hx =>
      (Metric.isOpen_thickening.eventually_mem (Metric.self_subset_thickening hr _ hx)).mono
        fun _ hz => .single ⟨l, hz, rfl⟩)
  filter_upwards [h, g] with u hu gu i z
  constructor
  · intro hz
    induction hz with
    | refl => exact ⟨i, rfl⟩
    | tail _ h ih =>
      obtain ⟨j, rfl⟩ := ih
      obtain ⟨l, hl, rfl⟩ := h
      exact hu j l hl
  · rintro ⟨j, rfl⟩
    exact gu i j

theorem quotientConditions_of_match {q : Z → G.M} (full : G.Full)
    (hq : ∀ x m, G.Match x m → q x = m) : QuotientConditions q := by
  refine ⟨full, fun s => ?_⟩
  obtain ⟨r, hr, h⟩ := s.reach_local
  filter_upwards [h, s.cover, s.unique] with u reach cover unique i
  obtain ⟨j, hj⟩ := cover
  have claim (y : G.K) : G.proj y = G.proj ⟨_, hj⟩ ↔ G.Reach r (s.h i u) y := by
    rw [G.proj_eq_iff]
    constructor
    · intro e
      exact ((reach i _).2 ⟨j, rfl⟩).trans (G.rel_le_reach hr _ _ (G.rel_symm e))
    · intro e
      obtain ⟨k, hk⟩ := (reach i y).1 e
      rw [← hk]
      exact unique k j (hk.symm ▸ y.property) hj
  intro y
  rw [hq _ _ ⟨r, claim⟩, claim]
  exact reach i _

end

/-- There exists an extension of the quotient map with the local behavior
prescribed by every star. -/
public theorem Full.exists_good {Z : Type} [TopologicalSpace Z] [MetrizableSpace Z]
    {G : StarGlue Z} (full : G.Full) (hne : G.K.Nonempty) : ∃ q : Z → G.M, QuotientConditions q := by
  classical
  let := metrizableSpaceMetric Z
  obtain ⟨x, hx⟩ := hne
  refine ⟨fun z => if h : ∃ m, G.Match z m then h.choose else G.proj ⟨x, hx⟩,
    quotientConditions_of_match full (fun z m hz => ?_)⟩
  have h : ∃ m, G.Match z m := ⟨m, hz⟩
  exact (dite_eq_left h).trans (G.match_unique h.choose_spec hz)

end Yamabe.Surgery.StarGlue

end OAI
