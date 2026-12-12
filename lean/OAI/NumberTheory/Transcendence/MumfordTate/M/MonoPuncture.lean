module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPL
import OAI.NumberTheory.Transcendence.Geo.Betti.Interior

/-!
# Reduction to puncture neighborhoods

This time we work in absolute cohomology, and delete the nodal fibers.
We will need to extend classes on a good fiber to the resulting space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.VanPacket

open Set Function Filter Topology Betti Pencil Milnor Curves Plane
open Support (inc)
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (F : VanPacket X (B × ℂ)) (s : B)
    {U V W : Set ℂ} {a b : F.good}

abbrev Zmap (h : U ⊆ V) := inc (F.Z_mono s h)

abbrev restr (h : U ⊆ V) (n : ℤ) := pullH ℚ (F.Zmap s h) n

lemma open_Zmap (h : U ⊆ V) (u : IsOpen U) : IsOpenEmbedding (F.Zmap s h) :=
  .inclusion (F.Z_mono s h) (F.Z_open s u)

variable {n : ℤ}

lemma restr_restr (h : U ⊆ V) (j : V ⊆ W) (x : cohom ℚ (F.Z s W) n) :
    F.restr s h n (F.restr s j n x) = F.restr s (h.trans j) n x :=
  (pullH_comp_apply ..).symm

variable {F s}

abbrev Over.eval (ha : F.Over s U a) (n : ℤ) := pullH ℚ (inc ha.subset) n

lemma Over.eval_restr (ha : F.Over s U a) (h : U ⊆ V) (x : cohom ℚ (F.Z s V) n) :
    ha.eval n (F.restr s h n x) = (ha.mono h).eval n x :=
  (pullH_comp_apply ..).symm

section

variable (F s) (u : IsOpen U) (v : IsOpen V) (h : U ⊆ W) (j : V ⊆ W)
    (cov : W ⊆ U ∪ V)
include u v cov

omit u v cov in
private lemma range_Zmap_aux (x : F.Z s W) :
    x ∈ range (F.Zmap s h) ↔ (F.f x.1).2 ∈ U :=
  ⟨by rintro ⟨x,rfl⟩; exact x.2.2, fun m => ⟨⟨x.1,x.2.1,m⟩,rfl⟩⟩

lemma excision (n : ℤ) :
    Bijective (relPullH ℚ (F.Zmap s (inter_subset_right (s := U)))
      (F.Zmap s h) (F.Zmap s j) (F.Zmap s inter_subset_left) rfl n) := by
  have uh := F.open_Zmap s h u
  have vj := F.open_Zmap s j v
  refine relPull_interior _ _ _ _ (TopCart.of_isEmbedding
    (F.open_Zmap s _ (u.inter v)).isEmbedding uh.isEmbedding
    vj.continuous (fun _ => rfl) ?_) uh.isEmbedding vj.isEmbedding ?_ n
  · exact fun x m => (range_Zmap_aux ..).mpr
      ⟨(range_Zmap_aux F s h (F.Zmap s j x)).mp m,x.2.2⟩
  · intro x
    rw [uh.isOpen_range.interior_eq,vj.isOpen_range.interior_eq,range_Zmap_aux,range_Zmap_aux]
    exact cov x.2.2

include j in
/-- Glue (matching on the left). -/
lemma glue {x : cohom ℚ (F.Z s U) n} {y : cohom ℚ (F.Z s V) n}
    (e : F.restr s (inter_subset_left (t := V)) n x =
      F.restr s inter_subset_right n y) :
    ∃ z, F.restr s h n z = x := by
  apply (exact_pullH_δH ℚ (F.Zmap s h) rfl x).mp
  apply (F.excision s u v h j cov _).1
  erw [map_zero, relPullH_δH, e]
  exact (exact_pullH_δH ℚ _ rfl _).mpr ⟨y,rfl⟩

lemma joint_inj (dis : Disjoint U V) {x y : cohom ℚ (F.Z s W) n}
    (e : F.restr s h n x = F.restr s h n y)
    (d : F.restr s j n x = F.restr s j n y) :
    x = y := by
  have : IsEmpty (F.Z s (U ∩ V)) :=
    ⟨fun z => disjoint_left.mp dis z.2.2.1 z.2.2.2⟩
  obtain ⟨z,hz⟩ := (exact_πH_pullH ℚ (F.Zmap s h) n (x-y)).mp (by rw [map_sub,e,sub_self])
  have zz : z = 0 := by
    apply (F.excision s u v h j cov n).1
    have hb : Injective (πH ℚ (F.Zmap s (inter_subset_right (s := U) (t := V))) n) :=
      (fiberπ_qiso _ n).1
    apply hb
    erw [map_zero, map_zero, πH_relPullH, hz, map_sub, d, sub_self]
  exact sub_eq_zero.mp (by rw [← hz,zz,map_zero])

end

/-! ### Propagation and cutting -/

/-- A restriction from a region containing the path is transported
unchanged, absolute version. -/
lemma Over.horizontal (ha : F.Over s U a) (hb : F.Over s U b)
    (p : Path a b) (hp : ∀ i, F.Over s U (p i)) (x : cohom ℚ (F.Z s U) n) :
    pullH ℚ (F.route p) n (ha.eval n x) = hb.eval n x := by
  rw [eval, ← pullH_comp_apply]
  symm
  refine DFunLike.congr_fun (pullH_eq_of_homotopic ℚ ?_ n) x
  let r : C(F.probe p.toContinuousMap,F.Z s U) :=
    ⟨fun z => ⟨z.1.1,(hp z.1.2).subset z.2⟩, by fun_prop⟩
  exact ⟨⟨⟨fun z => r ((F.back p).slide (z.1,F.atFiber _ 1 p.target z.2)), by fun_prop⟩,
    fun _ => congrArg r ((F.back p).zero _), fun _ => congrArg r ((F.back p).one _)⟩⟩

variable {d : ℕ} {N : Set (F.PB s)}

namespace SharpPencil

variable (p : F.SharpPencil s d N)

abbrev holes (_ : F.SharpPencil s d N) : Set ℂ := F.pr s '' N

lemma finite : p.holes.Finite :=
  p.cofinite.subset (by rintro _ ⟨z,hz,rfl⟩; exact p.toIsPencil.bad z hz)

lemma avoid (ha : F.Over s U a) : F.Over s (U \ p.holes) a :=
  ⟨ha.eq,ha.mem,by
    rintro ⟨z,hz,e⟩
    apply p.bad _ hz
    change line s (F.pr s z) ∈ _
    rw [e,ha.base_eq]
    exact a.2⟩

def Wins (n : ℤ) (U : Set ℂ) : Prop :=
  ∀ a, ∀ ha : F.Over s U a, Surjective ((p.avoid ha).eval n)

lemma wins (u : Region U) (ha : F.Over s U a)
    (surj : Surjective ((p.avoid ha).eval n)) :
    p.Wins n U := by
  intro b hb y
  obtain ⟨l,hl⟩ := p.path u ha hb
  obtain ⟨y,rfl⟩ := (F.bijective_pullH_route ℚ n l).2 y
  obtain ⟨x,rfl⟩ := surj y
  exact ⟨x, ((p.avoid ha).horizontal (p.avoid hb) l (fun i => p.avoid (hl i)) x).symm⟩

lemma eval_bijective (u : Region U) (dis : Disjoint U p.holes) (ha : F.Over s U a)
    (n : ℤ) : Bijective (ha.eval n) :=
  p.clean_abs dis ha (.convex u.convex _) n

lemma joins (n : ℤ) : Joins (p.Wins n) p.holes := by
  intro U V u v r dis hu hv
  rcases U.eq_empty_or_nonempty with rfl|nu
  · rwa [empty_union]
  rcases V.eq_empty_or_nonempty with rfl|nv
  · rwa [union_empty]
  obtain ⟨a,ha⟩ := p.exists_over (u.inter v) (u.crossing v r nu nv)
  have h := ha.mono inter_subset_left
  apply p.wins r (h.mono subset_union_left)
  intro z
  obtain ⟨x,ex⟩ := hu a h z
  obtain ⟨y,ey⟩ := hv a (ha.mono inter_subset_right) z
  let S := (U \ p.holes) ∩ (V \ p.holes)
  have eq : S = U ∩ V :=
    Subset.antisymm (fun _ hm => ⟨hm.1.1,hm.2.1⟩) fun _ hm =>
      ⟨⟨hm.1,disjoint_left.mp dis hm⟩,hm.2,disjoint_left.mp dis hm⟩
  have hs : F.Over s S a := eq.symm ▸ ha
  have sub : U \ p.holes ⊆ (U ∪ V) \ p.holes :=
    sdiff_subset_sdiff_left subset_union_left
  obtain ⟨w,hw⟩ := F.glue s (u.isOpen.sdiff p.finite.isClosed)
    (v.isOpen.sdiff p.finite.isClosed)
    sub (sdiff_subset_sdiff_left subset_union_right) (union_sdiff_distrib ..).subset
    (x := x) (y := y)
    ((p.eval_bijective (eq.symm ▸ u.inter v) (eq.symm ▸ dis) hs n).1 (by
      rw [hs.eval_restr,hs.eval_restr,ex,ey]))
  exact ⟨w, by rw [← (p.avoid h).eval_restr sub,hw,ex]⟩

lemma wins_univ (n : ℤ)
    (near : ∀ z ∈ p.holes, ∃ D ∈ 𝓝 z, p.Wins n D) :
    p.Wins n univ := by
  refine Plane.cut _ _ p.finite ?_ ?_ (p.joins n) .univ
  · intro U u dis a ha
    have e : U \ p.holes = U := sdiff_eq_left.mpr dis
    exact (p.eval_bijective (by rwa [e]) (by rwa [e]) (p.avoid ha) n).2
  · intro z hz
    obtain ⟨D,d,h⟩ := near z hz
    refine ⟨D,d,fun U sub _ _ a ha x => ?_⟩
    obtain ⟨y,rfl⟩ := h a (ha.mono sub) x
    exact ⟨_, (p.avoid ha).eval_restr (sdiff_subset_sdiff_left sub) y⟩

end SharpPencil

/-! ### Arc match -/

abbrev value (g : C(I,F.good)) (t : I) (ha : g t = a) (n : ℤ) :=
  pullH ℚ (F.atFiber g t ha) n

lemma arc (g : C(I,F.good)) (x : cohom ℚ (F.probe g) n) (l : C(I,I))
    (hl : ∀ i, F.Over s U (g (l i)))
    (surj : ∃ i, Surjective ((hl i).eval n)) :
    ∃ y : cohom ℚ (F.Z s U) n,
      ∀ t ∈ range l, ∀ a, ∀ h : g t = a, ∀ ha : F.Over s U a,
        ha.eval n y = value g t h n x := by
  let q := g.comp l
  let k : C(F.probe q,F.probe g) :=
    ⟨fun z => ⟨(z.1.1,l z.1.2),z.2⟩, by fun_prop⟩
  let f : C(F.probe q,F.Z s U) :=
    ⟨fun z => ⟨z.1.1,(hl z.1.2).subset z.2⟩, by fun_prop⟩
  obtain ⟨i,surj⟩ := surj
  obtain ⟨y,hy⟩ := surj (value g (l i) rfl n x)
  have e : pullH ℚ f n y = pullH ℚ k n x := by
    apply (F.bijective_atFiber ℚ n q i (.interval i) rfl).1
    rw [← pullH_comp_apply,← pullH_comp_apply]
    exact hy
  use y
  rintro _ ⟨j,rfl⟩ _ rfl _
  have := congrArg (value q j rfl n) e
  rw [value,← pullH_comp_apply,← pullH_comp_apply] at this
  exact this

lemma probe_ends (q : Path a b) (x : cohom ℚ (F.Y a) n) :
    ∃ y, value q.toContinuousMap 0 q.source n y = x ∧
      value q.toContinuousMap 1 q.target n y = pullH ℚ (F.route q) n x := by
  refine ⟨pullH ℚ (F.back q).map n x,?_,(pullH_comp_apply ..).symm⟩
  rw [value,← pullH_comp_apply,show (F.back q).map.comp _ = .id _ from
    ContinuousMap.ext (F.back q).left,pullH_id]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.M.VanPacket
