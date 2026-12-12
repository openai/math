module

public import OAI.NumberTheory.Transcendence.Lefschetz.TopCart
public import OAI.NumberTheory.Transcendence.Lefschetz.Antipode
public import OAI.NumberTheory.Transcendence.Lefschetz.MoveFlow
import OAI.NumberTheory.Transcendence.Lefschetz.HSOps
import OAI.NumberTheory.Transcendence.Lefschetz.Union
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Specializing cohomology with support to a fiber

We study proper maps over convex subsets of real vector spaces.
If the family satisfies `CanMove` along a closed set, then the
cohomology supported there specializes isomorphically to any fiber.

First we work over a compact star convex base: a deformation pulls
an entire neighborhood of the closed set into the fiber, and we
use excision. In general we pass to the limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Function Topology
open scoped unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {s : Set X} {t : Set Y} {u : Set Z} (R : Type)

/-! ## Restriction -/

namespace Support

variable {v w a : Set X} {n : ℤ}

abbrev part (v s : Set X) : Set v := subVal v ⁻¹' s

abbrev inc (h : v ⊆ w) : C(v,w) := subMap (.id X) h

lemma inc_part (s : Set X) (h : v ⊆ w) : MapsTo (inc h) (part v s) (part w s) :=
  fun _ hx => hx

section

variable [Ring R]

/-- Restrict to a subspace. -/
abbrev res (v s : Set X) (n : ℤ) : subH R s n →ₗ[R] subH R (part v s) n :=
  subPull R (subVal v) (mapsTo_preimage _ _) n

abbrev step (s : Set X) (h : v ⊆ w) (n : ℤ) :
    subH R (part w s) n →ₗ[R] subH R (part v s) n :=
  subPull R (inc h) (inc_part s h) n

lemma step_res (h : v ⊆ w) (x : subH R s n) :
    step R s h n (res R w s n x) = res R v s n x :=
  subPull_comp_apply R (inc h) (inc_part s h) (subVal w) (mapsTo_preimage _ _) x

lemma step_step (h : v ⊆ w) (j : w ⊆ a) (x : subH R (part a s) n) :
    step R s h n (step R s j n x) = step R s (h.trans j) n x :=
  subPull_comp_apply R (inc h) (inc_part s h) (inc j) (inc_part s j) x

/-- If a map factors through restriction and induces a homeomorphism
onto that subspace, then the pullback is bijective if restriction is. -/
lemma bijective_of_range (v : Set X) (f : C(Y,X)) (h : MapsTo f t s)
    (hf : IsEmbedding f) (hr : range f = v) (ht : f ⁻¹' s = t)
    (b : Bijective (res R v s n)) :
    Bijective (subPull R f h n) := by
  let g := subRep f v hr
  have eg : IsHomeomorph g := isHomeomorph_subRep f v hf hr
  have m : MapsTo g t (part v s) := fun _ hy => h hy
  have e : subPull R g m n ∘ res R v s n = subPull R f h n :=
    funext (subPull_comp_apply R g m (subVal v) (mapsTo_preimage _ _))
  rw [← e]
  refine (subPull_bijective_interior R g m ht eg.isEmbedding ?_ n).comp b
  rw [eg.surjective.range_eq, interior_univ]
  exact fun _ => Or.inr trivial

end

/-! ## Directed unions -/

structure Exhausts {ι : Type} [Preorder ι] (d : ι → Set X) : Prop where
  mono : Monotone d
  capture (k : Set X) : IsCompact k → ∃ i, k ⊆ d i

namespace Exhausts

open CategoryTheory Limits WalkingParallelPairHom

private abbrev L : WalkingParallelPair.zero ⟶ WalkingParallelPair.one := left
private abbrev pairCell := Cell.pair L

private def diagram (s : Set X) : WalkingParallelPair ⥤ TopCat.{0} :=
  parallelPair (TopCat.ofHom (subVal s)) (TopCat.ofHom (subVal s))

private def arrow (f : C(X,Y)) (h : MapsTo f s t) : diagram s ⟶ diagram t :=
  parallelPairHom _ _ _ _ (TopCat.ofHom (subMap f h)) (TopCat.ofHom f) rfl rfl

variable [Field R]

private abbrev cmp (s : Set X) (n : ℤ) :
    pairCell.HS (diagram s) R n ≃ₗ[R] subH R s n :=
  Cell.pairS (diagram s) R n L

private lemma cmp_nat (f : C(X,Y)) (h : MapsTo f s t) (x : pairCell.HS (diagram t) R n) :
    cmp R s n (pairCell.natS R n (arrow f h) x) = subPull R f h n (cmp R t n x) :=
  Cell.pairS_natS _ R L (arrow f h) x

variable {ι : Type} [Preorder ι] {d : ι → Set X} (ex : Exhausts d)
include ex

private lemma union (s : Set X) :
    pairCell.IsUnion (fun i => arrow (subVal (d i)) (mapsTo_preimage _ s))
      (fun _ _ h => arrow (inc (ex.mono h)) (inc_part _ _)) where
  factor i j h := NatTrans.ext (funext (fun a => by cases a <;> rfl))
  embedding i k := by
    generalize pairCell.X k = a
    cases a
    · apply (IsEmbedding.of_comp_iff .subtypeVal).mp
      change IsEmbedding (Subtype.val ∘ Subtype.val : part (d i) s → X)
      exact .comp .subtypeVal .subtypeVal
    · exact .subtypeVal
  capture k := by
    generalize pairCell.X k = a
    cases a
    · intro (t : Set s) ht
      obtain ⟨i, hi⟩ := ex.capture _ (ht.image (subVal s).continuous)
      exact ⟨i, fun x hx =>
        ⟨(⟨⟨x.1,hi ⟨x,hx,rfl⟩⟩,x.2⟩ : part (d i) s),rfl⟩⟩
    · intro (t : Set X) ht
      obtain ⟨i, hi⟩ := ex.capture _ ht
      exact ⟨i, fun x hx => ⟨(⟨x,hi hx⟩ : d i),rfl⟩⟩

variable [IsDirectedOrder ι] [Nonempty ι] {R}

lemma eq_zero {x : subH R s n} (hx : ∀ i, res R (d i) s n x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := (cmp R s n).surjective x
  rw [(ex.union s).eq_zero (x := x), map_zero]
  intro i
  rw [← (cmp R _ n).map_eq_zero_iff, cmp_nat]
  exact hx i

lemma glue (x : ∀ i, subH R (part (d i) s) n)
    (hx : ∀ i j, ∀ h : i ≤ j, step R s (ex.mono h) n (x j) = x i) :
    ∃ y, ∀ i, res R (d i) s n y = x i := by
  choose z hz using fun i => (cmp R (part (d i) s) n).surjective (x i)
  obtain ⟨y, hy⟩ := (ex.union s).glue z (fun i j h => by
    apply (cmp R _ n).injective
    rw [cmp_nat,hz,hz]
    exact hx i j h)
  exact ⟨_, fun i => (cmp_nat R _ _ y).symm.trans (by rw [hy,hz])⟩

lemma bijective (h : ∀ i, v ⊆ d i)
    (b : ∀ i, Bijective (step R s (h i) n)) :
    Bijective (res R v s n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact ex.eq_zero fun i => (b i).1 (by rw [step_res, hx, map_zero])
  · intro y
    choose z hz using fun i => (b i).2 y
    obtain ⟨x,hx⟩ := ex.glue z fun i _ _ => (b i).1 (by rw [step_step,hz,hz])
    exact ⟨x, by rw [← step_res R (h (Classical.arbitrary _)), hx, hz]⟩

end Exhausts
end Support

section

variable [Ring R]

lemma subPull_eq_of_homotopy (f g : C(X,Y))
    (hf : MapsTo f s t) (hg : MapsTo g s t)
    (H : C(I × X, Y))
    (h0 : ∀ x, H (0,x) = f x)
    (h1 : ∀ x, H (1,x) = g x)
    (hH : MapsTo H (Prod.snd ⁻¹' s) t) (n : ℤ) :
    subPull R f hf n = subPull R g hg n := by
  have := (Collapses.interval 0).contractibleSpace
  let i (a : I) : C(X,I × X) := (ContinuousMap.const _ a).prodMk (.id X)
  have m (a : I) : MapsTo (i a) s (Prod.snd ⁻¹' s) := fun _ h => h
  have e : subPull R (i 0) (m 0) n = subPull R (i 1) (m 1) n := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := (subPull_bijective_triv R .snd (Homeomorph.prodComm I X)
      (fun _ => rfl) s n).2 y
    erw [subPull_comp_apply, subPull_comp_apply]
    rfl
  obtain rfl : f = H.comp (i 0) := (ContinuousMap.ext h0).symm
  obtain rfl : g = H.comp (i 1) := (ContinuousMap.ext h1).symm
  rw [← subPull_comp R _ (m _) _ hH, e, subPull_comp]

open Support

/-- Specialize supports in a compact family with collapsing base. -/
lemma CanMove.bijective_res_collapse [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] (p : C(X,Y))
    {b : Y} (hb : Collapses b) (hs : IsOpen s)
    (hm : ∀ x, x ∉ s → CanMove p s x)
    (n : ℤ) :
    Bijective (res R (p ⁻¹' {b}) s n) := by
  obtain ⟨H,cH,h0,mem,fix,h1⟩ := CanMove.flow_near p.continuous hb
    hs.isClosed_compl (fun x hx => (hm x hx).compl)
  have ha : MapsTo H (Prod.snd ⁻¹' s) s :=
    fun ⟨t,x⟩ hx => by_contra fun hn => (mem t x).mp hn hx
  let v := p ⁻¹' {b}
  let f : C(X,X) := ⟨fun x => H (1,x), cH.comp (continuous_const.prodMk continuous_id)⟩
  let w := f ⁻¹' v
  have fix' (x) (hx : x ∈ v) : f x = x := fix 1 x hx
  have m : MapsTo f s s := fun x hx => ha (x := (1,x)) hx
  have e : v ⊆ w := fun x hx => mem_preimage.mpr ((fix' x hx).symm ▸ hx)
  let g := subMap f (mapsTo_preimage _ v)
  have gmem : MapsTo g (part w s) (part v s) := fun _ hx => m hx
  have exc : Bijective (res R w s n) := by
    apply subPull_bijective_interior R _ _ rfl .subtypeVal
    rw [hs.interior_eq, show range (subVal w) = w from Subtype.range_val]
    exact fun x => (em (x ∈ s)).imp_right fun hx =>
      mem_interior_iff_mem_nhds.mpr (h1 x hx)
  have eq (x) :
      subPull R g gmem n (res R v s n x) = res R w s n x := by
    calc
      _ = res R w s n (subPull R f m n x) := by
        unfold res
        erw [subPull_comp_apply, subPull_comp_apply]
        rfl
      _ = _ := by
        rw [← subPull_eq_of_homotopy R (.id X) f (mapsTo_id s) m ⟨H,cH⟩ h0
          (fun _ => rfl) ha, subPull_id]
        rfl
  constructor
  · exact fun x y h => exc.1 (by rw [← eq, ← eq, h])
  · intro y
    obtain ⟨x,hx⟩ := exc.2 (subPull R g gmem n y)
    refine ⟨x, ?_⟩
    rw [← step_res R e, hx, step, subPull_comp_apply]
    have k : g.comp (inc e) = .id _ :=
      ContinuousMap.ext fun z => Subtype.ext (fix' _ z.2)
    simp [k]

end

namespace Support

/-- Enough small collapsing bases to apply compact specialization. -/
def ExhaustiblyCollapses (b : Y) : Prop :=
  ∀ k : Set Y, IsCompact k →
    ∃ l : Set Y, ∃ h : b ∈ l, k ⊆ l ∧ IsCompact l ∧ Collapses (⟨b,h⟩ : l)

lemma ExhaustiblyCollapses.of_smul (b : Y) (m : I × Y → Y)
    (cm : Continuous m) (m0 : ∀ y, m (0,y) = b) (m1 : ∀ y, m (1,y) = y)
    (mm : ∀ i j y, m (i,m (j,y)) = m (i*j,y)) :
    ExhaustiblyCollapses b := by
  intro k hk
  let l := m '' (univ ×ˢ insert b k)
  have hl : insert b k ⊆ l := fun y hy => ⟨(1,y),⟨trivial,hy⟩,m1 y⟩
  have stable (y : l) (i : I) : m (i,y.1) ∈ l := by
    obtain ⟨y,⟨j,z⟩,hj,rfl⟩ := y
    exact ⟨(i*j,z),⟨trivial,hj.2⟩,(mm ..).symm⟩
  have mb (i) : m (i,b) = b := by
    simpa [m0] using mm i 0 b
  refine ⟨l,hl (mem_insert ..), (subset_insert ..).trans hl,
    (isCompact_univ.prod (hk.insert b)).image cm,
    Collapses.iff_exists.mpr ⟨fun p => ⟨_,stable p.2 (unitInterval.symm p.1)⟩,
      by fun_prop, ?_, ?_, ?_⟩⟩
  all_goals intro; ext; simp [m0,m1,mb]

variable [AddCommGroup Y] [Module ℝ Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]

lemma ExhaustiblyCollapses.space (b : Y) : ExhaustiblyCollapses b :=
  .of_smul b (fun p => b + p.1.1 • (p.2-b)) (by fun_prop)
    (by simp) (by simp) (by simp [mul_smul])

lemma ExhaustiblyCollapses.convex (ht : Convex ℝ t) (b : t) :
    ExhaustiblyCollapses b := by
  refine .of_smul b (fun p => ⟨_,ht.add_smul_sub_mem b.2 p.2.2 p.1.2⟩) (by fun_prop)
    (fun _ => Subtype.ext (by simp)) (fun _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp [mul_smul]))

end Support

def slice (p : C(X,Y)) (t : Set Y) : C(p ⁻¹' t,t) :=
  subMap p (mapsTo_preimage _ _)

lemma CanMove.slice {p : C(X,Y)} {x : p ⁻¹' t} (h : CanMove p s x.1) :
    CanMove (Betti.slice p t) (Support.part (p ⁻¹' t) s) x := by
  refine CanMove.pullback (i := subVal _) (q := p) h (subVal t).continuous (fun _ => rfl)
    ?_ ?_
  · exact IsEmbedding.of_comp
      (continuous_subtype_val.prodMk (Betti.slice p t).continuous) continuous_fst .subtypeVal
  · intro x b hx
    change p x = b.1 at hx
    exact ⟨⟨x,mem_preimage.mpr (hx.symm ▸ b.2)⟩, rfl, Subtype.ext hx⟩

lemma proper_slice (p : C(X,Y)) (hp : IsProperMap p) (t : Set Y) :
    IsProperMap (slice p t) :=
  (TopCart.subtype p.continuous t).flip.isProperMap_f hp

section

variable [T2Space X] [T2Space Y] [Field R] (p : C(X,Y)) (hp : IsProperMap p)
include hp
open Support

/-- Support specialization theorem. -/
lemma CanMove.bijective_res {b : Y}
    (hb : ExhaustiblyCollapses b) (hs : IsOpen s)
    (hm : ∀ x, x ∉ s → CanMove p s x) (n : ℤ) :
    Bijective (res R (p ⁻¹' {b}) s n) := by
  let A := {l : Set Y // IsCompact l ∧ ∃ h : b ∈ l, Collapses (⟨b,h⟩ : l)}
  have lift (k) (hk : IsCompact k) : ∃ l : A, k ⊆ l.1 := by
    obtain ⟨l,h,sub,c,m⟩ := hb k hk
    exact ⟨⟨l,c,h,m⟩,sub⟩
  have : Nonempty A := ⟨(lift ∅ isCompact_empty).choose⟩
  have : IsDirectedOrder A := ⟨fun i j => by
    obtain ⟨l,h⟩ := lift _ (i.2.1.union j.2.1)
    exact ⟨l,subset_union_left.trans h,subset_union_right.trans h⟩⟩
  have ex : Exhausts (fun l : A => p ⁻¹' l.1) :=
    ⟨fun _ _ h => preimage_mono h, fun k hk => by
      obtain ⟨l,h⟩ := lift _ (hk.image p.continuous)
      exact ⟨l,image_subset_iff.mp h⟩⟩
  have sub (l : A) : p ⁻¹' {b} ⊆ p ⁻¹' l.1 := by
    obtain ⟨h,_⟩ := l.2.2
    exact preimage_mono (singleton_subset_iff.mpr h)
  refine ex.bijective sub (fun l => ?_)
  obtain ⟨h,c⟩ := l.2.2
  have := isCompact_iff_compactSpace.mp l.2.1
  have := isCompact_iff_compactSpace.mp (hp.isCompact_preimage l.2.1)
  exact bijective_of_range R _ _ _ (.inclusion (sub l))
    (Set.ext fun z => ⟨by rintro ⟨x,rfl⟩; exact Subtype.ext x.2,
      fun (e : Betti.slice p l.1 z = ⟨_,h⟩) => ⟨⟨z.1,congrArg Subtype.val e⟩, rfl⟩⟩) rfl
    (CanMove.bijective_res_collapse R (Betti.slice p l.1) c
      (hs.preimage (subVal _).continuous)
      (fun x hx => (hm x.1 hx).slice) n)

/-- Ordinary specialization theorem. -/
lemma CanMove.bijective_pull_fiber {b : Y}
    (hb : ExhaustiblyCollapses b) (hm : ∀ x, CanMove p ∅ x)
    (i : C(Z,X)) (hi : IsEmbedding i) (hr : range i = p ⁻¹' {b}) (n : ℤ) :
    Bijective (pullH R i n) := by
  have bij := bijective_of_range R _ i
    (mapsTo_empty i ∅) hi hr rfl
    (CanMove.bijective_res R p hp hb isOpen_empty (fun x _ => hm x) n)
  apply (Bijective.of_comp_iff _ (bijective_πH_emptySource R (subVal ∅) n)).mp
  have e : pullH R i n ∘ πH R (subVal ∅) n =
      πH R (subVal ∅) n ∘ subPull R i (mapsTo_empty i ∅) n :=
    funext (fun _ => (πH_relPullH ..).symm)
  rw [e]
  exact (bijective_πH_emptySource ..).comp bij
end

namespace Support

variable [Ring R]
  (f : C(X,Y)) (h : MapsTo f s t)
  (b : ∀ n, Bijective (subPull R f h n))

include b

private lemma square :
    Cx.IsCart (pull R (subVal t)) (pull R f) (pull R (subMap f h)) (pull R (subVal s)) :=
  ⟨by rw [← pull_comp, ← pull_comp]; rfl, b⟩

lemma bijective_pull_iff :
    (∀ n, Bijective (pullH R f n)) ↔
      ∀ n, Bijective (pullH R (subMap f h) n) :=
  (square R f h b).vert_iff

lemma flip_rel (n : ℤ) :
    Bijective (relPullH R (subMap f h) f (subVal t) (subVal s) rfl n) :=
  (square R f h b).flip.qiso n

omit b

lemma flip {v : Set X} (b : ∀ n, Bijective (res R v s n)) (n : ℤ) :
    Bijective (res R s v n) := by
  let g : C(part v s,s) := subMap (subVal v) (mapsTo_preimage _ s)
  have bg := flip_rel R (subVal v) (mapsTo_preimage _ s) b n
  have hg : IsEmbedding g :=
    (IsEmbedding.of_comp_iff .subtypeVal).mp (by
      change IsEmbedding (Subtype.val ∘ Subtype.val : part v s → X)
      exact .comp .subtypeVal .subtypeVal)
  have rg : range g = part s v :=
    Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact y.1.2,
      fun h => ⟨⟨⟨x.1,h⟩,x.2⟩,rfl⟩⟩
  have e : subEquiv R g _ hg rg n ∘ res R s v n =
      relPullH R g (subVal v) (subVal s) (subVal _) rfl n := by
    funext x
    rw [comp_apply, subEquiv_apply, res, subPull_def]
    erw [relPullH_comp_apply]
    rfl
  exact (Bijective.of_comp_iff' (LinearEquiv.bijective (subEquiv R g _ hg rg n)) _).mp
      (by rw [e]; exact bg)

/-! ### Gluing -/

/-- A compatible pair of boundary-relative classes lifts on the
union (one-sided statement: we ask to match the left class). -/
lemma exists_lift {a b w : Set X} {n : ℤ}
    (ha : a ⊆ w) (hb : b ⊆ w)
    (hc : ∀ x : w, x ∈ interior (part w a) ∨ x ∈ interior (part w b))
    (has : s ⊆ a) (hbs : s ⊆ b) (hs : a ∩ b ⊆ s)
    (x : subH R a n) (y : subH R b n)
    (e : subForget R has n x = subForget R hbs n y) :
    ∃ z, subForget R ha n z = x := by
  apply (exact_subForget_subPull R ha n x).mp
  have m : MapsTo (inc hb) (part b s) (part w a) := fun _ hz => has hz
  have bij := subPull_bijective_interior R (inc hb) m
    (Set.ext fun z => ⟨fun h => hs ⟨h,z.2⟩, fun h => has h⟩)
    (.inclusion hb)
    (by
      have : range (inc hb) = part w b :=
        Set.ext fun z => ⟨by rintro ⟨z,rfl⟩; exact z.2, fun h => ⟨⟨z.1,h⟩,rfl⟩⟩
      rwa [this]) n
  apply bij.1
  rw [map_zero,subPull_comp_apply]
  have eq : res R b s n (subForget R has n x) = 0 := by
    rw [e]
    exact (exact_subForget_subPull R hbs n).apply_apply_eq_zero y
  rw [res, subPull_subForget] at eq
  exact eq

/-- Vanishing also holds for maps with smaller range. -/
lemma zero_of_range {n : ℤ} {x : subH R t n}
    (g : C(Z,Y)) (m : MapsTo g u t)
    (eg : IsEmbedding g) (p : g ⁻¹' t = u) (hx : subPull R g m n x = 0)
    (r : range f ⊆ range g) :
    subPull R f h n x = 0 := by
  choose i hi using fun z => r (mem_range_self z)
  let k : C(X,Z) := ⟨i, eg.isInducing.continuous_iff.mpr (by
    rw [show g ∘ i = f from funext hi]
    exact f.continuous)⟩
  have e : g.comp k = f := ContinuousMap.ext hi
  clear_value k
  subst f
  subst u
  rw [← subPull_comp_apply R k (show MapsTo k s (g ⁻¹' t) from h) g m, hx, map_zero]

/-- Vanishing also holds for maps landing locally either in the
range or in the boundary. -/
lemma zero_of_cover {n : ℤ} {x : subH R t n}
    (g : C(Z,Y)) (m : MapsTo g u t)
    (eg : IsEmbedding g) (p : g ⁻¹' t = u) (hx : subPull R g m n x = 0)
    (cover : ∀ a, a ∈ interior (f ⁻¹' t) ∨ a ∈ interior (f ⁻¹' range g)) :
    subPull R f h n x = 0 := by
  let w := f ⁻¹' range g
  have hz : subPull R f (mapsTo_preimage _ _) n x = 0 := by
    apply (subPull_bijective_interior R (subVal w) (mapsTo_preimage _ (f ⁻¹' t)) rfl
      .subtypeVal (by rw [show range (subVal w) = w from Subtype.range_val]; exact cover) n).1
    rw [map_zero, subPull_comp_apply]
    exact zero_of_range R _ _ g m eg p hx (by rintro _ ⟨a,rfl⟩; exact a.2)
  rw [← subForget_subPull R (show s ⊆ f ⁻¹' t from h) f (mapsTo_preimage _ _), hz, map_zero]

end Support

lemma subForget_bijective_of_inc {v : Set X} [Ring R] (h : s ⊆ v)
    (b : ∀ n, Bijective (pullH R (Support.inc h) n)) (n : ℤ) :
    Bijective (subForget R h n) :=
  subPull_bijective R (.id X) h (pullH_bijective _ _ .id) b n

end OAI.NumberTheory.Transcendence.Betti
