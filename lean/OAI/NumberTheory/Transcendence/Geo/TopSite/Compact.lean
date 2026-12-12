module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.ProperExcision
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Cx.ColimitDies

/-!
# Continuity over compact Hausdorff spaces and discrete fibers

We show that sheaf cohomology on a compact Hausdorff space commutes with
directed colimits in the sense of `CohCompactSite`. The proof uses softness
of Godement terms and solving the cocycle equation in the colimit by
patching along closed sets.

We also treat cohomology on discrete spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Topology Set

variable {X : Type} [TopologicalSpace X]

namespace CxSh
open Sheets

lemma Soft.glue_closed
    {A : CxSh (TopSite X)} (ha : A.Soft) {U V : Set X} (hu : IsClosed U) (hv : IsClosed V)
    {n : ℤ} {a b} (hau : (A.sheets n).On U a) (hbv : (A.sheets n).On V b)
    (he : ∀ x ∈ U ∩ V, a x = b x) :
    ∃ c, (A.sheets n).Global c ∧ (∀ x ∈ U, c x = a x) ∧ (∀ x ∈ V, c x = b x) := by
  classical
  let d (x : X) := if x ∈ U then a x else b x
  have hua x (h : x ∈ U) : a x = d x := (ite_eq_left h).symm
  have hvb x (h : x ∈ V) : b x = d x := by
    by_cases g : x ∈ U
    · exact (he x ⟨g, h⟩).symm.trans (hua x g)
    · exact (ite_eq_right g).symm
  obtain ⟨c, hc, hc'⟩ := (ha n (hu.union hv)).on (on_iff_continuousOn.mpr
    ((hau.congr hua).continuousOn.union_of_isClosed (hbv.congr hvb).continuousOn hu hv))
  exact ⟨c, hc, fun x h => (hc' x (.inl h)).trans (hua x h).symm,
    fun x h => (hc' x (.inr h)).trans (hvb x h).symm⟩

namespace Compact

variable {I : Type*} [Preorder I] {A : I → CxSh (TopSite X)}
  (f : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j)) {m n : ℤ}

/-- The transition of s is the differential of a global cochain along W. -/
def Solved (d : m + 1 = n) {i j : I} (s : ∀ x, ((A i).stalk x).E n)
    (h : i ≤ j) (W : Set X) : Prop :=
  ∃ a, ((A j).sheets m).Global a ∧ ∀ x ∈ W,
    ((A j).stalk x).d d (a x) = ((f h).app x).f n (s x)

def Solvable (n : ℤ) : Prop :=
  ∀ ⦃m⦄ (d : m + 1 = n) (W : Set X), IsClosed W →
    ∀ (i : I) s, ((A i).sheets n).Global s →
    (∀ x ∈ W, ((A i).stalk x).Cycle (s x)) →
    ∃ (j : I) (h : i ≤ j), Solved f d s h W

variable
  (ht : ∀ {i j k : I} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
  (ha : ∀ i, (A i).Soft)

include ht

lemma advance {d : m + 1 = n} {i j k : I} {s} {h : i ≤ j} {W : Set X}
    (e : j ≤ k) (p : Solved f d s h W) : Solved f d s (h.trans e) W := by
  obtain ⟨a, hga, hea⟩ := p
  exact ⟨_, ((f e).map m).global hga, fun x hx => by
    rw [Cx.Hom.comm, hea x hx, ht h e]; rfl⟩

include ha

lemma glue {d : m + 1 = n} (ih : Solvable f m) {U V : Set X}
    (hu : IsClosed U) (hv : IsClosed V)
    {i j : I} {h : i ≤ j} {s} (p : Solved f d s h U) (q : Solved f d s h V) :
    ∃ (k : I) (g : i ≤ k), Solved f d s g (U ∪ V) := by
  subst n
  obtain ⟨a, hga, hea⟩ := p
  obtain ⟨b, hgb, heb⟩ := q
  obtain ⟨k, e, z, hgz, hez⟩ := ih (sub_add_cancel m 1) _ (hu.inter hv) j _
    (on_univ.mp ((hga.on _).sub (hgb.on _)))
    (fun x hx => by
      unfold Cx.Cycle
      rw [Pi.sub_apply, map_sub, hea x hx.1, heb x hx.2, sub_self])
  obtain ⟨c, hgc, hca, hcb⟩ := (ha k).glue_closed hu hv
    ((((f e).map m).global hga).on _)
    (((((f e).map m).global hgb).on _).add
      ((((A k).d_map (sub_add_cancel m 1)).global hgz).on _))
    (fun x hx => by rw [Pi.add_apply, hez x hx, Pi.sub_apply, map_sub, add_sub_cancel])
  refine ⟨k, h.trans e, c, hgc, ?_⟩
  rw [ht h e]
  rintro x (hx | hx)
  · rw [hca x hx, Cx.Hom.comm, hea x hx]
    rfl
  · rw [hcb x hx, Pi.add_apply, map_add, Cx.d_d, add_zero, Cx.Hom.comm, heb x hx]
    rfl

variable [CompactSpace X] [T2Space X] [IsDirectedOrder I]
  (stalk : ∀ x n, Cx.HDies (fun _ _ h => (f h).app x) n)
include stalk

lemma step (ih : Solvable f (n - 1)) : Solvable f n := by
  intro m d W hw i s hs hc
  rw [show n - 1 = m from by omega] at ih
  suffices ∃ U, IsClosed U ∧ W ⊆ U ∧ ∃ (j : I) (h : i ≤ j), Solved f d s h U by
    obtain ⟨_, _, g, j, h, a, ha, e⟩ := this
    exact ⟨j, h, a, ha, fun x hx => e x (g hx)⟩
  refine hw.isCompact.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, isClosed_empty, .rfl, i, le_rfl, 0, global_zero _, fun _ h => h.elim⟩
  · rintro u v g ⟨t, ht, h, e⟩
    exact ⟨t, ht, g.trans h, e⟩
  · rintro _ _ ⟨U, hu, g, j, h, e⟩ ⟨V, hv, g', j', h', e'⟩
    obtain ⟨k, g₁, g₂⟩ := exists_ge_ge j j'
    exact ⟨_, hu.union hv, union_subset_union g g',
      glue f ht ha ih hu hv (advance f ht g₁ e) (advance f ht g₂ e')⟩

  · intro x hx
    obtain ⟨j, h, e⟩ := Cx.HDies.iff_cycle.mp (stalk x n) i _ (hc x hx)
    obtain ⟨z, hz⟩ := e.exists_d_eq d
    obtain ⟨a, hga, rfl⟩ := (ha j m).eval_surj z
    obtain ⟨U, hn, hu, hua⟩ := exists_mem_nhds_isClosed_subset
      ((((A j).d_map d).global hga).regAt x |>.eventuallyEq
        ((((f h).map n).global hs).regAt x) hz)
    exact ⟨U, nhdsWithin_le_nhds hn, U, hu, .rfl, j, h, a, hga, fun _ hy => hua hy⟩

lemma solvable {c} (hb : ∀ i, (A i).IsGE c) (n) : Solvable f n := by
  have low {m} (hm : m < c) : Solvable f m := by
    intro k d W hw i s hs hc
    exact ⟨i, le_rfl, 0, global_zero _, fun x _ => (hb i x m hm).elim _ _⟩
  by_cases h : c - 1 ≤ n
  · induction n, h using Int.leInduction with
    | base => exact low (by omega)
    | succ n hn ih => exact step f ht ha stalk (by simpa using ih)
  · exact low (by omega)

lemma dies {c} (hb : ∀ i, (A i).IsGE c) (n) :
    Cx.HDies (fun _ _ h => (f h).onGlobal) n := by
  rw [Cx.HDies.iff_cycle]
  intro i s hs

  obtain ⟨j, h, a, ha, e⟩ := solvable f ht ha stalk hb n (sub_add_cancel n 1) _ isClosed_univ i _
    (global_gEval s) (fun _ _ => hs.map _)
  exact ⟨j, h, mkGlobal _ a ha, section_ext fun x _ => e x trivial⟩

end Compact

lemma Compact.global [CompactSpace X] [T2Space X]
    {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A : I → CxSh (TopSite X)} {B : CxSh (TopSite X)}
    (f : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j)) (g : ∀ i, (A i).Hom B)
    (hr : ∀ i, f (le_refl i) = .id _)
    (ht : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
    (hc : ∀ {i j} (h : i ≤ j), (g j).comp (f h) = g i)
    {d} (ha : ∀ i, (A i).IsGE d) (hb : B.IsGE d)
    (has : ∀ i, (A i).Soft) (hbs : B.Soft)
    (stalk : ∀ x, Cx.IsHColim (fun _ _ h => (f h).app x) (fun i => (g i).app x)) :
    Cx.IsHColim (fun _ _ h => (f h).onGlobal) (fun i => (g i).onGlobal) := by
  have dx := Compact.dies (A := fun i => fiber (g i))
    (fun _ _ h => fiber.map (f h) (.id B) (hc h))
  have tx x : Cx.Stepping.Trans (fun _ _ h => (f h).app x) :=
    fun h e => congrArg (fun u => u.app x) (ht h e)
  have cx x {i j} (h : i ≤ j) :
      ((g j).app x).comp ((f h).app x) = (g i).app x :=
    congrArg (fun u => u.app x) (hc h)

  refine (Cx.IsHColim.iff_fiberDies
    (f := fun _ _ h => (f h).onGlobal) (ι := fun i => (g i).onGlobal)
    (fun i => congrArg Hom.onGlobal (hr i))
    (fun h e => congrArg Hom.onGlobal (ht h e))
    (fun h => congrArg Hom.onGlobal (hc h))).mpr fun n => ?_
  refine (Cx.HDies.transfer_iff (fun i => fiber.pack (g i) _)
    (fun h => (fiber.map_pack (f h) (.id B) (hc h) _).symm)
    (fun i => fiber.qiso_pack (g i) _)).mpr
    (dx ?_ (fun i => (has i).patchable.fiber hbs.patchable (g i))
      (fun x => (stalk x).fiberDies (tx x) (cx x))
      (fun i => (ha i).fiber hb) n)
  intro i j k h e
  apply Hom.ext
  intro x
  exact Cx.Stepping.Trans.fiber (a := fun m => (g m).app x)
    (g := fun _ _ _ => .id (B.stalk x)) (tx x) (fun _ _ => rfl) (cx x) h e

end CxSh

open CxSh

theorem TopSite.cohCompactSite (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    CohCompactSite (TopSite X) := by
  intro I _ _ _ A B f g hr ht hc d ha hb stk
  refine Compact.global (fun _ _ h => (f h).god) (fun i => (g i).god)
    (fun i => by rw [hr, Hom.god_id]) (fun h e => by rw [ht h e, Hom.god_comp])
    (fun h => by rw [← Hom.god_comp, hc]) (fun i => (ha i).god) hb.god
    (fun i => (A i).flabby_god.soft) B.flabby_god.soft fun x => ?_
  refine (Cx.IsHColim.transfer_iff (fun i => (A i).augment.app x) (B.augment.app x) ?_ ?_
    (fun i => (A i).augment_qiso ⟨_, ha i⟩ x) (B.augment_qiso ⟨_, hb⟩ x)).mp (stk x)
  · intro i j h
    exact congrArg (fun u => u.app x) (f h).augment.symm
  · intro i
    exact congrArg (fun u => u.app x) (g i).augment.symm

namespace CxSh

lemma discrete_globalEval [DiscreteTopology X] (A : CxSh (TopSite X)) (n : ℤ) :
    Function.Bijective (fun s (x : X) => (A.globalEval x).f n s) := by
  constructor
  · intro s t e
    exact section_ext fun x _ => congrFun e x
  · intro v
    exact ⟨Sheets.mkGlobal _ v (Sheets.global_iff_continuous.mpr
      continuous_of_discreteTopology), rfl⟩

variable {S : Site} {T : Site} {A : CxSh S} {B : CxSh T}

/-- If source and target Godement terms have global sections given by
a tuple of stalks, for matched tuples of points, then an arrow inducing
quasi-isomorphisms on those stalks does so on global cohomology. -/
lemma Arrow.rg_qiso_of_evals
    (u : A.Arrow B) {I : Type*} (p : I → T.pt)
    (ha : A.BoundedBelow) (hb : B.BoundedBelow) (hu : ∀ i, (u.app (p i)).Qiso)
    (ea : ∀ n, Function.Bijective (fun s i => (A.god.globalEval (u.base (p i))).f n s))
    (eb : ∀ n, Function.Bijective (fun s i => (B.god.globalEval (p i)).f n s)) :
    u.rg.Qiso := by
  refine (Cx.qiso_iff_square (f' := Cx.pi.map fun i => u.god.app (p i)) ?_
    ((Cx.pi.lift fun i => A.god.globalEval (u.base (p i))).qiso_of_bijective ea)
    ((Cx.pi.lift fun i => B.god.globalEval (p i)).qiso_of_bijective eb)).mpr ?_

  · rfl
  · exact Cx.pi.qiso_map fun i => (u.qiso_god_app_iff ha hb (p i)).mpr (hu i)

end CxSh

end OAI.NumberTheory.Transcendence
