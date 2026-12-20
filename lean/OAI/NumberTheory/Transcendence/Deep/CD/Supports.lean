module

public import OAI.NumberTheory.Transcendence.Deep.CD.Point
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
public import Mathlib.Topology.KrullDimension
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.Geo.Topos.AbQuot
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
import OAI.NumberTheory.Transcendence.Deep.Comonad.Algebra
import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite

/-!
# Support induction for cohomological dimension

Noetherian induction on allowed supports. In the irreducible case
remove the generic point. Sheaves no longer supported at the generic
point are filtered unions of sheaves supported on strictly smaller
closed sets: represent a germ on an affine chart, where its nonvanishing
locus is closed. Its projection is in a strictly smaller closed set, by
the spectral property of the projection.

Continuity then lets us apply the induction hypothesis, and the
point contribution was handled in `point_step`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.CD
open Function

universe u v w

public lemma continuous {S : Site.{u}} (hc : CohCompactSite.{u,v,w} S)
    {I : Type v} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A : I → AbSh.{u,w} S} {B : AbSh.{u,w} S}
    (s : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j)) (g : ∀ i, (A i).Hom B)
    (h : ∀ q, IsDirectLimit.Add (fun _ _ e => (s e).app q) (fun i => (g i).app q)) (k : ℤ) :
    IsDirectLimit.Add (fun _ _ e => (s e).H k) (fun i => (g i).H k) := by
  refine hc (fun _ _ e => (s e).single 0) (fun i => (g i).single 0)
    (fun i => ?_) (fun e e' => ?_) (fun e => ?_) 0
    (fun _ => AbSh.single.isGE _ _) (AbSh.single.isGE _ _) (fun q => ?_) k
  · rw [show s (le_refl i) = .id (A i) from AbSh.Hom.ext <| funext fun q => AddMonoidHom.ext ((h q).step_refl i),
      AbSh.Hom.single_id]
  · rw [← AbSh.Hom.single_comp]
    congr 1
    exact AbSh.Hom.ext <| funext fun q => AddMonoidHom.ext ((h q).step_trans e e')
  · rw [← AbSh.Hom.single_comp]
    congr 1
    exact AbSh.Hom.ext <| funext fun q => AddMonoidHom.ext ((h q).comm e)
  · refine Cx.IsEColim.isHColim fun n => ⟨fun i x => Cx.single.ext ((h q).step_refl i x.val),
      fun e e' x => Cx.single.ext ((h q).step_trans e e' x.val),
      fun e x => Cx.single.ext ((h q).comm e x.val), fun x => ?_, ?_⟩
    · obtain rfl|ne := eq_or_ne n 0
      · obtain ⟨i,v,hv⟩ := (h q).surj x.val
        exact ⟨i,Cx.single.mk _ v,Cx.single.ext hv⟩
      · exact ⟨Classical.ofNonempty, 0, (Cx.single.subsingleton ne).elim ..⟩
    · intro i x y e
      obtain ⟨j,a,t⟩ := (h q).eq (i := i) (x := x.val) (y := y.val) (congrArg Cx.single.val e)
      exact ⟨j,a,Cx.single.ext t⟩

open AlgebraicGeometry CategoryTheory
open Site (G)

variable {X : Scheme.{0}} {p : ℕ}

section

variable (A : AbSh (EtSite X))

-- Maximal subsheaf with support in a given set;
-- as in ModSh.Sub.core
def cond (Z : Set X) (q : X.GeomPt) (x : A.stalk q) :=
  q.center ∉ Z → x = 0

def part (Z : Set X) : A.Subgroups := fun q => {
  carrier := {x | G.Pred (cond A Z) (A.sheets.coact q x)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Sheets.coact_zero]
    exact G.pred_global q (fun _ _ => rfl)
  add_mem' := by
    simp only [Set.mem_ofPred_eq, Sheets.coact_add]
    intro x y hx hy
    exact hx.map₂ hy (fun _ _ _ he he' h => by rw [he h, he' h, add_zero])
  neg_mem' := by
    simp only [Set.mem_ofPred_eq, Sheets.coact_neg]
    intro x hx
    exact hx.map (fun _ _ he h => by rw [he h, neg_zero]) }

lemma open_part (Z : Set X) : A.IsOpenSub (part A Z) := by
  apply (A.sheets.open_iff_coact _).mpr
  intro q x hx
  have h := G.Pred.dup hx
  rw [Sheets.dup_coact, G.pred_map_iff] at h
  exact h

abbrev cut (Z : Set X) := A.sub _ (open_part A Z)

lemma mem_part (Z : Set X) (q) (x : A.stalk q) :
    x ∈ part A Z q ↔ G.Pred (cond A Z) (A.sheets.coact q x) := Iff.rfl

lemma part_of_good (Z : Set X) {U : (EtSite X).Obj} {s : (EtSite X).Fam _ U}
    (hs : A.sheets.Good s) (h : ∀ q y, cond A Z q (s q y)) (q) (y) :
    s q y ∈ part A Z q := by
  rw [mem_part, A.sheets.coact_good hs y]
  exact G.pred_germ y h

lemma supported_cut (Z : Set X) : Supported (cut A Z) Z := by
  intro q hq
  apply (subsingleton_iff_forall_eq 0).mpr
  rintro ⟨x,hx⟩
  have : cond A Z q x := by simpa using ((mem_part ..).mp hx).extract
  exact Subtype.ext (this hq)

lemma part_sat (Z : Set X) (hA : Good p A) (hp : p = 0) {n : ℕ} (hn : n ≠ 0)
    (q) {x : A.stalk q} (h : n • x ∈ part A Z q) :
    x ∈ part A Z q := by
  rw [mem_part, (A.sheets.map_scalar n).coact, G.pred_map_iff] at h
  rw [mem_part]
  exact h.mono fun r _ k hr => ((hA r).2 hp n hn).1 ((k hr).trans (smul_zero n).symm)

lemma good_cut (Z : Set X) (hA : Good p A) : Good p (cut A Z) := by
  intro q
  refine ⟨fun x => Subtype.ext ((hA q).1 x.val), fun hp n hn => ⟨?_,?_⟩⟩
  · intro x y e
    exact Subtype.ext (((hA q).2 hp n hn).1 (congrArg Subtype.val e))
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := ((hA q).2 hp n hn).2 x
    exact ⟨⟨y,part_sat A Z hA hp hn q hx⟩,rfl⟩

lemma good_quot (Z : Set X) (hA : Good p A) : Good p (A.quot _ (open_part A Z)) := by
  intro q
  change Coeff p ((A.stalk q) ⧸ part A Z q)
  let π := QuotientAddGroup.mk' (part A Z q)
  have surj : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  constructor
  · rintro x
    obtain ⟨x,rfl⟩ := surj x
    rw [← map_nsmul, (hA q).1, map_zero]
  · intro hp n hn
    constructor
    · intro x y e
      obtain ⟨z,hz⟩ := surj (x-y)
      rw [← sub_eq_zero, ← hz]
      refine (QuotientAddGroup.eq_zero_iff ..).mpr (part_sat A Z hA hp hn q
        ((QuotientAddGroup.eq_zero_iff ..).mp ?_))
      change π _ = _
      rw [map_nsmul, hz, smul_sub]
      exact sub_eq_zero.mpr e
    · intro x
      obtain ⟨x,rfl⟩ := surj x
      obtain ⟨y,rfl⟩ := ((hA q).2 hp n hn).2 x
      exact ⟨π y,(map_nsmul ..).symm⟩

lemma supported_quot {Z W : Set X} (hW : IsClosed W) (h : Supported A (Z ∪ W)) :
    Supported (A.quot _ (open_part A Z)) W := by
  intro q hq
  let O : X.Opens := ⟨Wᶜ,hW.isOpen_compl⟩
  let U : X.EtChart := Scheme.EtChart.of O.ι
  obtain ⟨u⟩ := (q.nonempty_lift_iff O.ι).mpr (by rw [O.range_ι]; exact hq)
  apply (subsingleton_iff_forall_eq 0).mpr
  intro x
  obtain ⟨x,rfl⟩ := A.mkQ_surjective _ (open_part A Z) q x
  obtain ⟨V,v,g,_,s,hs,rfl⟩ := A.sheets.exists_good_over (U := U) u x
  rw [AbSh.mkQ_eq_zero]
  refine part_of_good A Z hs (fun r y hr => (h r ?_).elim ..) q v
  have hr' := (r.nonempty_lift_iff O.ι).mp ⟨(EtSite X).map g r y⟩
  rw [O.range_ι] at hr'
  exact fun e => hr' (e.resolve_left hr)

def incl {Z W : Set X} (h : Z ⊆ W) : (cut A Z).Hom (cut A W) :=
  (A.subtype _ (open_part A Z)).liftSub (open_part A W) (fun _ x =>
    (mem_part ..).mpr (((mem_part ..).mp x.property).mono fun _ _ k hr =>
      k (fun e => hr (h e))))

end

lemma union {Z W : Set X} (hW : IsClosed W) {i : ℤ}
    (h : Vanishes p Z i) (k : Vanishes p W i) : Vanishes p (Z ∪ W) i := by
  intro A hA hZ
  have s : AbSh.ShortExact (A.subtype _ (open_part A Z)) (A.mkQ _ (open_part A Z)) :=
    ⟨fun _ => Subtype.val_injective,A.mkQ_exact _ _,A.mkQ_surjective _ _⟩
  have := k _ (good_quot A Z hA) (supported_quot A hW hZ)
  exact (Cx.inj_of_exact_zero (s.les.mid i)
    (h _ (good_cut A Z hA) (supported_cut A Z))).subsingleton

open TopologicalSpace

open Set in
lemma spectral {M : Type*} {N : Type*} [TopologicalSpace M] [TopologicalSpace N] [QuasiSober M]
    {f : M → N} (fc : Continuous f) (fq : ∀ U : Set N, IsOpen U → IsCompact (f ⁻¹' U))
    {S : Set M} (hS : IsClosed S) {x : N} (hx : x ∈ closure (f '' S)) :
    ∃ y ∈ S, f y ⤳ x := by
  obtain ⟨T,ht,⟨tc,tx⟩,hm⟩ := zorn_superset_nonempty
    {R : Set M | IsClosed R ∧ x ∈ closure (f '' R)} (by
      intro c h hc hne
      have := hne.to_subtype
      refine ⟨⋂ t : c, t.val, ⟨isClosed_iInter (fun t => (h t.property).1), ?_⟩,
        fun t et => iInter_subset _ (⟨t,et⟩ : c)⟩
      rw [mem_closure_iff]
      intro U hu hx
      suffices he : f ⁻¹' U ∩ (⋂ t : c, t.val) ≠ ∅ by
        obtain ⟨y,yu,yt⟩ := nonempty_iff_ne_empty.mpr he
        exact ⟨_,yu,y,yt,rfl⟩
      intro he
      obtain ⟨t,ht⟩ := (fq U hu).elim_directed_family_closed (fun t : c => t.val)
        (fun t => (h t.property).1) (Set.disjoint_iff_inter_eq_empty.mpr he)
        (show IsChain (· ≥ ·) c from hc.symm).directedOn.directed_val
      obtain ⟨_,yu,y,yt,rfl⟩ := mem_closure_iff.mp (h t.property).2 U hu hx
      exact Set.disjoint_left.mp ht yu yt) S ⟨hS,hx⟩
  have tir : IsIrreducible T := by
    constructor
    · obtain ⟨_,_,y,yt,_⟩ := mem_closure_iff.mp tx _ isOpen_univ trivial
      exact ⟨y,yt⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed]
      intro A B ha hb hs
      have : T ∩ A ∪ T ∩ B = T := by rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hs]
      rw [← this, image_union, closure_union] at tx
      cases tx with
      | inl e => exact .inl (subset_trans (hm ⟨tc.inter ha, e⟩ inter_subset_left) inter_subset_right)
      | inr e => exact .inr (subset_trans (hm ⟨tc.inter hb, e⟩ inter_subset_left) inter_subset_right)
  have g := tir.isGenericPoint_genericPoint tc
  exact ⟨_,ht g.mem,(g.image fc).specializes tx⟩

variable [NoetherianSpace X]

/-- Exhaust by strictly smaller closed supports. -/
lemma shrink {A : AbSh (EtSite X)} {Z : Set X} {x : X} (hx : IsGenericPoint x Z)
    (h : Supported A (Z \ {x})) (q) (a : A.stalk q) :
    ∃ W : Set X, IsClosed W ∧ W ⊆ Z \ {x} ∧ a ∈ part A W q := by
  obtain ⟨U,t,s,hs,rfl⟩ := A.sheets.exists_good a
  obtain ⟨V,g,v,_,rfl⟩ := EtSite.denseCharts X U q t
  let r : (EtSite X).Fam (fun y => A.stalk y) V := fun y t => s y (t.res g)
  have hr : A.sheets.Good r := hs.res g
  obtain ⟨O,ho⟩ := OverPoint.exists_open_of_local (U := V) (P := fun y t => r y t = 0)
    (fun _ t e => A.sheets.local_eq hr (A.sheets.good_zero V) t e)
  let S := (O : Set V.left)ᶜ
  have hsupp : V.hom '' S ⊆ Z \ {x} := by
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨y,t,rfl⟩ := OverPoint.lift_center_surjective V.hom b
    rw [t.apply_center_up]
    by_contra e
    exact hb ((ho y t).mp ((h y e).elim ..))
  have hnx : x ∉ closure (V.hom '' S) := by
    intro hn
    obtain ⟨b,hb,e⟩ := spectral V.hom.continuous
      (fun U hu => V.hom.isCompact_preimage (U := ⟨U,hu⟩) (NoetherianSpace.isCompact _))
      O.isOpen.isClosed_compl hn
    obtain ⟨hz,hne⟩ := hsupp ⟨b,hb,rfl⟩
    exact hne ((e.antisymm (hx.specializes hz)).eq)
  refine ⟨_,isClosed_closure,
    Set.subset_sdiff_singleton (closure_minimal (hsupp.trans Set.sdiff_subset) hx.isClosed) hnx,
    part_of_good A _ hr ?_ q v⟩
  intro y t e
  apply (ho y t).mpr
  by_contra hn
  exact e (subset_closure ⟨_,hn,t.apply_center_up⟩)

variable [SiteTower.Continuity.{1,1,0,1,1}]

lemma limit {Z : Set X} {x : X} (hx : IsGenericPoint x Z) {i : ℤ}
    (ih : ∀ W : Set X, IsClosed W → W ⊂ Z → Vanishes p W i) :
    Vanishes p (Z \ {x}) i := by
  let I := {W : Set X // IsClosed W ∧ W ⊆ Z \ {x}}
  have : Nonempty I := ⟨∅,isClosed_empty,Set.empty_subset _⟩
  have : IsDirectedOrder I := ⟨fun W V =>
    ⟨⟨W.val ∪ V.val,W.property.1.union V.property.1,
      Set.union_subset W.property.2 V.property.2⟩,
      Set.subset_union_left,Set.subset_union_right⟩⟩
  intro A hA h
  have t := continuous (EtSite.cohCompactSite X) (A := fun W : I => cut A W.val)
    (fun _ _ e => incl A e) (fun _ => A.subtype _ (open_part ..)) (fun q => by
      refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
      · intro a
        obtain ⟨W,cw,le,mem⟩ := shrink hx h q a
        exact ⟨⟨W,cw,le⟩,⟨a,mem⟩,rfl⟩
      · intro W x y e
        exact ⟨W,le_rfl,Subtype.ext e⟩) i
  apply (subsingleton_iff_forall_eq 0).mpr
  intro y
  obtain ⟨W,a,rfl⟩ := t.surj y
  have w := W.property
  have := ih W.val w.1 ⟨w.2.trans Set.sdiff_subset,
    fun e => (w.2 (e hx.mem)).2 rfl⟩ _ (good_cut A _ hA) (supported_cut _ _)
  rw [Subsingleton.elim a 0, map_zero]

variable [EtLocalBC.{1}] [EtIntegralBC.{1}]

lemma induction_aux (hb : Base p X) (Z : Closeds X) (i : ℤ)
    (hd : ∀ c : LTSeries (IrreducibleCloseds X), (c.last : Set X) ⊆ Z → 2 * (c.length : ℤ) + 1 < i) :
    Vanishes p (Z : Set X) i := by
  induction Z using (wellFounded_lt (α := Closeds X)).induction generalizing i with
  | h Z ih =>
    by_cases he : (Z : Set X).Nonempty
    · by_cases hir : IsPreirreducible (Z : Set X)
      · let V : IrreducibleCloseds X := ⟨Z,⟨he,hir⟩,Z.isClosed⟩
        have hx := V.isIrreducible.isGenericPoint_genericPoint V.isClosed
        have hi : 1 < i := by simpa! using hd (.singleton _ V) le_rfl
        refine point_step hb Z.isClosed hx.mem hi fun k hk => limit hx ?_
        intro W hw w
        refine ih ⟨W,hw⟩ w k (fun c hc => ?_)
        have h := hd (c.snoc V (show (c.last : Set X) ⊂ Z from lt_of_le_of_lt hc w))
          (by erw [RelSeries.last_snoc]; exact le_rfl)
        erw [RelSeries.snoc_length] at h
        omega
      · rw [isPreirreducible_iff_isClosed_union_isClosed] at hir
        push Not at hir
        obtain ⟨T,U,ht,hu,h,nt,nu⟩ := hir
        have cut (S : Set X) (hs : IsClosed S) (hn : ¬ (Z : Set X) ⊆ S) :
            Vanishes p ((Z : Set X) ∩ S) i :=
          ih (Z ⊓ ⟨S,hs⟩) (inf_lt_left.mpr hn) i fun c hc => hd c (hc.trans Set.inter_subset_left)
        rw [← Set.inter_eq_self_of_subset_left h, Set.inter_union_distrib_left]
        exact union (Z.isClosed.inter hu) (cut T ht nt) (cut U hu nu)
    · intro A _ h
      refine CxSh.cochains_H_zero (A.single 0) _ i (fun q _ k _ => ?_)
      have := h q fun m => he ⟨_,m⟩
      have : Subsingleton (((A.single 0).stalk q).E k) :=
        ⟨fun _ _ => Cx.single.ext (Subsingleton.elim ..)⟩
      infer_instance

/-- Cohomological dimension bound for the two coefficient types: rational
or, in positive characteristic, mod p. -/
public theorem dimension (hb : Base p X) {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    {A : AbSh.{_,1} (EtSite X)} (h : Good p A) {i : ℤ} (hi : 2 * (d : ℤ) + 1 < i) :
    Subsingleton (A.H i) := by
  refine induction_aux hb ⊤ i (fun c _ => ?_) _ h (fun _ e => (e trivial).elim)
  have : c.length ≤ d := by exact_mod_cast (Order.LTSeries.length_le_krullDim c).trans hd
  omega

end OAI.NumberTheory.Transcendence.Deep.CD
