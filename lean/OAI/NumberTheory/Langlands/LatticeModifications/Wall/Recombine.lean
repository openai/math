module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refracting.Refraction
public import OAI.NumberTheory.Langlands.AG.GD.TileRestriction
public import OAI.NumberTheory.Langlands.AG.Charted.PerfectPresentation
public import OAI.NumberTheory.Langlands.AG.Binary
import OAI.NumberTheory.Langlands.AG.SectionTools
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Vein recombination

Aggregate the sections along a common linearization of the joint
stratification. Glue the joint section by zero on thinner strata.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Set

variable {k : Type} [Field k] {X : Space k} {G : GD X}

namespace Refracting

variable {U V W : Set X.Pt} {l : EPic G} {r : EPicR G} {p : Reading X}
variable [ChartedAPI k] [ProperDescent k]


lemma Hit.extendThrough (b : G.TileBase) (u : IsClosed U) (su : G.Stable U)
    (v : IsClosed V) (h : ∀ x, x ∈ U ∨ x ∈ V) (w : W ⊆ Vᶜ)
    (a : Hit (EPic.pull (G.redMap U) l) (ptMap (X.red U).ι ⁻¹' W) (along (X.red U).ι p)) :
    Hit l W p := by
  have wu : W ⊆ U := fun x hx => (h x).resolve_right (w hx)
  induction l using EPic.inductionOn with | cls L =>
    obtain ⟨s, hs, ns, pr⟩ := a.span (L.pull (G.redMap U)) rfl
    obtain ⟨t, rfl, nt⟩ := Binary.glue_zero b.obj.perfectPresentation
      (b.obj.red_closed u).universallyClosed (reduced_red _)
      (b.obj.red_closed v).universallyClosed (reduced_red _)
      (by rwa [range_red,range_red]) L.isLine.isBundle s
      (by erw [ns,range_red]; exact fun _ hx => w hx)
    have inv := EQC.inv_supported (b.cart_red su u.isLocallyClosed)
      b.arr L.isLine.isBundle hs nt
    refine ⟨L,rfl,t,inv,?_,?_⟩
    · erw [← image_preimage_eq_of_subset nt, ← t.nonvanishing_pull L.isLine.isBundle,
        ns, image_preimage_eq_of_subset (by rwa [range_red])]
    intro A x hx
    let y := (⟨x,Tine.mem_red u A x (wu hx)⟩ : (X.red U).space A.R)
    exact ((Notch.mk L t 1).price_pull (G.redMap U) A y).symm.trans (pr A y hx)


lemma Lit.extendThrough (b : G.TileBase) (u : IsClosed U) (su : G.Stable U)
    (v : IsClosed V) (h : ∀ x, x ∈ U ∨ x ∈ V) (w : W ⊆ Vᶜ)
    (rat : RealCoeff.Rational r)
    (a : Lit (EPicR.pull (G.redMap U) r) (ptMap (X.red U).ι ⁻¹' W) (along (X.red U).ι p)) :
    Lit r W p := by
  obtain ⟨n,hn,l,e⟩ := rat
  rw [← Lit.nsmul_iff hn, ← map_nsmul,e,EPicR.pull_of] at a
  obtain ⟨m,hm,a⟩ := a.hit
  rw [← map_nsmul] at a
  rw [← Lit.nsmul_iff hn,e]
  exact ⟨m,hm,m • l,(map_nsmul ..).symm,Hit.extendThrough b u su v h w a⟩

end Refracting

namespace VeinMix.Valid
open Refracting

variable {A V I : Type} {β : A → Type} [∀ a, PartialOrder (β a)] [LinearOrder I]
variable {m : VeinMix G A β V I} (h : m.Valid)

private def sig (i : I) (a) := (m.vein a).sig (h.surj i).choose
private lemma mem (i a) : h.sig i a ∈ range (m.vein a).sig := mem_range_self _
private lemma who (x a) : h.sig (m.idx x) a = (m.vein a).sig x :=
  h.same (h.surj _).choose_spec a

private def joint (i) := ⋂ a, (m.vein a).lower (h.sig i a)

private lemma closed (i) : IsClosed (h.joint i) :=
  isClosed_iInter fun a => (h.vein a).closed _ (h.mem i a)

private lemma stable (i) : G.Stable (h.joint i) :=
  GD.Stable.iInter fun a => (h.vein a).stable _ (h.mem i a)

private lemma joint_self (x) : x ∈ h.joint (m.idx x) :=
  mem_iInter.mpr fun a => (h.who x a).symm.le

private lemma above {i x} (hx : x ∈ h.joint i) : i ≤ m.idx x :=
  (h.surj i).choose_spec.ge.trans (h.mono (mem_iInter.mp hx))

private lemma on {i x} (hx : ∀ a, (m.vein a).sig x = h.sig i a) : m.idx x = i := by
  refine Eq.trans ?_ (h.surj i).choose_spec
  exact le_antisymm (h.mono fun a => (hx a).ge) (h.mono fun a => (hx a).le)
variable [Fintype A]

include h

lemma finite : Finite I := by
  have t (a) : Finite (range (m.vein a).sig) := (h.vein a).finite
  refine Finite.of_injective
    (fun i a => (⟨_, h.mem i a⟩ : range (m.vein a).sig)) (fun i j e => ?_)
  exact (h.surj i).choose_spec.symm.trans (h.on fun a => congrArg Subtype.val (congrFun e a))

lemma layer (s : Set I) (up : IsUpperSet s) :
    IsClosed (m.idx ⁻¹' s) ∧ G.Stable (m.idx ⁻¹' s) := by
  have := h.finite
  have e : m.idx ⁻¹' s = ⋃ i : s, h.joint i := by
    ext x
    rw [mem_preimage,mem_iUnion]
    exact ⟨fun hx => ⟨⟨_,hx⟩,h.joint_self _⟩,
      fun ⟨i,a⟩ => up (h.above a) i.property⟩
  rw [e]
  exact ⟨isClosed_iUnion_of_finite (fun _ => h.closed _),GD.Stable.iUnion (fun _ => h.stable _)⟩
omit h

variable (m)
private def line (v : V) : EPicR G := ∑ a, m.coeff v a • (m.vein a).horiz
private def price (v : V) : Reading X := ∑ a, m.coeff v a • (m.vein a).pay
private def band (i) := m.idx ⁻¹' Ici i
private def stratum (i) := m.idx ⁻¹' {i}
variable {m}
include h

private lemma lineRat (v) : RealCoeff.Rational (line m v) := by
  unfold line
  exact RealCoeff.rationalSubmodule.sum_mem (fun a _ => by
    obtain ⟨q,e⟩ := h.rat v a
    rw [e, Rat.cast_smul_eq_qsmul]
    exact (h.vein a).rational.smul q)

private lemma lamp {Y : Space k} {H : GD Y} {f : Y ⟶ X}
    (F : GD.Map H G f) (i) (joint : range (ptMap f) ⊆ h.joint i)
    -- Factor through reduced subspaces
    (factors : ∀ s, range (ptMap f) ⊆ s → ∃ g, g ≫ (X.red s).ι = f)
    (v) :
    Lit (EPicR.pull F (line m v)) (ptMap f ⁻¹' stratum m i) (along f (price m v)) := by
  let N (a) := {(x : X.Pt) | (m.vein a).sig x = h.sig i a}
  have st : stratum m i = ⋂ a, N a := by
    ext x
    rw [mem_iInter]
    change m.idx x = i ↔ ∀ a, (m.vein a).sig x = h.sig i a
    exact ⟨fun e a => e ▸ (h.who x a).symm, fun g => h.on g⟩
  have one (a) :
      Lit (EPicR.pull F (m.vein a).horiz) (ptMap f ⁻¹' N a)
        (along f (m.vein a).pay) := by
    let U := (m.vein a).lower (h.sig i a)
    obtain ⟨g,e⟩ := factors U (joint.trans (iInter_subset _ a))
    have u := h.vein a
    have l := Lit.of_notch _ (u.valid _ (h.mem i a))
    rw [u.cls,u.nonvanishing] at l
    have l' : Lit (EPicR.pull (G.redMap U) (m.vein a).horiz)
        (ptMap (X.red U).ι ⁻¹' N a) (along (X.red U).ι (m.vein a).pay) :=
      l.shift fun A x hx => ((m.vein a).pay_eq A _ _ _ x rfl hx).symm
    subst f
    have pull := l'.pull (F.lift g rfl)
    rw [← EPicR.pull_comp] at pull
    have pt : ptMap (g ≫ (X.red U).ι) = ptMap (X.red U).ι ∘ ptMap g := funext (ptMap_comp _ _)
    rw [pt]
    exact pull
  have pr : along f (price m v) = ∑ a, m.coeff v a • along f (m.vein a).pay := by
    funext A x
    simp [along,price,Finset.sum_apply]
  rw [pr,st,preimage_iInter,line,map_sum]
  refine Lit.sum fun a => ?_
  rw [map_smul]
  exact (one a).smul (h.pos v a) (h.rat v a)
private lemma wall (i) :
    IsClosed (band m i) ∧ G.Stable (band m i) :=
  h.layer _ (isUpperSet_Ici i)

variable [ChartedAPI k] [ProperDescent k]

private lemma lit (b : G.TileBase) (i v) :
    Lit (EPicR.pull (G.redMap (band m i)) (line m v))
      (ptMap (X.red (band m i)).ι ⁻¹' stratum m i)
      (along (X.red (band m i)).ι (price m v)) := by
  let Y := (X.red (band m i)).space
  let f : Y ⟶ X := (X.red (band m i)).ι
  let F := G.redMap (band m i)
  let U := ptMap f ⁻¹' h.joint i
  let V := ptMap f ⁻¹' m.idx ⁻¹' Ioi i
  refine Lit.extendThrough
      (b.red (h.wall i).2 (h.wall i).1.isLocallyClosed)
      (U := U) ((h.closed i).preimage (continuous_ptMap f)) ((h.stable i).preimage F)
      (V := V) ((h.layer _ (isUpperSet_Ioi i)).1.preimage (continuous_ptMap f))
      ?_ ?_ ((h.lineRat v).map _) ?_
  · intro y
    have yi : i ≤ m.idx (ptMap f y) := by
      change ptMap f y ∈ band m i
      exact (range_red (band m i)).subset ⟨y,rfl⟩
    exact yi.eq_or_lt.imp (fun e => (show ptMap f y ∈ h.joint i from by
      -- Only rewrite the index
      exact Eq.mpr (congrArg (fun j => ptMap f y ∈ h.joint j) e) (h.joint_self _))) id
  · exact fun _ e => (show _ = i from e).le.not_gt
  let z := (Y.red U).ι
  let Z := (G.red (band m i)).redMap U
  have a : range (ptMap (z ≫ f)) ⊆ h.joint i := by
    rintro _ ⟨x,rfl⟩
    rw [ptMap_comp]
    change ptMap z x ∈ U
    exact (range_red U).subset ⟨x,rfl⟩
  have k := h.lamp (Z.trans F) i a (fun _ => (reduced_red U).exists_red_lift _) v
  rw [EPicR.pull_comp,
    show ptMap (z ≫ f) = ptMap f ∘ ptMap z from funext (ptMap_comp _ _)] at k
  exact k

lemma weave (cx : Charted X) (ca : Charted G.arr) :
    ∃ l, l.Valid ∧ m.Agrees l := by
  have b : G.TileBase := ⟨cx,fun sq cy => (ca.pullback cy cx sq).reduced⟩
  choose n g using (fun i v => (h.lit b i v).notch)
  let l : Lace G V I := ⟨band m,line m,fun v i => n i v⟩
  have st (i) : l.stratum i = stratum m i := by
    ext x
    change i ≤ m.idx x ∧ (∀ j > i, ¬j ≤ m.idx x) ↔ m.idx x = i
    exact ⟨fun ⟨le,hi⟩ => le_antisymm (not_lt.mp (fun lt => hi _ lt le_rfl)) le,
      fun e => ⟨e.ge, fun _ lt le => lt.not_ge (le.trans e.le)⟩⟩
  refine ⟨l,⟨fun i => (h.wall i).1,fun i => (h.wall i).2,
    fun x => ⟨m.idx x,le_rfl⟩,fun _ _ e _ a => e.trans a,
    fun v i => (g i v).1,fun v i => (g i v).2.1,
    fun v i => by rw [st]; exact (g i v).2.2.1⟩,
    fun _ => rfl, fun _ => rfl,?_⟩
  intro v i R x hx
  refine ((g i v).2.2.2 R x hx).trans ?_
  simp [along, price, Finset.sum_apply,l]

end VeinMix.Valid

theorem veinMixLaw_of
    (chart : ∀ k : Type, ∀ [Field k], ChartedAPI k)
    (prop : ∀ k : Type, ∀ [Field k], ProperDescent k) :
    VeinMixLaw := by
  intro k _ X G cx ca A _ β _ V I _ m h
  have := chart k
  have := prop k
  exact h.weave cx ca

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
