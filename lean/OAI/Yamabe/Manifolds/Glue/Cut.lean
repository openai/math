module

public import OAI.Yamabe.Manifolds.Tube.Basic
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Manifolds.Submanifolds
import OAI.Yamabe.Manifolds.Tube.Differential

namespace OAI

/-!
# Cutting out the right piece
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

universe u v

namespace Yamabe.Manifolds.Glue

variable {B Y : Type*} {X : Type u} [TopologicalSpace B] [Space B]
  [TopologicalSpace Y] [Space Y] [TopologicalSpace X] [Space X]

/-- Data on the right side sufficient to realize a gluing. -/
structure Right (r : Tube B Y) (tube : Tube X Y) (right : B → X) : Prop where
  rightTube_side : r.side = .pos
  tube_side : tube.side = .both
  width : r.width = tube.width
  regular_rightTube : r.Regular
  regular_tube : tube.Regular
  smooth : Smooth ⊤ right
  closed : IsClosed (range right)
  inverse : ∃ k : X → B, Function.LeftInverse k right ∧ SmoothOn ⊤ k (range right)
  eq : EqOn (right ∘ r.embedding) tube.embedding r.domain
  neg : ∀ z ∈ tube.domain, z.1 < 0 → tube z ∉ range right
  nhds : ∀ b, b ∉ r.seam → range right ∈ 𝓝 (right b)

namespace Right

variable {r : Tube B Y} {t : Tube X Y} {j : B → X} (h : Right r t j)
include h

private lemma seam_left : t.seam ⊆ closure (range j)ᶜ :=
  h.regular_tube.seam_closure_neg (by rw [h.tube_side]; decide) h.neg

private lemma inter : closure (range j)ᶜ ∩ range j = t.seam := by
  apply Subset.antisymm
  · rintro _ ⟨hx, b, rfl⟩
    rw [closure_compl] at hx
    have hb : b ∈ r.seam :=
      by_contra fun hb => hx (mem_interior_iff_mem_nhds.mpr (h.nhds b hb))
    rcases hb with ⟨y,rfl⟩
    exact ⟨y,(h.eq (r.centralSlice_domain y)).symm⟩
  · refine subset_inter h.seam_left ?_
    rintro _ ⟨y,rfl⟩
    exact ⟨_, h.eq (r.centralSlice_domain y)⟩

private lemma left_mem {z} (hz : z ∈ t.domain) : t z ∈ closure (range j)ᶜ ↔ z.1 ≤ 0 := by
  rcases lt_trichotomy z.1 0 with hn|he|hp
  · exact iff_of_true (subset_closure (h.neg z hz hn)) hn.le
  · exact iff_of_true (h.seam_left ((t.embedding_mem_seam hz).mpr he)) he.le
  · refine iff_of_false (fun hl => hp.ne' ((t.embedding_mem_seam hz).mp ?_)) hp.not_ge
    have hr : z ∈ r.domain := by
      rw [r.mem_domain_iff,h.width,h.rightTube_side]
      exact ⟨(t.mem_domain_iff.mp hz).1,by simp,fun _ => hp.le⟩
    rw [← h.inter]
    exact ⟨hl, ⟨_,h.eq hr⟩⟩

private lemma fill {A : Type*} [TopologicalSpace A] [Space A]
    (l : Tube A Y) (ls : l.side = .neg) (lw : l.width = t.width) (hl : l.Regular)
    (i : A → X) (k : X → A) (hk : Function.LeftInverse k i)
    (hi : Smooth ⊤ i) (hki : SmoothOn ⊤ k (range i)) (hrange : range i = closure (range j)ᶜ)
    (he : EqOn (i ∘ l.embedding) t.embedding l.domain) :
    ∃ g : Glue A B X Y, g.Regular ∧ g.rightTube = r ∧ g.tube = t ∧ g.right = j ∧ g.leftTube = l ∧ g.left = i := by
  obtain ⟨jr,hjr,hjs⟩ := h.inverse
  exact ⟨⟨l,r,t,ls,h.rightTube_side,h.tube_side,lw,h.width,i,j,k,jr,hk,hjr,
      by
        rw [hrange]
        exact eq_univ_of_forall fun x =>
          (em (x ∈ range j)).elim Or.inr (fun hx => .inl (subset_closure hx)),
      by rw [hrange,h.inter],he,h.eq⟩,
    ⟨hl,h.regular_rightTube,h.regular_tube,hi,h.smooth,hki,hjs,
      show IsClosed (range i) from hrange.symm ▸ isClosed_closure,h.closed⟩,
    rfl,rfl,rfl,rfl,rfl⟩

private lemma cut_set [Nonempty Y] :
    ∃ g : Glue ↥(closure (range j)ᶜ) B X Y, g.Regular ∧ g.rightTube = r ∧ g.tube = t ∧ g.right = j ∧
      g.left = Subtype.val := by
  let S := closure (range j)ᶜ
  let y : Y := Classical.ofNonempty
  have : Nonempty S := ⟨⟨_,h.seam_left (t.centralSlice_mem y)⟩⟩

  let i : S → X := Subtype.val
  let k := Function.invFun i
  have hir : range i = S := Subtype.range_val
  have hi : Smooth ⊤ i := smooth_subtype_val
  have hk : ∀ x ∈ S, i (k x) = x := fun x hx => Function.invFun_eq ⟨⟨x,hx⟩,rfl⟩
  have hks : SmoothOn ⊤ k S := smoothOn_subtype_iff.mpr (smoothOn_id.congr hk)
  let D := Side.neg.span t.width ×ˢ (univ : Set Y)
  have dom : ∀ z, z ∈ D ↔ z ∈ t.domain ∧ z.1 ≤ 0 := by
    intro z
    rw [Tube.mem_domain_iff,h.tube_side]
    simp [D,Side.mem_span _ t.width_pos]
  have st : D ⊆ t.domain := fun z hz => ((dom z).mp hz).1
  have mt : MapsTo t.embedding D S :=
    fun z hz => (h.left_mem (st hz)).mpr ((dom z).mp hz).2
  let l : Tube S Y := {
    side := .neg
    width := t.width
    width_pos := t.width_pos
    embedding := k ∘ t.embedding
    inv := t.inv ∘ i
    left_inv := by
      intro z hz
      change t.inv (i (k (t z))) = z
      rw [hk _ (mt hz), t.inv_embedding (st hz)] }
  have he : EqOn (i ∘ l.embedding) t.embedding l.domain := fun _ hz => hk _ (mt hz)
  have left : Function.LeftInverse k i := Function.leftInverse_invFun Subtype.val_injective
  have lr : l.range = i ⁻¹' t.range := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change (i ∘ l.embedding) z ∈ t.range
      rw [he hz]
      exact t.mapsTo (st hz)

    · rintro a ⟨z,hz,ha⟩
      have : t z ∈ S := ha.symm ▸ a.2
      exact ⟨z,(dom z).mpr ⟨hz,(h.left_mem hz).mp this⟩,
        (congrArg k ha).trans (left _)⟩
  have hl : l.Regular := {
    smoothOn := hks.comp (h.regular_tube.smoothOn.mono st) mt
    smoothOn_inv := by rw [lr]; exact h.regular_tube.smoothOn_inv.comp hi.smoothOn (mapsTo_preimage ..)
    sub := subset_univ _
    nhds := by
      rw [lr]
      exact fun _ hx => mem_nhdsWithin_of_mem_nhds
        ((h.regular_tube.isOpen.preimage hi.continuous).mem_nhds hx) }
  obtain ⟨g,hg,h1,h2,h3,_,h4⟩ := h.fill l rfl rfl hl i k left hi (by rwa [hir]) hir he
  exact ⟨g,hg,h1,h2,h3,h4⟩

/-- Cut out an exterior for the given right side. -/
lemma cut {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
    [Unparameterized X] [RegularModel X ⊤] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F] [RegularModel Y 1] :
    ∃ (A : MeasuredManifold.{u,v} E) (g : Glue A B X Y), CompactSpace A ∧
      g.Regular ∧ g.rightTube = r ∧ g.tube = t ∧ g.right = j := by
  obtain ⟨g,hg,hr,ht,hj,hi⟩ := h.cut_set
  let S := closure (range j)ᶜ
  have : CompactSpace S := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hud := hg.uniqueDiffOnLeaves_left
  rw [hi,Subtype.range_val] at hud
  have : RegularModel S ⊤ := reg_subtype hud (closure_mono
    (interior_maximal subset_closure h.closed.isOpen_compl))
  exact ⟨MeasuredManifold.of S, g, inferInstanceAs (CompactSpace S), hg, hr, ht, hj⟩

end Right

variable {A B' X' : Type*} [TopologicalSpace A] [Space A]
  [TopologicalSpace B'] [Space B'] [TopologicalSpace X'] [Space X']

/-- Keep the same exterior while changing the right piece and ambient space by surgery.
`f` need not be continuous in the interior of the right piece. -/
lemma Regular.transport {g : Glue A B X Y} (hg : g.Regular)
    {r : Tube B' Y} {t : Tube X' Y} {j : B' → X'} (h : Right r t j)
    {f : X → X'} (hf : Function.Bijective f)
    (hw : g.tube.width = t.width)
    (ht : EqOn (f ∘ g.tube.embedding) t.embedding g.tube.domain)
    (hr : ∀ x, f x ∈ range j ↔ x ∈ range g.right)
    (hla : ∀ x, x ∉ range g.right ∨ x ∈ g.tube.seam → LocalDiffeomorphismAt ⊤ f x) :
    ∃ g' : Glue A B' X' Y, g'.Regular ∧ g'.rightTube = r ∧ g'.tube = t ∧ g'.right = j ∧
      g'.leftTube = g.leftTube ∧ g'.left = f ∘ g.left := by
  let e := Equiv.ofBijective f hf
  have hl (x) (hx : x ∈ range g.left) : x ∉ range g.right ∨ x ∈ g.tube.seam := by
    by_cases hx' : x ∈ range g.right
    · right; rw [← g.inter]; exact ⟨hx,hx'⟩
    · exact .inl hx'
  have hm (y) : f (g.tube.centralSlice y) = t.centralSlice y := ht (g.tube.centralSlice_domain y)

  have hs (x) (hx : x ∈ range g.left) : SmoothAt ⊤ f x ∧ SmoothAt ⊤ e.symm (f x) := by
    obtain ⟨k,hk⟩ := hla x (hl x hx)
    exact ⟨hk.smoothAt, hk.inv_smoothAt.congr_of_eventuallyEq (hk.right.mono fun x hx =>
      (e.symm_apply_eq).mpr hx.symm)⟩
  apply h.fill g.leftTube g.leftTube_side (g.leftTube_width.trans hw) hg.regular_leftTube (f ∘ g.left) (g.leftInv ∘ e.symm)
  · exact e.left_inv.comp g.left_inv
  · exact fun a => (hs _ (mem_range_self a)).1.comp (hg.smooth_left a)
  · refine hg.smoothOn_left.comp ?_ ?_
    · rintro _ ⟨a,rfl⟩
      exact (hs _ (mem_range_self a)).2.smoothWithin
    · rintro _ ⟨a,rfl⟩
      exact ⟨a,(e.symm_apply_apply _).symm⟩
  · rw [range_comp]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rcases hl x hx with hx' | ⟨y,rfl⟩
      · exact subset_closure ((hr x).not.mpr hx')
      · exact h.seam_left ⟨y,(hm y).symm⟩
    intro x hx
    rcases hf.surjective x with ⟨x,rfl⟩
    by_cases hr' : x ∈ range g.right
    · have : f x ∈ t.seam := by rw [← h.inter]; exact ⟨hx,(hr x).mpr hr'⟩
      obtain ⟨y,hy⟩ := this
      exact ⟨_,⟨_,g.left_mid y⟩,(hm y).trans hy⟩
    · exact ⟨x,(g.cases x).resolve_right hr',rfl⟩
  · exact fun z hz => (congrArg f (g.left_eq hz)).trans (ht (g.leftTube_dom.mp hz).1)

end Yamabe.Manifolds.Glue

end

end OAI
