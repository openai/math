module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.SheetLifts
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Marking disks and paths

This builds on the proof of the return bounds.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems Filter _root_.Topology

variable {σ : Type} [Fintype σ]
variable {Y Z W : Hall}

lemma Port.nonempty (P : Port Z σ) : P.center ∈ P.disk :=
  Metric.mem_ball_self P.pos

lemma Disk.nonempty (D : Disk Z σ) : D.center ∈ D.ball :=
  Metric.mem_ball_self D.pos

lemma Disk.continuous (D : Disk Z σ) : ContinuousOn D.pt D.ball :=
  continuousOn_iff_continuous_domRestrict.mpr ((Sol.continuous_iff _).mpr fun a =>
    continuousOn_iff_continuous_domRestrict.mp (D.holo a).continuousOn)

lemma Disk.tag (D : Disk Z σ) (s : Z.Mark) (hs : Z.loc s = D.pt D.center) :
    ∃ P : Port Z σ, P.surface = D ∧ P.mark P.center = s := by
  classical
  let b : C(D.ball, Z.Pt) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp D.continuous⟩
  have : ContractibleSpace D.ball := (convex_ball _ _).contractibleSpace ⟨_,D.nonempty⟩
  have : LocallyPathConnectedSpace D.ball := Metric.isOpen_ball.locallyPathConnectedSpace
  obtain ⟨g,g0,e⟩ := (Z.covering.existsUnique_continuousMap_lifts b ⟨_,D.nonempty⟩ s hs).exists
  choose t ht using Z.surjective
  let f z := if h : z ∈ D.ball then g ⟨z,h⟩ else t (D.pt z)
  have eq : Z.loc ∘ f = D.pt := by
    funext z
    change Z.loc (f z) = _
    unfold f
    split
    · exact congrFun e _
    · exact ht _
  have cont : ContinuousOn f D.ball := by
    rw [continuousOn_iff_continuous_domRestrict, show D.ball.domRestrict f = g from
      funext fun z => dite_eq_left z.property]
    exact g.continuous
  have holo a : AnalyticOnNhd ℂ (fun z => Z.loc (f z) a) D.ball :=
    show AnalyticOnNhd ℂ (fun z => (Z.loc ∘ f) z a) D.ball from eq.symm ▸ D.holo a
  refine ⟨⟨_,_,D.pos,f,cont,holo⟩,?_,(dite_eq_left D.nonempty).trans g0⟩
  cases D
  exact Disk.mk.injEq .. |>.mpr ⟨rfl,rfl,eq⟩
lemma Twin.tag (T : Twin Z σ) : ∃ l : Link Z σ, l.surface = T := by
  obtain ⟨D,E,p⟩ := T
  obtain ⟨s,hs⟩ := Z.surjective (p 0)
  obtain ⟨g,e,-⟩ := Z.covering.exists_path_lifts p.toContinuousMap s hs.symm
  obtain ⟨P,rfl,hP⟩ := D.tag (g 0) ((congrFun e 0).trans p.source)
  obtain ⟨Q,rfl,hQ⟩ := E.tag (g 1) ((congrFun e 1).trans p.target)
  refine ⟨⟨P,Q,⟨g,hP.symm,hQ.symm⟩⟩,?_⟩
  unfold Link.surface
  exact congrArg (Twin.mk _ _) (Path.ext e)

def Link.track (l : Link Z σ) : Set Z.Mark :=
  l.fine.mark '' l.fine.disk ∪ l.coarse.mark '' l.coarse.disk ∪ Set.range l.path

lemma Link.track_connected (l : Link Z σ) : IsPreconnected l.track := by
  rw [track, Set.union_assoc]
  refine .union _ ⟨_,l.fine.nonempty,rfl⟩ (Or.inr ⟨_,l.path.source⟩)
    ((convex_ball ..).isPreconnected.image _ l.fine.continuous) ?_
  exact .union _ ⟨_,l.coarse.nonempty,rfl⟩ ⟨_,l.path.target⟩
    ((convex_ball ..).isPreconnected.image _ l.coarse.continuous)
    (isPreconnected_range l.path.continuous)

lemma Link.image_surface (l : Link Z σ) : l.surface.image = Z.loc '' l.track := by
  rw [track,Set.image_union,Set.image_union,← Set.image_comp,← Set.image_comp,← Set.range_comp]
  rfl

lemma Link.in_iff (l : Link Z σ) (p : Pass Z W) (V : Set W.Mark) :
    l.In p V ↔ Set.MapsTo p.lift l.track V := by
  constructor
  · rintro h _ ((⟨_,h',rfl⟩|⟨_,h',rfl⟩)|⟨_,rfl⟩)
    exacts [h.fine h', h.coarse h', h.path _]
  · exact fun h =>
      ⟨fun _ z => h (Or.inl (Or.inl ⟨_,z,rfl⟩)),fun _ z => h (Or.inl (Or.inr ⟨_,z,rfl⟩)),
       fun _ => h (Or.inr ⟨_,rfl⟩)⟩

lemma local_section {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {g : X → B}
    (h : IsLocalHomeomorph g) (x : X) :
    ∃ U ∈ 𝓝 (g x), ∃ s : B → X, s (g x) = x ∧ ContinuousOn s U ∧ ∀ y ∈ U, g (s y) = y := by
  obtain ⟨e,xe,rfl⟩ := h x
  exact ⟨_,e.open_target.mem_nhds (e.map_source xe),_,e.left_inv xe,e.continuousOn_symm,
    fun _ h => e.right_inv h⟩

theorem MarkLinks.of_prerequisites : MarkLinks := by
  intro W Z f σ _ t ht
  choose l el using fun n => (t n).tag
  let b n := (f n).pt ∘ (Z n).loc
  have close U (hU : U ∈ 𝓝 (W.loc W.zero)) :
      ∀ᶠ n in atTop, Set.MapsTo (b n) (l n).track U := by
    filter_upwards [ht U (by rwa [W.loc_zero] at hU)] with n hn
    rw [← el, (l n).image_surface] at hn
    exact fun x hx => hn ⟨x,hx,rfl⟩
  obtain ⟨U,hU,s,s0,cs,ls⟩ := local_section W.covering.isLocalHomeomorph W.zero
  have factor (n) : ∃ g : Pass (Z n) W, g.toHom = f n ∧
      (Set.MapsTo (b n) (l n).track U → Set.EqOn g.lift (s ∘ b n) (l n).track) := by
    by_cases maps : Set.MapsTo (b n) (l n).track U
    · let x := (l n).path 0
      have hx : x ∈ (l n).track := Or.inr ⟨_,rfl⟩
      obtain ⟨g,e,gx⟩ := (f n).through x _ (ls _ (maps hx)).symm
      refine ⟨g,e,fun _ => W.covering.eqOn_of_comp_eqOn (l n).track_connected
        g.lift.continuous.continuousOn
        (cs.comp ((f n).pt.continuous.comp (Z n).loc.continuous).continuousOn maps) ?_ hx gx⟩
      intro y hy
      rw [Function.comp_apply, g.loc_lift, e]
      exact (ls _ (maps hy)).symm
    · obtain ⟨g,e⟩ := (f n).exists_pass
      exact ⟨g,e,fun hm => (maps hm).elim⟩
  choose g eg through using factor
  refine ⟨g,l,fun n => ⟨eg n,el n⟩,fun V hV => ?_⟩
  filter_upwards [close U hU, close (s ⁻¹' V) (cs.continuousAt hU (s0.symm ▸ hV))] with n hu hv
  refine (Link.in_iff ..).mpr (fun x hx => ?_)
  rw [through n hu hx]
  exact hv hx

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
