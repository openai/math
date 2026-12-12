module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Triangle-surface metric

`tread` measures shortest chains of face-steps, with an overall cap.
(Cf. mathlib's `PseudoMetricSpace.ofPreNNDist`, but here step choices
are important.) We prove this really is a compatible metric. Key
lemma: a short chain coherently transports the corners of substantial
weight.

Also existence of presentations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

open Metric

variable {ι : Type} {S : Type*} {p : ι → ℂ → S} {x y : S} {r s d e : ℝ}

lemma Trail.nonneg (h : Trail p x y d) : 0 ≤ d := by
  induction h with
  | refl => exact le_rfl
  | step => exact dist_nonneg
  | trans _ _ h₁ h₂ => exact add_nonneg h₁ h₂

lemma Trail.symm (h : Trail p x y d) : Trail p y x d := by
  induction h with
  | refl => exact .refl _
  | step i hz hw => rw [dist_comm]; exact .step _ hw hz
  | trans _ _ h₁ h₂ => rw [add_comm]; exact h₂.trans h₁

lemma le_tread (h : s ≤ r) (h' : ∀ d, Trail p x y d → s ≤ d) :
    s ≤ tread p r x y := by
  refine le_csInf (insert_nonempty ..) ?_
  rintro d (rfl | hd)
  · exact h
  · exact h' d hd

private lemma bdd : BddBelow (insert r {d | Trail p x y d}) :=
  (show BddBelow {d | Trail p x y d} from ⟨0, fun _ h => Trail.nonneg h⟩).insert r

lemma tread_le (p : ι → ℂ → S) (r x y) : tread p r x y ≤ r :=
  csInf_le bdd (.inl rfl)

lemma Trail.tread_le (h : Trail p x y d) (r) : tread p r x y ≤ d :=
  csInf_le bdd (.inr h)

lemma tread_closed (C : ℝ → Prop) (h : IsClosed {d | C d}) (hr : C r)
    (ht : ∀ d, Trail p x y d → C d) : C (tread p r x y) := by
  refine closure_minimal ?_ h (csInf_mem_closure (insert_nonempty ..) bdd)
  rintro d (rfl | hd)
  · exact hr
  · exact ht d hd

lemma tread_closed_lt (C : ℝ → Prop) (h : IsClosed {d | C d}) (hr : tread p r x y < r)
    (ht : ∀ d, Trail p x y d → C d) : C (tread p r x y) :=
  (tread_closed (fun d => C d ∨ d = r) (h.union isClosed_singleton)
    (.inr rfl) (fun d hd => .inl (ht d hd))).resolve_right hr.ne

lemma exists_trail (h : tread p r x y < s) (hs : s ≤ r) :
    ∃ d, Trail p x y d ∧ d < s := by
  obtain ⟨d,rfl | hd,ld⟩ := exists_lt_of_csInf_lt (insert_nonempty ..) h
  · exact (ld.not_ge hs).elim
  · exact ⟨d,hd,ld⟩

section
variable (p)

lemma tread_nonneg (hr : 0 ≤ r) (x y) : 0 ≤ tread p r x y :=
  le_tread hr fun _ h => h.nonneg

lemma tread_self (hr : 0 ≤ r) (x) : tread p r x x = 0 :=
  ((Trail.refl x).tread_le r).antisymm (tread_nonneg p hr x x)

lemma tread_comm (r x y) : tread p r x y = tread p r y x := by
  apply le_antisymm <;> exact le_tread (tread_le ..) fun _ h => h.symm.tread_le _

lemma tread_triangle (hr : 0 ≤ r) (x y z) :
    tread p r x z ≤ tread p r x y + tread p r y z := by
  rw [← sub_le_iff_le_add]
  refine le_tread (sub_le_self _ (tread_nonneg p hr ..) |>.trans (tread_le ..)) fun d hd => ?_
  rw [sub_le_comm]
  refine le_tread ((sub_le_self _ hd.nonneg).trans (tread_le ..)) fun e he => ?_
  rw [sub_le_iff_le_add, add_comm]
  exact (hd.trans he).tread_le _

lemma tread_step (r i) {z w} (hz : z ∈ patch) (hw : w ∈ patch) :
    tread p r (p i z) (p i w) ≤ dist z w := (Trail.step i hz hw).tread_le r

lemma tread_mono (h : r ≤ s) (x y) : tread p r x y ≤ tread p s x y :=
  le_tread ((tread_le ..).trans h) fun _ h => h.tread_le _

lemma tread_min (h : r ≤ s) (x y) : tread p r x y = min r (tread p s x y) :=
  (le_min (tread_le ..) (tread_mono p h ..)).antisymm <|
    le_tread (min_le_left ..) fun _ h => (min_le_right ..).trans (h.tread_le _)

end

lemma tread_le_of_lt (h : tread p r x y < r) (s) : tread p s x y ≤ tread p r x y :=
  tread_closed_lt _ isClosed_Ici h fun _ g => g.tread_le _

lemma tread_eq_of_lt (h : tread p r x y < r) (h' : tread p r x y < s) :
    tread p s x y = tread p r x y :=
  (tread_le_of_lt h _).antisymm (tread_le_of_lt ((tread_le_of_lt h _).trans_lt h') _)

section FaceLip
variable {X : Type*} [PseudoMetricSpace X] {f : S → X} {L : ℝ≥0}

lemma FaceLip.dist_le_trail (hf : FaceLip L (fun i => f ∘ p i)) (h : Trail p x y d) :
    dist (f x) (f y) ≤ L * d := by
  induction h with
  | refl => simp
  | step i hz hw => exact (hf i).dist_le_mul _ hz _ hw
  | trans _ _ h h' =>
    rw [mul_add]
    exact (dist_triangle ..).trans (add_le_add h h')

lemma FaceLip.dist_le_tread (hf : FaceLip L (fun i => f ∘ p i)) (h : tread p r x y < r) :
    dist (f x) (f y) ≤ L * tread p r x y :=
  tread_closed_lt (fun d => dist (f x) (f y) ≤ L * d)
    (isClosed_le continuous_const (by fun_prop)) h fun _ => hf.dist_le_trail
end FaceLip

/-!
## Transporting a subface

Given a chain of length `d`, transport the three corners by their
correspondence at each seam. This matches the weights to within `2*d`.
Any weight larger than `2*d` at the start must stay strictly positive;
the corresponding corner is therefore at every crossing *on* the seam.
Consequently the subface spanned by all such corners stays identified
throughout the chain.
-/

namespace Mesh

variable {M : Mesh ι} {a b c : ι × ℂ}

def Bridge (M : Mesh ι) (a b : ι × ℂ) (d : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    (∀ j, dist (wt a.2 (σ j)) (wt b.2 j) ≤ 2 * d) ∧
    ∀ u ∈ patch, (∀ j, 0 < wt u j → 2 * d < wt a.2 j) →
      ∃ v ∈ patch, (∀ j, wt v j = wt u (σ j)) ∧ M.Rel (a.1,u) (b.1,v)

lemma Bridge.step (M : Mesh ι) (i z w) : M.Bridge (i,z) (i,w) (dist z w) :=
  ⟨Equiv.refl _, wt_dist_le z w, fun _ hu _ => ⟨_,hu,fun _ => rfl,.refl _⟩⟩

lemma Bridge.nonneg (h : M.Bridge a b d) : 0 ≤ d := by
  obtain ⟨_,g,_⟩ := h
  linarith [dist_nonneg.trans (g 0)]

lemma Bridge.trans (h : M.Bridge a b d) (k : M.Bridge b c e) : M.Bridge a c (d+e) := by
  have he := k.nonneg
  obtain ⟨σ,dc,move⟩ := h
  obtain ⟨τ,dc',move'⟩ := k
  refine ⟨τ.trans σ, fun j => ?_, fun u hu sub => ?_⟩
  · rw [mul_add]
    exact (dist_triangle ..).trans (add_le_add (dc (τ j)) (dc' j))
  obtain ⟨v,hv,vwt,vrel⟩ := move u hu (fun j hj => by linarith [sub j hj])
  have hc (j) (hj : 0 < wt v j) : 2 * e < wt b.2 j := by
    rw [vwt] at hj
    have h := dc j
    rw [Real.dist_eq, abs_le] at h
    linarith [sub _ hj]
  obtain ⟨w,hw,wwt,wrel⟩ := move' v hv hc
  exact ⟨w,hw, fun j => (wwt j).trans (vwt _), vrel.trans wrel⟩

lemma Stitch.bridge (h : M.Stitch a b) : M.Bridge a b 0 := by
  cases h with
  | @side e he t ht =>
    obtain ⟨σ,hσ⟩ := M.wt_side_perm e (M.twin e)
    refine ⟨σ,fun j => by simp [hσ], fun u hu sub => ?_⟩
    have hz : wt u (e.2+2) = 0 := by
      refine le_antisymm (not_lt.mp fun hp => ?_) (wt_nonneg hu _)
      simpa [wt_side_third] using sub _ hp
    rw [M.eq_side (e := e) hz]
    exact ⟨_, M.side_mem _ (one_sub_mem (wt_mem hu _)), hσ _, .side he (wt_mem hu _)⟩

lemma Rel.bridge (h : M.Rel a b) : M.Bridge a b 0 := by
  rw [rel_iff_chain] at h
  induction h with
  | refl => simpa using Bridge.step M a.1 a.2 a.2
  | tail _ h ih => simpa using ih.trans h.bridge

lemma Bridge.zero (h : M.Bridge a b 0) (ha : a.2 ∈ patch) : M.Rel a b := by
  obtain ⟨σ,g,move⟩ := h
  obtain ⟨u,_,w,r⟩ := move _ ha (fun _ h => by simpa)
  have hu : u = b.2 := wt_injective (funext fun j => (w j).trans (by simpa using g j))
  rwa [hu] at r

lemma isClosed_bridge (M : Mesh ι) (a b) : IsClosed {d | M.Bridge a b d} := by
  unfold Bridge
  rw [ofPred_exists]
  refine isClosed_iUnion_of_finite fun σ => ?_
  rw [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)).inter ?_
  rw [ofPred_forall]
  refine isClosed_iInter fun u => ?_
  rw [ofPred_forall]
  refine isClosed_iInter fun _ => ?_
  have imp (P : ℝ → Prop) (Q : Prop) (h : IsOpen {d | P d}) : IsClosed {d | P d → Q} := by
    simp only [imp_iff_not_or, ofPred_or]
    exact h.isClosed_compl.union isClosed_const
  apply imp
  rw [ofPred_forall]
  refine isOpen_iInter_of_finite fun j => ?_
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const

namespace Presents

variable [t : TopologicalSpace S] (hp : M.Presents p)
include hp

lemma trail_bridge (h : Trail p x y d) (ha : a.2 ∈ patch) (hb : b.2 ∈ patch)
    (hx : p a.1 a.2 = x) (hy : p b.1 b.2 = y) : M.Bridge a b d := by
  induction h generalizing a b with
  | refl => exact (hp.inj ha hb (hx.trans hy.symm)).bridge
  | step i hz hw =>
    have h₀ := (hp.inj ha hz hx).bridge
    have h₁ := (hp.inj hw hb hy.symm).bridge
    simpa using (h₀.trans (.step M i _ _)).trans h₁
  | @trans x y z _ _ _ _ ih jh =>
    obtain ⟨k,w,hw,e⟩ := hp.surj y
    exact (ih (b := (k,w)) ha hw hx e).trans (jh hw hb e hy)

lemma bridge_tread {i j z w} (hz : z ∈ patch) (hw : w ∈ patch)
    (h : tread p r (p i z) (p j w) < r) :
    M.Bridge (i,z) (j,w) (tread p r (p i z) (p j w)) :=
  tread_closed_lt _ (M.isClosed_bridge ..) h (fun _ g => hp.trail_bridge g hz hw rfl rfl)

lemma tread_sep (hr : 0 < r) (h : tread p r x y = 0) : x = y := by
  obtain ⟨i,z,hz,rfl⟩ := hp.surj x
  obtain ⟨j,w,hw,rfl⟩ := hp.surj y
  have g := hp.bridge_tread hz hw (h.trans_lt hr)
  rw [h] at g
  exact hp.fits.rel (g.zero hz)

/-- Use `metric` if starting from an already given (Hausdorff) presentation. -/
@[implicit_reducible] def rawMetric (hp : M.Presents p) (hr : 0 < r) : MetricSpace S where
  dist := tread p r
  dist_self := tread_self p hr.le
  dist_comm := tread_comm p r
  dist_triangle := tread_triangle p hr.le
  eq_of_dist_eq_zero := hp.tread_sep hr

lemma raw (hr : 0 < r) :
    @Presents _ M _ (hp.rawMetric hr).toUniformSpace.toTopologicalSpace p := by
  refine @Presents.mk _ _ _ (hp.rawMetric hr).toUniformSpace.toTopologicalSpace _
    (fun i => ?_) hp.fits hp.surj hp.inj
  let := hp.rawMetric hr
  apply LipschitzOnWith.continuousOn (K := 1)
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  change tread p r _ _ ≤ _
  simpa using tread_step p r i hz hw

lemma topo_le [Finite ι] [T2Space S]
    {t' : TopologicalSpace S} (hp' : @Presents _ M _ t' p) : t ≤ t' :=
  continuous_id_iff_le.mp <|
    (@continuous_iff _ _ _ t _ _ hp _ _ t' id).mpr (fun i => hp'.continuous i)

lemma topo [Finite ι] [T2Space S] (hr : 0 < r) :
    t = (hp.rawMetric hr).toUniformSpace.toTopologicalSpace :=
  le_antisymm (hp.topo_le (hp.raw hr)) (@topo_le _ _ _ _
    (hp.rawMetric hr).toUniformSpace.toTopologicalSpace (hp.raw hr) _ _ _ hp)

/-- A compatible metric, definitionally `tread p r`. -/
@[implicit_reducible]
def metric [Finite ι] [T2Space S] (hp : M.Presents p) (hr : 0 < r) : MetricSpace S :=
  (hp.rawMetric hr).replaceTopology (hp.topo hr)

lemma metric_dist [Finite ι] [T2Space S] (hr : 0 < r) : (hp.metric hr).dist = tread p r := rfl

end Presents

/-! ## Existence -/

/-- Any gluing data has a Hausdorff presentation. -/
lemma exists_presents (M : Mesh ι) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
      (p : ι → ℂ → S), M.Presents p := by
  classical
  let s : Setoid (ι × patch) :=
    ⟨fun a b => M.Rel (a.1,a.2) (b.1,b.2), ⟨fun _ => .refl _, Rel.symm, Rel.trans⟩⟩
  let Q := Quotient s
  let q := Quotient.mk s
  let p : ι → ℂ → Q := fun i z =>
    q (i, if hz : z ∈ patch then ⟨z,hz⟩ else ⟨0,zero_mem_patch⟩)
  have apply (i z) (hz : z ∈ patch) : p i z = q (i,⟨z,hz⟩) := by simp [p,hz]
  let : TopologicalSpace Q := ⊤
  have hp : M.Presents p := by
    refine ⟨fun _ => continuous_top.continuousOn, ?_, ?_, ?_⟩
    · intro e he t ht
      rw [apply _ _ (M.side_mem _ ht), apply _ _ (M.side_mem _ (one_sub_mem ht))]
      exact Quotient.sound (Rel.side he ht)
    · intro x
      obtain ⟨⟨i,z⟩,rfl⟩ := Quotient.exists_rep x
      exact ⟨i,z,z.property, apply i z z.property⟩
    · intro i z j w hz hw h
      rw [apply _ _ hz, apply _ _ hw] at h
      exact Quotient.exact h
  exact ⟨Q,(hp.rawMetric one_pos).toUniformSpace.toTopologicalSpace,inferInstance,p,hp.raw one_pos⟩

end Mesh

lemma Trail.propagate {P : S → ℝ → Prop} {R : ℝ}
    (step : ∀ i, ∀ z ∈ patch, ∀ w ∈ patch, ∀ c : ℝ, c + dist z w < R →
      P (p i z) c → P (p i w) (c + dist z w))
    (h : Trail p x y d) (px : P x 0) (hd : d < R) : P y d := by
  suffices ∀ c : ℝ, c + d < R → P x c → P y (c + d) by
    simpa using this 0 (by simpa) px
  clear px hd
  induction h with
  | refl => simp
  | step i hz hw => exact step i _ hz _ hw
  | trans _ h ih jh =>
    intro c hc px
    rw [← add_assoc] at hc ⊢
    exact jh _ hc (ih c (by linarith [h.nonneg]) px)

namespace Mesh.Presents
variable [TopologicalSpace S] {M : Mesh ι} (hp : M.Presents p)
include hp

/-- A closed ball contained in one open face in face coordinates
is also an exact tread ball. -/
lemma lift_closedBall (hr : 0 < r) {z i} (h : closedBall z s ⊆ interior patch)
    (hs : s < r) (hx : tread p r (p i z) x ≤ s) :
    ∃ w ∈ closedBall z s, p i w = x := by
  have hs0 := (tread_nonneg p hr.le _ _).trans hx
  have hz := h (mem_closedBall_self hs0)
  obtain ⟨b, hb, hb'⟩ := (isCompact_patch.inter_right isOpen_interior.isClosed_compl).exists_isMinOn
    ⟨edge 0 0, edge_mem _ (left_mem_Icc.mpr zero_le_one), edge_notMem_interior _ _⟩
    (f := fun w => dist w z) (by fun_prop)
  have sR : s < dist b z := lt_of_not_ge fun g => hb.2 (h g)
  have inside (w) (hw : w ∈ patch) (g : dist w z < dist b z) : w ∈ interior patch := by
    by_contra no
    exact g.not_ge (hb' ⟨hw,no⟩)
  obtain ⟨j,w,hw,e⟩ := hp.surj x
  let C (d : ℝ) := dist b z ≤ d ∨ (j = i ∧ dist w z ≤ d)
  suffices C (tread p r (p i z) x) by
    obtain hh | ⟨rfl,hh⟩ := this
    · exact (sR.not_ge (hh.trans hx)).elim
    · exact ⟨w,hh.trans hx,e⟩
  refine tread_closed_lt C (isClosed_Ici.union (isClosed_const.inter isClosed_Ici))
    (hx.trans_lt hs) ?_
  intro d trail
  rcases le_or_gt (dist b z) d with hd|hd
  · exact .inl hd
  let P (y) (d) := ∃ v ∈ interior patch, p i v = y ∧ dist v z ≤ d
  suffices P x d by
    obtain ⟨v,hv,ev,dv⟩ := this
    obtain ⟨rfl,rfl⟩ := hp.eq_of_mem_interior hv hw (ev.trans e.symm)
    exact .inr ⟨rfl,dv⟩
  refine trail.propagate ?_ ⟨z,hz,rfl,by simp⟩ hd
  rintro k u hu v hv c bound ⟨u',hu',eu,du⟩
  obtain ⟨rfl,he⟩ := hp.eq_of_mem_interior hu' hu eu
  subst u'
  have dv : dist v z ≤ c + dist u v := by
    linarith [dist_triangle v u z, dist_comm u v]
  exact ⟨v,inside v hv (dv.trans_lt bound), rfl, dv⟩

end Mesh.Presents

lemma Trail.split (h : Trail p x y d) (hs : 0 ≤ s) (hs' : s ≤ d) :
    ∃ z, Trail p x z s ∧ Trail p z y (d - s) := by
  induction h generalizing s with
  | refl =>
    obtain rfl := hs'.antisymm hs
    rw [sub_self]
    exact ⟨_,.refl _,.refl _⟩
  | @step i z w hz hw =>
    obtain ⟨v,hv,rfl⟩ := (convex_segment (𝕜 := ℝ) z w).isPreconnected.intermediate_value
      (left_mem_segment ..) (right_mem_segment ..) (f := dist z) (by fun_prop)
      (show s ∈ Icc (dist z z) (dist z w) from ⟨by simpa, hs'⟩)
    have h := convex_patch.segment_subset hz hw hv
    rw [← dist_add_dist_of_mem_segment hv, add_sub_cancel_left]
    exact ⟨_,.step i hz h,.step i h hw⟩
  | @trans _ _ _ a b ta tb ih jh =>
    rcases le_total s a with h|h
    · obtain ⟨z,t,t'⟩ := ih hs h
      rw [show a+b-s = a-s+b by ring]
      exact ⟨z,t,t'.trans tb⟩
    · obtain ⟨z,t,t'⟩ := jh (sub_nonneg.mpr h) (by linarith)
      rw [show a+b-s = b-(s-a) by ring]
      exact ⟨z,by simpa using ta.trans t,t'⟩

namespace Mesh

variable {M : Mesh ι} {n : ℕ}

/-- Faces meeting the given face at a vertex. -/
def neighbors (M : Mesh ι) (i : ι) : Set ι :=
  ⋃ k, Prod.fst '' {e : Edge ι | M.Rel (i,corner k) (e.1,corner e.2)}

lemma Bridge.neighbor {i j z w} (h : M.Bridge (i,z) (j,w) d) (hd : d < 1/6) :
    j ∈ M.neighbors i := by
  obtain ⟨k,hk⟩ : ∃ k, 2*d < wt z k := by
    by_contra! no
    linarith [no 0, no (0+1), no (0+2), wt_add z 0]
  obtain ⟨σ,_,mv⟩ := h
  have sub (l) (hl : 0 < wt (corner k) l) : 2*d < wt z l := by
    rw [wt_corner] at hl
    split at hl
    · subst l; exact hk
    · exact (lt_irrefl _ hl).elim
  obtain ⟨v,hv,w,r⟩ := mv _ (corner_mem k) sub
  have e : v = corner (σ.symm k) := (eq_corner_iff hv).mpr (by simp [w])
  rw [e] at r
  exact mem_iUnion.mpr ⟨k,(j,σ.symm k),r,rfl⟩

lemma ncard_union_bound {κ X : Type*} [Finite κ] (s : κ → Set X)
    (h : ∀ i, (s i).ncard ≤ n) :
    (⋃ i, s i).ncard ≤ Nat.card κ * n := by
  let := Fintype.ofFinite κ
  refine (ncard_iUnion_le_of_fintype _).trans ?_
  simpa [Nat.card_eq_fintype_card] using
    Finset.univ.sum_le_card_nsmul _ n (fun i _ => h i)

lemma Bounded.neighbors [Finite ι] (h : M.Bounded n) (i) :
    (M.neighbors i).ncard ≤ 3*n := by
  rw [← Nat.card_fin 3]
  exact ncard_union_bound _ (fun _ => (ncard_image_le (toFinite _)).trans (h _))

namespace Presents

variable [Finite ι] [TopologicalSpace S] (hp : M.Presents p)

def reached (p : ι → ℂ → S) (x : S) (r : ℝ) : Set ι :=
  {i | ∃ z ∈ patch, ∃ d ≤ r, Trail p x (p i z) d}

include hp

lemma ncard_reached (hb : M.Bounded n) (x : S) (k : ℕ) :
    (reached p x (((k:ℝ)+1)/8)).ncard ≤ (3*n)^(k+1) := by
  induction k with
  | zero =>
    obtain ⟨i,z,hz,rfl⟩ := hp.surj x
    rw [pow_one]
    refine le_trans (ncard_le_ncard ?_) (hb.neighbors i)
    rintro j ⟨w,hw,d,hd,t⟩
    exact (hp.trail_bridge (a := (i,z)) (b := (j,w)) t hz hw rfl rfl).neighbor
      (hd.trans_lt (by norm_num))
  | succ k ih =>
    let B := reached p x (((k:ℝ)+1)/8)
    have g := ncard_union_bound (fun i : B => M.neighbors i) (fun i => hb.neighbors i)
    rw [Nat.card_coe_set_eq] at g
    rw [pow_succ]
    refine (ncard_le_ncard ?_).trans (g.trans (Nat.mul_le_mul_right _ ih))
    rintro j ⟨w,hw,d,hd,t⟩
    let s := min d (((k:ℝ)+1)/8)
    obtain ⟨y,ty,t'⟩ := t.split (s := s) (le_min t.nonneg (by positivity)) (min_le_left ..)
    obtain ⟨i,z,hz,rfl⟩ := hp.surj y
    have hi : i ∈ B := ⟨z,hz,s,min_le_right ..,ty⟩
    refine mem_iUnion.mpr ⟨⟨i,hi⟩,
      (hp.trail_bridge (a := (i,z)) (b := (j,w)) t' hz hw rfl rfl).neighbor ?_⟩
    rw [sub_lt_comm]
    push_cast at hd
    exact lt_min (by linarith) (by linarith)

lemma ncard_faces (hb : M.Bounded n) (hs : s < r) (x : S) :
    {i | ∃ z ∈ patch, tread p r x (p i z) ≤ s}.ncard ≤ (3*n)^(⌈8*s⌉₊+1) := by
  refine (ncard_le_ncard ?_).trans (hp.ncard_reached hb x _)
  rintro i ⟨z,hz,h⟩
  have ht : s < min r (((⌈8*s⌉₊:ℝ)+1)/8) :=
    lt_min hs (by linarith [Nat.le_ceil (8*s)])
  obtain ⟨d,t,h'⟩ := exists_trail (h.trans_lt ht) (min_le_left ..)
  exact ⟨z,hz,d,h'.le.trans (min_le_right ..),t⟩

end Presents

end Mesh

section
variable {X : Type*} [PseudoMetricSpace X] {L : ℝ≥0} {f : S → X}

/-- Facewise Lipschitz = Lipschitz in the reference (untruncated chain) metric. -/
lemma faceLip_iff :
    FaceLip L (fun i => f ∘ p i) ↔
    ∀ x y d, Trail p x y d → dist (f x) (f y) ≤ L * d :=
  ⟨fun h _ _ _ => h.dist_le_trail,
   fun h i => LipschitzOnWith.of_dist_le_mul fun _ hz _ hw => h _ _ _ (.step i hz hw)⟩

lemma FaceLip.congr {f g : ι → ℂ → X} (h : FaceLip L f) (e : ∀ i, EqOn (f i) (g i) patch) :
    FaceLip L g := by
  intro i z hz w hw
  rw [← e i hz, ← e i hw]
  exact h i hz hw

variable [PseudoMetricSpace S]

lemma faceLip_one (hd : dist = tread p r) : FaceLip 1 p := fun i =>
  LipschitzOnWith.of_dist_le_mul fun z hz w hw => by simpa [hd] using tread_step p r i hz hw

lemma FaceLip.locallyLipschitz (hf : FaceLip L (fun i => f ∘ p i))
    (hr : 0 < r) (hd : dist = tread p r) : LocallyLipschitz f := by
  intro x
  refine ⟨L,ball x (r/2), ball_mem_nhds _ (by positivity), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  rw [hd]
  refine hf.dist_le_tread ?_
  rw [← hd]
  linarith [mem_ball.mp hy, mem_ball.mp hz, dist_triangle y x z, dist_comm x z]

lemma exists_faceLip_iff [CompactSpace S] (hr : 0 < r) (hd : dist = tread p r) :
    (∃ L, FaceLip L (fun i => f ∘ p i)) ↔ ∃ K, LipschitzWith K f := by
  constructor
  · rintro ⟨_,hf⟩
    have h := locallyLipschitzOn_univ.mpr (hf.locallyLipschitz hr hd)
    simpa only [lipschitzOnWith_univ] using h.exists_lipschitzOnWith_of_compact isCompact_univ
  · rintro ⟨K,h⟩
    exact ⟨K*1, fun i => h.comp_lipschitzOnWith (faceLip_one hd i)⟩

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
