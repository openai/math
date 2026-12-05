module

public import OAI.Yamabe.Manifolds.Form.Pullback
public import OAI.Yamabe.Manifolds.Alternating.ScalarWedge
public import OAI.Yamabe.Manifolds.Alternating.Leibniz

namespace OAI

/-!
# Exterior products
-/

public section
noncomputable section

open Filter Topology Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X Y E F U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [Space X]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  {p q : ℕ} {n : ℕ∞} {s : Set X} {x : X}

local notation "ap" => ContinuousLinearMap.id ℝ _

section Bundle

variable {α : X → Alternating E U p} {β : X → Alternating E V q} {L : X → U →L[ℝ] V →L[ℝ] W}

@[jet] lemma SmoothWithin.alt_wedge
    (hL : SmoothWithin n L s x) (hα : SmoothWithin n α s x) (hβ : SmoothWithin n β s x) :
    SmoothWithin n (fun y => Alternating.wedge (L y) (α y) (β y)) s x :=
  ((hL.clm (Alternating.wedgeLL (E := E) (m := p) (n := q))).clm_apply hα).clm_apply hβ

@[jet] lemma SmoothWithin.alt_scalarWedge {a : X → Alternating E ℝ p}
    (ha : SmoothWithin n a s x) (hβ : SmoothWithin n β s x) :
    SmoothWithin n (fun y => Alternating.scalarWedge (a y) (β y)) s x :=
  (ha.clm (Alternating.scalarWedgeL (V := V) (n := q))).clm_apply hβ

namespace Bundle

variable {P : VectorBundle X E} {R : VectorBundle X U} {S : VectorBundle X V} {T : VectorBundle X W}

lemma SmoothSectionWithin.alternatingTensors_wedge
    (hL : (R.hom (S.hom T)).SmoothSectionWithin n L s x)
    (hα : (P.alternatingTensors R p).SmoothSectionWithin n α s x) (hβ : (P.alternatingTensors S q).SmoothSectionWithin n β s x) :
    (P.alternatingTensors T (p+q)).SmoothSectionWithin n (fun y => Alternating.wedge (L y) (α y) (β y)) s x := by
  rw [smoothSectionWithin_alternatingTensors_iff] at hα hβ ⊢
  refine (hL.smoothWithin.alt_wedge hα hβ).congr_of_insert (fun y _ => ?_)
  rw [Alternating.pull_wedge]
  apply Alternating.map_wedge_map
  intro u v
  simp

@[jet] lemma SmoothSectionWithin.alternatingTensors_wedge_one
    (hα : (P.alternatingTensors 1 p).SmoothSectionWithin n α s x) (hβ : (P.alternatingTensors 1 q).SmoothSectionWithin n β s x)
    (hL : SmoothWithin n L s x) :
    (P.alternatingTensors 1 (p+q)).SmoothSectionWithin n (fun y => Alternating.wedge (L y) (α y) (β y)) s x :=
  SmoothSectionWithin.alternatingTensors_wedge (L := L) (R := 1) (S := 1) hL hα hβ

lemma SmoothSectionWithin.alternatingTensors_wedge_apply {α : X → Alternating E (V →L[ℝ] W) p}
    (hα : (P.alternatingTensors (S.hom T) p).SmoothSectionWithin n α s x) (hβ : (P.alternatingTensors S q).SmoothSectionWithin n β s x) :
    (P.alternatingTensors T (p+q)).SmoothSectionWithin n (fun y => Alternating.wedge ap (α y) (β y)) s x :=
  SmoothSectionWithin.alternatingTensors_wedge smoothSectionWithin_clm_id hα hβ

@[jet] lemma SmoothSectionWithin.alternatingTensors_scalarWedge {a : X → Alternating E ℝ p}
    (ha : (P.alternatingTensors 1 p).SmoothSectionWithin n a s x) (hβ : (P.alternatingTensors S q).SmoothSectionWithin n β s x) :
    (P.alternatingTensors S (p+q)).SmoothSectionWithin n (fun y => Alternating.scalarWedge (a y) (β y)) s x := by
  rw [smoothSectionWithin_alternatingTensors_one_iff] at ha
  rw [smoothSectionWithin_alternatingTensors_iff] at hβ ⊢
  simp only [Alternating.pull_scalarWedge, Alternating.map_scalarWedge]
  exact ha.alt_scalarWedge hβ

end Bundle
end Bundle

namespace Bundle

variable {G : Type*} {Q : Bundle X G} {α : X → Alternating E U p} {β : X → Alternating E V q}
  {P : VectorBundle X E}

lemma SmoothSectionWithin.alternatingTensors_map_equivariant {ρ : G → (U ≃L[ℝ] U)}
    (hα : (P.alternatingTensors (Q.push ρ) p).SmoothSectionWithin n α s x)
    (σ : G → (V ≃L[ℝ] V)) (L : U →L[ℝ] V) (hL : ∀ g u, L (ρ g u) = σ g (L u)) :
    (P.alternatingTensors (Q.push σ) p).SmoothSectionWithin n (fun y => Alternating.map L (α y)) s x :=
  SmoothSectionWithin.alternatingTensors_map (smoothSectionWithin_intertwiner (fun y => hL (Q.frame x y))) hα

lemma SmoothSectionWithin.alternatingTensors_wedge_equivariant {ρ : G → (U ≃L[ℝ] U)}
    {σ : G → (V ≃L[ℝ] V)}
    (hα : (P.alternatingTensors (Q.push ρ) p).SmoothSectionWithin n α s x) (hβ : (P.alternatingTensors (Q.push σ) q).SmoothSectionWithin n β s x)
    (τ : G → (W ≃L[ℝ] W)) (L : U →L[ℝ] V →L[ℝ] W)
    (hL : ∀ g u v, L (ρ g u) (σ g v) = τ g (L u v)) :
    (P.alternatingTensors (Q.push τ) (p+q)).SmoothSectionWithin n (fun y => Alternating.wedge L (α y) (β y)) s x :=
  SmoothSectionWithin.alternatingTensors_wedge (smoothSectionWithin_intertwiner₂ (fun y => hL (Q.frame x y))) hα hβ

end Bundle

open Bundle

variable [Model X E] [RegularModel X 1] {α : Form X U p} {β : Form X V q}

private lemma diff_bilin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) {a : X → U} {b : X → V}
    (ha : SmoothWithin 1 a s x) (hb : SmoothWithin 1 b s x) (L : U →L[ℝ] V →L[ℝ] W) :
    diffWithin (fun y => L (a y) (b y)) s x =
      L.flip (b x) ∘L diffWithin a s x + L (a x) ∘L diffWithin b s x := by
  have ha' : HasFDerivWithinAt (a ∘ inverseCoord x) (diffWithin a s x)
      (leafTargetOn x s) (coord x x) := ha.hasFDerivWithinAt_inChart
  have hb' : HasFDerivWithinAt (b ∘ inverseCoord x) (diffWithin b s x)
      (leafTargetOn x s) (coord x x) := hb.hasFDerivWithinAt_inChart
  have h := (L.hasFDerivAt.comp_hasFDerivWithinAt _ ha').clm_apply hb'
  simp only [Function.comp_apply, inverseCoord_coord_self] at h
  rw [add_comm]
  exact diffWithin_eq (hs.uniqueDiffWithinLeaf hx) h

lemma exteriorDerivativeWithin_wedge (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 1 α s x) (hβ : (forms 1 q).SmoothSectionWithin 1 β s x)
    (L : U →L[ℝ] V →L[ℝ] W) :
    exteriorDerivativeWithin (fun y => Alternating.wedge L (α y) (β y)) s x =
      Alternating.castDegree (add_right_comm p 1 q) (Alternating.wedge L (exteriorDerivativeWithin α s x) (β x)) +
      (-1 : ℝ)^p • Alternating.wedge L (α x) (exteriorDerivativeWithin β s x) := by
  have h : Form.toContinuousMap (fun y => Alternating.wedge L (α y) (β y)) x =
      fun y => Alternating.wedgeL L (α.toContinuousMap x y) (β.toContinuousMap x y) :=
    funext fun y => Alternating.pull_wedge _ L (α y) (β y)
  rw [smoothSectionWithin_forms_one_iff] at hα hβ
  rw [exteriorDerivativeWithin_eq, exteriorDerivativeWithin_eq, exteriorDerivativeWithin_eq, h, diff_bilin hx hs hα hβ,
      Form.toContinuousMap_self, Form.toContinuousMap_self,
      ContinuousAlternatingMap.alternatizeUncurryFin_add,
      Alternating.alternatingUncurry_wedge_left, Alternating.alternatingUncurry_wedge_right]

lemma exteriorDerivativeWithin_map_bilinear (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) {f : X → U}
    (hf : SmoothWithin 1 f s x) (hβ : (forms 1 q).SmoothSectionWithin 1 β s x)
    (L : U →L[ℝ] V →L[ℝ] W) :
    exteriorDerivativeWithin (fun y => Alternating.map (L (f y)) (β y)) s x =
      Alternating.castDegree (Nat.add_comm 1 q)
        (Alternating.wedge L (Alternating.of1 (diffWithin f s x)) (β x)) +
      Alternating.map (L (f x)) (exteriorDerivativeWithin β s x) := by
  have hf₀ : (forms 1 0).SmoothSectionWithin 1 (fun y => Alternating.of0 (f y)) s x := smoothSectionWithin_alternatingTensors_of0_iff.mpr hf
  have h := exteriorDerivativeWithin_wedge hx hs hf₀ hβ L
  rw [exteriorDerivativeWithin_of0 hx hs] at h
  simp only [Alternating.wedge_deg0_left, Alternating.to0_of0, pow_zero, one_smul, exteriorDerivativeWithin_castDegree] at h
  have h' := congrArg (Alternating.castDegree (congrArg Nat.succ (Nat.zero_add q))) h
  simpa only [Alternating.castDegree_add, Alternating.castDegree_castDegree, Alternating.castDegree_rfl] using h'

lemma exteriorDerivativeWithin_map (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) {f : X → U →L[ℝ] V}
    (hf : SmoothWithin 1 f s x) (hα : (forms 1 p).SmoothSectionWithin 1 α s x) :
    exteriorDerivativeWithin (fun y => Alternating.map (f y) (α y)) s x =
      Alternating.map (f x) (exteriorDerivativeWithin α s x) +
      Alternating.castDegree (Nat.add_comm 1 p)
        (Alternating.wedge ap (Alternating.of1 (diffWithin f s x)) (α x)) := by
  rw [add_comm (Alternating.map _ _)]
  exact exteriorDerivativeWithin_map_bilinear hx hs hf hα ap

lemma exteriorDerivativeWithin_scalarWedge (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) {α : Form X ℝ p}
    (hα : (forms 1 p).SmoothSectionWithin 1 α s x) (hβ : (forms 1 q).SmoothSectionWithin 1 β s x) :
    exteriorDerivativeWithin (fun y => Alternating.scalarWedge (α y) (β y)) s x =
      Alternating.castDegree (add_right_comm p 1 q) (Alternating.scalarWedge (exteriorDerivativeWithin α s x) (β x)) +
      (-1 : ℝ)^p • Alternating.scalarWedge (α x) (exteriorDerivativeWithin β s x) :=
  exteriorDerivativeWithin_wedge hx hs hα hβ (ContinuousLinearMap.lsmul ℝ ℝ)

lemma exteriorDerivativeWithin_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) {c : X → ℝ}
    (hc : SmoothWithin 1 c s x) (hα : (forms 1 p).SmoothSectionWithin 1 α s x) :
    exteriorDerivativeWithin (fun y => c y • α y) s x =
      Alternating.castDegree (Nat.add_comm 1 p)
        (Alternating.scalarWedge (Alternating.of1 (diffWithin c s x)) (α x)) + c x • exteriorDerivativeWithin α s x :=
  exteriorDerivativeWithin_map_bilinear hx hs hc hα (ContinuousLinearMap.lsmul ℝ ℝ)

lemma exteriorDerivative_wedge
    (hα : (forms 1 p).SmoothSectionAt 1 α x) (hβ : (forms 1 q).SmoothSectionAt 1 β x)
    (L : U →L[ℝ] V →L[ℝ] W) :
    exteriorDerivative (fun y => Alternating.wedge L (α y) (β y)) x =
      Alternating.castDegree (add_right_comm p 1 q) (Alternating.wedge L (exteriorDerivative α x) (β x)) +
      (-1 : ℝ)^p • Alternating.wedge L (α x) (exteriorDerivative β x) :=
  exteriorDerivativeWithin_wedge (mem_univ x) uniqueDiffOnLeaves_univ hα hβ L

lemma exteriorDerivative_map {f : X → U →L[ℝ] V}
    (hf : SmoothAt 1 f x) (hα : (forms 1 p).SmoothSectionAt 1 α x) :
    exteriorDerivative (fun y => Alternating.map (f y) (α y)) x =
      Alternating.map (f x) (exteriorDerivative α x) +
      Alternating.castDegree (Nat.add_comm 1 p)
        (Alternating.wedge ap (Alternating.of1 (diff f x)) (α x)) :=
  exteriorDerivativeWithin_map (mem_univ x) uniqueDiffOnLeaves_univ hf hα

lemma exteriorDerivative_scalarWedge {α : Form X ℝ p}
    (hα : (forms 1 p).SmoothSectionAt 1 α x) (hβ : (forms 1 q).SmoothSectionAt 1 β x) :
    exteriorDerivative (fun y => Alternating.scalarWedge (α y) (β y)) x =
      Alternating.castDegree (add_right_comm p 1 q) (Alternating.scalarWedge (exteriorDerivative α x) (β x)) +
      (-1 : ℝ)^p • Alternating.scalarWedge (α x) (exteriorDerivative β x) :=
  exteriorDerivativeWithin_scalarWedge (mem_univ x) uniqueDiffOnLeaves_univ hα hβ

lemma exteriorDerivative_smul {c : X → ℝ}
    (hc : SmoothAt 1 c x) (hα : (forms 1 p).SmoothSectionAt 1 α x) :
    exteriorDerivative (fun y => c y • α y) x =
      Alternating.castDegree (Nat.add_comm 1 p)
        (Alternating.scalarWedge (Alternating.of1 (diff c x)) (α x)) + c x • exteriorDerivative α x :=
  exteriorDerivativeWithin_smul (mem_univ x) uniqueDiffOnLeaves_univ hc hα

end Yamabe.Manifolds

end

end

end OAI
