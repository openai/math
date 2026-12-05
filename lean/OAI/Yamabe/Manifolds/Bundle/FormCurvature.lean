module

public import OAI.Yamabe.Manifolds.Bundle.CovariantExterior
public import OAI.Yamabe.Manifolds.Bundle.ConnectionTransport
public import OAI.Yamabe.Manifolds.Bundle.Curvature

namespace OAI

/-!
# Covariant exterior derivative: frames and curvature

Includes Bianchi's identity.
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
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  {p q : ℕ} {n : ℕ∞} {s : Set X} {x : X}
local notation "ap" => ContinuousLinearMap.id ℝ _

namespace Bundle

section Frame

variable [RegularModel X 1] [CompleteSpace U] {P Q : VectorBundle X U} {α : Form X U p}

@[aos A]
lemma covariantExteriorWithin_gaugeWithin (A : VectorConnection X U) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {g : X → U ≃L[ℝ] U} (hg : P.SmoothBundleMapWithin Q 1 g s x)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) :
    Q.covariantExteriorWithin (P.gaugeWithin Q g A s)
        (fun y => Alternating.map (g y).toContinuousLinearMap (α y)) s x =
      Alternating.map (g x).toContinuousLinearMap (P.covariantExteriorWithin A α s x) :=
  covariantExteriorWithin_map_of_parallel hx hs hP hQ hg.smoothSectionWithin
    (covariantDerivativeWithin_gaugeWithin_eq_zero hx hs hP hQ hg) hα

@[aos A]
lemma covariantExteriorWithin_frame (A : VectorConnection X U) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1)
    {g : X → U ≃L[ℝ] U} (hg : P.SmoothFrameWithin 1 g s x)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) :
    Alternating.map (g x).symm.toContinuousLinearMap (P.covariantExteriorWithin A α s x) =
      covariantExteriorWithin 1 (P.potentialWithin g A s)
        (fun y => Alternating.map (g y).symm.toContinuousLinearMap (α y)) s x :=
  (covariantExteriorWithin_gaugeWithin A hx hs hP rfl hg.smoothBundleMapWithin.inv hα).symm

@[aos A]
lemma covariantExteriorWithin_normal {A : VectorConnection X U} (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1)
    {g : X → U ≃L[ℝ] U} (hg : P.SmoothFrameWithin 1 g s x) (hgx : g x = 1) (hz : P.potentialWithin g A s x = 0)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) :
    P.covariantExteriorWithin A α s x =
      exteriorDerivativeWithin (fun y => Alternating.map (g y).symm.toContinuousLinearMap (α y)) s x := by
  have h := covariantExteriorWithin_frame A hx hs hP hg hα
  rw [hgx, covariantExteriorWithin_trivial, hz, Alternating.of1_zero, Alternating.wedge_zero_left, Alternating.castDegree_zero, add_zero] at h
  exact h

end Frame

@[aos A]
lemma covariantExteriorWithin_transportWithin [RegularModel X 1] {P : VectorBundle X U}
    {Q : VectorBundle X V} {α : Form X U p}
    (A : VectorConnection X U) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {u : X → U ≃L[ℝ] V}
    (hu : (P.hom Q).SmoothSectionWithin 1 (fun y => (u y).toContinuousLinearMap) s x)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) :
    Q.covariantExteriorWithin (P.transportWithin Q u A s) (fun y => Alternating.map (u y).toContinuousLinearMap (α y)) s x =
      Alternating.map (u x).toContinuousLinearMap (P.covariantExteriorWithin A α s x) :=
  covariantExteriorWithin_map_of_parallel hx hs hP hQ hu covariantDerivativeWithin_transportWithin_zero hα

local instance regular_two_as_sum [RegularModel X 2] : RegularModel X (1+1) := inferInstanceAs (RegularModel X 2)
local instance regular_three_as_sum [RegularModel X 3] : RegularModel X (1+1+1) := inferInstanceAs (RegularModel X 3)
local instance regular_three_as_succ [RegularModel X 3] : RegularModel X (2+1) := inferInstanceAs (RegularModel X 3)

section Square

variable [RegularModel X 2] [CompleteSpace U] {P : VectorBundle X U}
  {A : VectorConnection X U} {α : Form X U p}

lemma eventually_covariantExteriorWithin_frame (A : VectorConnection X U) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x)
    {g : X → U ≃L[ℝ] U} (hg : P.SmoothFrameWithin 1 g s x)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) :
    (fun y => Alternating.map (g y).symm.toContinuousLinearMap (P.covariantExteriorWithin A α s y))
      =ᶠ[𝓝[s] x]
      (covariantExteriorWithin 1 (P.potentialWithin g A s)
        (fun y => Alternating.map (g y).symm.toContinuousLinearMap (α y)) s) := by
  filter_upwards [eventually_mem_nhdsWithin, hP.eventually, hg.eventually hP,
                  hα.eventually (hP.forms p)] with y hy hP' hg' hα'
  exact covariantExteriorWithin_frame A hy hs hP'.1 hg' hα'

@[aos, jet] lemma SmoothSectionWithin.covariantExteriorWithin [RegularModel X (n+1)]
    (hα : (P.forms p).SmoothSectionWithin (n+1) α s x) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hA : P.SmoothConnectionWithin n A s x) :
    (P.forms (p+1)).SmoothSectionWithin n (P.covariantExteriorWithin A α s) s x := by
  rw [smoothSectionWithin_form_frame_iff]
  have h := eventually_covariantExteriorWithin_frame A hs hP smoothFrameWithin_frame (hα.of_le le_add_self)
  let a := P.potentialWithin (P.frame x) A s
  have ha : ((tangentBundle X).hom 1).SmoothSectionWithin n a s x := hA
  have hw := ha.alternatingTensors_of1.alternatingTensors_wedge_one (hα.form_frame.of_le (self_le_add_right _ _))
    (smoothWithin_const (y := ContinuousLinearMap.id ℝ _))
  exact ((hα.form_frame.exteriorDerivativeWithin hx hs).add (hw.alternatingTensors_castDegree (Nat.add_comm 1 p))).congr_of_eventuallyEq_of_mem
    h hx

private lemma square_normal (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hA : ((tangentBundle X).hom 1).SmoothSectionWithin 1 A s x) (hz : A x = 0)
    (hα : (forms 1 p).SmoothSectionWithin 2 α s x) :
    exteriorDerivativeWithin (covariantExteriorWithin 1 A α s) s x =
      Alternating.castDegree (Nat.add_comm 2 p)
        (Alternating.wedge ap (curvatureWithin (1 : VectorBundle X U) A s x) (α x)) := by
  have ha := hA.alternatingTensors_of1
  have hα' := hα.of_le (show (1:ℕ∞) ≤ 2 by decide)
  have hw := ha.alternatingTensors_wedge_one hα'
    (smoothWithin_const (y := ContinuousLinearMap.id ℝ _))
  rw [one_curvatureWithin]
  simp only [show covariantExteriorWithin 1 A α s = _ from funext (covariantExteriorWithin_trivial A α s)]
  rw [exteriorDerivativeWithin_add hx hs (hα.exteriorDerivativeWithin (n := 1) hx hs) (hw.alternatingTensors_castDegree (Nat.add_comm 1 p)),
      exteriorDerivativeWithin_exteriorDerivativeWithin hx hs hα, zero_add,
      exteriorDerivativeWithin_castDegree, exteriorDerivativeWithin_wedge hx hs ha hα',
      hz, Alternating.of1_zero, Alternating.wedge_zero_left, smul_zero, add_zero,
      Alternating.castDegree_castDegree, Alternating.wedge_zero_left, smul_zero, add_zero]

@[aos A]
lemma covariantExteriorWithin_covariantExteriorWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    (hα : (P.forms p).SmoothSectionWithin 2 α s x) :
    P.covariantExteriorWithin A (P.covariantExteriorWithin A α s) s x =
      Alternating.castDegree (Nat.add_comm 2 p) (Alternating.wedge ap (P.curvatureWithin A s x) (α x)) := by
  obtain ⟨g,hg,hgx,hz⟩ := P.normal_frame 2 hx hs hP.1 A
  have h12 : (1:ℕ∞) ≤ 2 := by decide
  rw [covariantExteriorWithin_normal hx hs hP.1 (hg.of_le h12) hgx hz
        (hα.covariantExteriorWithin (n := 1) hx hs (hP.of_le h12) hA),
      exteriorDerivativeWithin_congr hx (eventually_covariantExteriorWithin_frame A hs (hP.of_le h12) (hg.of_le h12)
        (hα.of_le h12)),
      square_normal hx hs (hA.potentialWithin hx hs hP hg) hz (hg.smoothSectionWithin_alternatingTensors_iff.mp hα),
      curvatureWithin_potentialWithin hx hs hP hA hg, hgx, map_one]
  rfl

@[aos A]
lemma covariantExteriorWithin_covariantDerivativeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    {u : X → U} (hu : P.SmoothSectionWithin 2 u s x) (v : Fin 2 → E) :
    P.covariantExteriorWithin A (fun y => Alternating.of1 (P.covariantDerivativeWithin A u s y)) s x v =
      P.curvatureWithin A s x v (u x) := by
  have h : (fun y => Alternating.of1 (P.covariantDerivativeWithin A u s y)) =ᶠ[𝓝[s] x]
      P.covariantExteriorWithin A (fun y => Alternating.of0 (u y)) s :=
    eventually_mem_nhdsWithin.mono fun y hy => (covariantExteriorWithin_of0 _ _ hy hs u).symm
  rw [covariantExteriorWithin_congr _ _ hx h, covariantExteriorWithin_covariantExteriorWithin hx hs hP hA (hu.alternatingTensors_of0 (tangentBundle X)), Alternating.wedge_deg0_right]
  rfl

@[aos A]
lemma curvatureWithin_eq_skew_hessian (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    (K : VectorConnection X E) (hK : ∀ v w, K x v w = K x w v)
    {u : X → U} (hu : P.SmoothSectionWithin 2 u s x) (v w : E) :
    P.curvatureWithin A s x ![v,w] (u x) =
      ((tangentBundle X).hom P).covariantDerivativeWithin (K.hom A) (P.covariantDerivativeWithin A u s) s x v w -
      ((tangentBundle X).hom P).covariantDerivativeWithin (K.hom A) (P.covariantDerivativeWithin A u s) s x w v := by
  rw [← covariantExteriorWithin_covariantDerivativeWithin hx hs hP hA hu, covariantExteriorWithin_of1_apply _ _ hx hs _ K, hK v w,
      sub_self, map_zero, add_zero]

end Square

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {P : Bundle X G} {A : Connection X G}

private lemma bianchi_normal [RegularModel X 2] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hA : ((tangentBundle X).hom 1).SmoothSectionWithin 2 A s x) (hz : A x = 0) :
    exteriorDerivativeWithin (curvatureWithin (1 : Bundle X G) A s) s x = 0 := by
  have ha := hA.alternatingTensors_of1.of_le (show (1:ℕ∞) ≤ 2 by decide)
  have hw := ha.alternatingTensors_wedge_one ha (smoothWithin_const (y := Lie.ad G))
  rw [show curvatureWithin (1 : Bundle X G) A s = _ from funext fun _ => one_curvatureWithin]
  rw [exteriorDerivativeWithin_add hx hs (hA.alternatingTensors_of1.exteriorDerivativeWithin (n := 1) hx hs) (hw.const_smul _),
      exteriorDerivativeWithin_exteriorDerivativeWithin hx hs hA.alternatingTensors_of1,
      exteriorDerivativeWithin_const_smul hx hs, exteriorDerivativeWithin_wedge hx hs ha ha, hz, Alternating.of1_zero]
  simp only [Alternating.wedge_zero_left, Alternating.wedge_zero_right, Alternating.castDegree_zero, smul_zero, add_zero]

/-- Bianchi identity. -/
lemma bianchiWithin [RegularModel X 3] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 3 s x) (hA : P.SmoothConnectionWithin 2 A s x) :
    P.ad.covariantExteriorWithin (Connection.ad G A) (P.curvatureWithin A s) s x = 0 := by
  obtain ⟨g,hg,hgx,hz⟩ := P.normal_frame 3 hx hs hP.1 A
  have hg₁ := hg.of_le (show (1 : ℕ∞) ≤ 3 by decide)
  let f := Lie.Ad G ∘ g
  have hf : P.ad.SmoothFrameWithin 1 f s x := hg₁.push (Lie.Ad G)
  have hfx : f x = 1 := by rw [show f x = Lie.Ad G (g x) from rfl, hgx, map_one]
  have hz' : P.ad.potentialWithin f (Connection.ad G A) s x = 0 :=
    (potentialWithin_push (Lie.Ad G) hx hs hg₁ A).trans (by rw [Connection.push_apply, hz,
      ContinuousLinearMap.comp_zero])
  have hF : (fun y => Alternating.map (f y).symm.toContinuousLinearMap (P.curvatureWithin A s y)) =ᶠ[𝓝[s] x]
      curvatureWithin (1 : Bundle X G) (P.potentialWithin g A s) s := by
    filter_upwards [eventually_mem_nhdsWithin, hP.eventually, hg.eventually hP,
                    hA.eventually hs hP] with y hy hP' hg' hA'
    exact (curvatureWithin_potentialWithin hy hs (hP'.of_le (by decide)) (hA'.of_le (by decide))
      (hg'.of_le (by decide))).symm
  rw [covariantExteriorWithin_normal hx hs hP.ad.1 hf hfx hz' (SmoothConnectionWithin.curvatureWithin 1 hA hx hs hP),
      exteriorDerivativeWithin_congr hx hF]
  exact bianchi_normal hx hs (hA.potentialWithin hx hs hP hg) hz

lemma bianchi [RegularModel X 3]
    (hP : P.RegularAt 3 x) (hA : P.SmoothConnectionAt 2 A x) :
    P.ad.covariantExterior (Connection.ad G A) (P.curvature A) x = 0 :=
  bianchiWithin (mem_univ x) uniqueDiffOnLeaves_univ hP hA

section Assoc

variable [RegularModel X 1] [CompleteSpace U] [CompleteSpace V] [CompleteSpace W]
  {α : Form X U p} {β : Form X V q}

@[aos A]
lemma covariantExteriorWithin_map_equivariant (A : Connection X G) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1)
    (ρ : G →G (U ≃L[ℝ] U)) (σ : G →G (V ≃L[ℝ] V)) (f : U →L[ℝ] V)
    (hf : ∀ g u, f (ρ g u) = σ g (f u))
    (hα : ((P.push ρ).forms p).SmoothSectionWithin 1 α s x) :
    (P.push σ).covariantExteriorWithin (Connection.push σ A) (fun y => Alternating.map f (α y)) s x =
      Alternating.map f ((P.push ρ).covariantExteriorWithin (Connection.push ρ A) α s x) :=
  covariantExteriorWithin_map_of_parallel hx hs (by simp [hP]) (by simp [hP])
    (smoothSectionWithin_intertwiner (fun y => hf (P.frame x y)))
    (congrFun (covariantDerivativeWithin_equiv P A ρ σ s f hf) x) hα

@[aos A]
lemma covariantExteriorWithin_wedge_equivariant (A : Connection X G) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1)
    (ρ : G →G (U ≃L[ℝ] U)) (σ : G →G (V ≃L[ℝ] V)) (τ : G →G (W ≃L[ℝ] W))
    (L : U →L[ℝ] V →L[ℝ] W)
    (hL : ∀ g u v, L (ρ g u) (σ g v) = τ g (L u v))
    (hα : ((P.push ρ).forms p).SmoothSectionWithin 1 α s x) (hβ : ((P.push σ).forms q).SmoothSectionWithin 1 β s x) :
    (P.push τ).covariantExteriorWithin (Connection.push τ A) (fun y => Alternating.wedge L (α y) (β y)) s x =
      Alternating.castDegree (add_right_comm p 1 q)
        (Alternating.wedge L ((P.push ρ).covariantExteriorWithin (Connection.push ρ A) α s x) (β x)) +
      (-1 : ℝ)^p • Alternating.wedge L (α x) ((P.push σ).covariantExteriorWithin (Connection.push σ A) β s x) :=
  covariantExteriorWithin_wedge hx hs (by simp [hP]) (by simp [hP]) (by simp [hP])
    (smoothSectionWithin_intertwiner₂ (fun y => hL (P.frame x y)))
    (congrFun (covariantDerivativeWithin_equiv₂ P A ρ σ τ s L hL) x) hα hβ

@[aos A]
lemma exteriorDerivativeWithin_wedge_invariant (A : Connection X G) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1)
    (ρ : G →G (U ≃L[ℝ] U)) (σ : G →G (V ≃L[ℝ] V))
    (L : U →L[ℝ] V →L[ℝ] W)
    (hL : ∀ g u v, L (ρ g u) (σ g v) = L u v)
    (hα : ((P.push ρ).forms p).SmoothSectionWithin 1 α s x) (hβ : ((P.push σ).forms q).SmoothSectionWithin 1 β s x) :
    exteriorDerivativeWithin (fun y => Alternating.wedge L (α y) (β y)) s x =
      Alternating.castDegree (add_right_comm p 1 q)
        (Alternating.wedge L ((P.push ρ).covariantExteriorWithin (Connection.push ρ A) α s x) (β x)) +
      (-1 : ℝ)^p • Alternating.wedge L (α x) ((P.push σ).covariantExteriorWithin (Connection.push σ A) β s x) := by
  rw [← covariantExteriorWithin_trivial_zero]
  have h := covariantExteriorWithin_wedge_equivariant A hx hs hP ρ σ 1 L hL hα hβ
  have hz : Connection.push (1 : G →G (W ≃L[ℝ] W)) A = 0 := by
    funext y
    rw [Connection.push_apply, SmoothGroupHom.dLie_one, ContinuousLinearMap.zero_comp, Pi.zero_apply]
  rw [hz] at h
  exact h

end Assoc

end Bundle

end Yamabe.Manifolds

end

end

end OAI
