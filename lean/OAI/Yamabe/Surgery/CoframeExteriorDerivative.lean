module

public import OAI.Yamabe.Manifolds.Bundle.ComplexWedge
public import OAI.Yamabe.Manifolds.FormWedge
public import OAI.Yamabe.Manifolds.Differentiate.Attributes

namespace OAI

/-! # Exterior derivative of complex wedge operations

Also `dy` registrations (to use the tactic import `OAI.Yamabe.Manifolds.Differentiate.Rules` as well).
`open scoped Yamabe.Surgery.TopJet` here gives `jet` high priority rules to
try for `SmoothSectionWithin ⊤` when asking for `SmoothSectionWithin 1` or `SmoothSectionWithin 2` (common `dy`
side goals).
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds Bundle

variable {X E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [Space X] [Model X E] [Manifolds.RegularModel X 1]
  {m n : ℕ} {s : Set X} {x : X}
  {a b : Form X ℝ m} {e : Form X ℂ m} {f : Form X ℂ n}

@[dy, aos A] lemma drW_rePart (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (h : (forms 1 m).SmoothSectionWithin 1 e s x) :
    exteriorDerivativeWithin (fun y => rePart (e y)) s x = rePart (exteriorDerivativeWithin e s x) :=
  exteriorDerivativeWithin_map_const hx hs h Complex.reCLM

@[dy, aos A] lemma drW_imPart (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (h : (forms 1 m).SmoothSectionWithin 1 e s x) :
    exteriorDerivativeWithin (fun y => imPart (e y)) s x = imPart (exteriorDerivativeWithin e s x) :=
  exteriorDerivativeWithin_map_const hx hs h Complex.imCLM

@[dy, aos A] lemma drW_complex (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (h : (forms 1 m).SmoothSectionWithin 1 a s x) :
    exteriorDerivativeWithin (fun y => complex (a y)) s x = complex (exteriorDerivativeWithin a s x) :=
  exteriorDerivativeWithin_map_const hx hs h Complex.ofRealCLM

@[dy, aos A := exteriorDerivative_conjPart] lemma drW_conjPart (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (h : (forms 1 m).SmoothSectionWithin 1 e s x) :
    exteriorDerivativeWithin (fun y => conjPart (e y)) s x = conjPart (exteriorDerivativeWithin e s x) :=
  exteriorDerivativeWithin_map_const hx hs h Complex.conjCLE.toContinuousLinearMap

@[dy 1100, aos A] lemma drW_const_csmul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (he : (forms 1 m).SmoothSectionWithin 1 e s x) (c : ℂ) :
    exteriorDerivativeWithin (fun y => c • e y) s x = c • exteriorDerivativeWithin e s x :=
  exteriorDerivativeWithin_map_const hx hs he (ContinuousLinearMap.mul ℝ ℂ c)

@[dy, aos A] lemma drW_csmul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {c : X → ℂ} (hc : SmoothWithin 1 c s x) (he : (forms 1 m).SmoothSectionWithin 1 e s x) :
    exteriorDerivativeWithin (fun y => c y • e y) s x =
      Alternating.castDegree (Nat.add_comm 1 m) (Alternating.of1 (diffWithin c s x) ⋏ᵢ e x) +
      c x • exteriorDerivativeWithin e s x :=
  exteriorDerivativeWithin_map_bilinear hx hs hc he (ContinuousLinearMap.mul ℝ ℂ)

@[dy, aos A] lemma drW_complexPair (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (ha : (forms 1 m).SmoothSectionWithin 1 a s x) (hb : (forms 1 m).SmoothSectionWithin 1 b s x) :
    exteriorDerivativeWithin (fun y => complexPair (a y) (b y)) s x = complexPair (exteriorDerivativeWithin a s x) (exteriorDerivativeWithin b s x) := by
  unfold complexPair
  rw [exteriorDerivativeWithin_add hx hs ha.complex
    (hb.complex.alternatingTensors_csmul (c := fun _ => Complex.I) smoothWithin_const),
    drW_const_csmul hx hs hb.complex,
    drW_complex hx hs ha, drW_complex hx hs hb]

@[dy, aos A := exteriorDerivative_complexWedge] lemma drW_complexWedge (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (he : (forms 1 m).SmoothSectionWithin 1 e s x) (hf : (forms 1 n).SmoothSectionWithin 1 f s x) :
    exteriorDerivativeWithin (fun y => e y ⋏ᵢ f y) s x =
      Alternating.castDegree (add_right_comm m 1 n) (exteriorDerivativeWithin e s x ⋏ᵢ f x) +
      (-1:ℝ)^m • (e x ⋏ᵢ exteriorDerivativeWithin f s x) :=
  exteriorDerivativeWithin_wedge hx hs he hf (ContinuousLinearMap.mul ℝ ℂ)

@[dy, aos A] lemma drW_complexArea (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {u : Form X ℂ 1} (hu : (forms 1 1).SmoothSectionWithin 1 u s x) :
    exteriorDerivativeWithin (fun y => complexArea (u y)) s x =
      rePart (exteriorDerivativeWithin u s x) ⋏ᵣ imPart (u x) - rePart (u x) ⋏ᵣ imPart (exteriorDerivativeWithin u s x) := by
  unfold complexArea
  rw [exteriorDerivativeWithin_scalarWedge hx hs hu.rePart hu.imPart, drW_rePart hx hs hu, drW_imPart hx hs hu,
    pow_one, neg_one_smul, sub_eq_add_neg]
  rfl

end Yamabe.Surgery

namespace Yamabe.Surgery.TopJet
open Manifolds

variable {X V : Type*}
  [TopologicalSpace X] [Space X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {s : Set X} {x : X} {P : VectorBundle X V} {f : X → V}

@[scoped jet high] lemma one (h : P.SmoothSectionWithin ⊤ f s x) : P.SmoothSectionWithin 1 f s x :=
  h.of_le le_top

@[scoped jet high] lemma two (h : P.SmoothSectionWithin ⊤ f s x) : P.SmoothSectionWithin 2 f s x :=
  h.of_le le_top

end Yamabe.Surgery.TopJet

end

end OAI
