module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.DarkCabinet
public import OAI.NumberTheory.Langlands.ED.Anomaly
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Voltage
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cabinet.After
import OAI.NumberTheory.Langlands.ED.Product
import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.ED.Family

/-!
# The Euler half of quality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cabinet

open scoped Ac
open ED ArithmeticIntersections Arith
variable [Division] {C : Ac.{0}} [Tensor C] {U : Scope C}
    {R R' : Arith} {P : U.Paint R} {s : Scalar R} {s' : Scalar R'}
    {d : ℕ}
    {T : Target C} {L : TFun R.B R'.B}
private theorem active {D} {A : StampDiag d R}
    (a : Bright s A D) (v : s.Valid) : s.Family D A :=
  ⟨v, a.upper, a.horiz.pencil.mono a.upper.domain (Set.subset_univ _)⟩

variable {F : AF R.B C} (h : Cabinet P s s' T L) (f : Printer P s T F)
    [PencilExtension.{0}]

variable [Division.Laws] [R.Compatible] [DeviationAPI] [R'.Coherent]
include h f

private theorem expose {D} {A : StampDiag d R}
    (a : Bright s A D) :
    s'.Vertical D (A.post (after P L F)) ∧
    vplates s' D (A.post (after P L F)) = portrait s' L A := by
  have u := active a h.valid
  have p := h.printed f u a.cap
  have b := h.origin (a.horiz.family h.valid)
  have o := h.overlap f a.cap p b (Set.subset_univ _) (.refl ..) (.refl ..)
  have r : brank ((A.post L.toAF) 0) = 1 := (h.rank _).trans a.rank
  constructor
  · refine ⟨p.pencil, a.upper, a.zero, fun _ _ => h.wire' _, ?_⟩
    rw [o]
    refine ⟨b.isDegree.poly.diff 0, fun W => ?_⟩
    rw [b.degree_affine W, b.degree_affine 0, map_zero, add_zero]
  · unfold vplates portrait
    congr 1
    · funext x y
      rw [vgram, o, gram, r, Complex.ofReal_one, div_one]
    · funext x y
      unfold Scalar.vomega Scalar.homega
      split
      · rename_i n
        dsimp only [Scalar.anomalyVV, Scalar.anomalyVH]
        rw [h.overlap_pair f (Classical.choice n).vertical u a.cap b (Set.subset_univ _),
          r, Complex.ofReal_one, div_one]
      · rfl

theorem prints [AnomalyAPI] :
    Prints U s (portrait s' L) T F := by
  refine ⟨f.mass, ?_⟩
  intro d A B D E a b
  obtain ⟨a',ea⟩ := h.expose f a
  obtain ⟨b',eb⟩ := h.expose f b
  have g := isBox_tensor h.effective h.tensor
    (f.pencil a.cap (active a h.valid).pencil)
    (f.pencil b.cap (active b h.valid).pencil)
  have k := g.post_tensor h.valid'.effective (negStock P L).toSTFun h.paper
  dsimp only
  rw [← ea, ← eb]
  refine ⟨_, _, g, v_crossings h.valid' a' b' k, ?_⟩
  intro W hw
  have box := (a'.family h.valid').box (b'.family h.valid') k
  have e := congrArg Complex.re (box.isRank.eval hw)
  rw [Complex.ofReal_re] at e
  exact e.trans (h.store _)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cabinet
