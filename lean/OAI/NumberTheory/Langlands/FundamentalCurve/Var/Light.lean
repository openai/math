module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Chord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Hammer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Emit

/-!
# Strike as an overlap
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide Parlor
variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] [RankMetric Q] {P : Parlor g V ι E Q} {K : Kite M ι L}
variable {Y : M.Sq ι} {b : Gate L Q} {B : Book g ι m}
variable {x v : M.Probe ι} {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

variable {J : Shape}

private lemma swap (a : V.Regulated) (hm : D.Green m)
    (p : V.Air J) (f) (t : ℝ) (K : CutTilt (Sb (m.amb ⊗ₒ E))) (i j) :
    V.bid m p f t (i::j::K) = V.bid m p f t (j::i::K) := by
  obtain ⟨P⟩ := a.model hm p f E
  rw [← mul_left_inj' (D.jewel.positive hm).ne',P.cost,P.cost]
  unfold Var.hm
  simp only [CutTilt.refMap_cons,CutTilt.charges_cons]
  rw [add_left_comm (_ • _) (_ • _)]


namespace Chord
variable [SurfaceTheorem] [PriceTheorem]
variable {B' : Book g ι (m.plus J)} {p : V.Air J} {r : ℝ}

/-- Extend and amplify. -/
def flash (J : Shape) (F : N) (T : Rule m E) :=
  (T.extend (.plus m J)).amplify (⊤ : Sb F)

omit [SurfaceTheorem] [PriceTheorem] in
lemma formula_flash (J : Shape) (F : N) (ht : D.Formula T) :
    D.Formula (flash J F T) :=
  (ht.extend _).amplify _

lemma shoot (a : V.Regulated) (c : Chord B Y x v B' V p r)
    (py : M.PD Y)
    (ht : D.Formula T) {H : CutTilt (Rule m E)} (hj : H.Uses D.Formula)
    (s : ℝ) (k l : ℝ≥0) :
    ∃ F : N, ∃ Z : Rule (m.plus J) (E ⊗ₒ F), len N F = l ∧ D.Formula Z ∧

      ∀ h : ℝ, 0 ≤ h → ∃ offset : ℝ, ∀ U : Rule m E, D.Formula U →
        D.mass (Z ⊓ flash J F U) (B'.turn Y h) =
          strike V (B.turn Y h) (B.link (x+h • v)) (s-h*rent Y v) k T H l U - offset := by
  let e := Machine.Emb.plus m J
  let K : CutTilt _ := (k,T)::H
  have hh : K.Uses D.Formula := (CutTilt.uses_cons ..).mpr ⟨ht,hj⟩
  let qe := K.refMap (fun U => U.extend e)
  obtain ⟨F,Z,mf,hz,op⟩ := a.emit qe
    ((CutTilt.uses_refMap ..).mpr (hh.mono (fun _ h => h.extend _)))
    p c.live (sndA ..) (s+r) l
  refine ⟨F,Z,mf,hz,fun h ph => ?_⟩
  have leg := B'.turn_legal py.psd ph
  obtain ⟨n,i,hi⟩ := leg.exists_at
  let b := e.trans i
  let f := (sndA ..).trans i.a
  have ec : s+r - D.cost n (V.col p) f = s - h*rent Y v := by
    have cv : (D.L.cov n).submatrix f f = (B'.turn Y h).toBlocks₂₂ :=
      congrArg (fun z => z.submatrix Sum.inr Sum.inr) hi.cov
    rw [Arc.cost,cv,c.fee]; ring
  have eqK : qe.refMap (fun U => U _ i) = K.refMap (fun U => U _ b) :=
    (CutTilt.refMap_comp ..).symm
  refine ⟨V.tune i p (s-h*rent Y v) K - D.mass Z (B'.turn Y h),fun U hu => ?_⟩

  have pay :
      strike V (B.turn Y h) (B.link (x+h • v)) (s-h*rent Y v) k T H l U =
      V.tune i p (s-h*rent Y v) ((l,U)::K) := by
    have at0 : (B'.turn Y h).toBlocks₁₁ = B.turn Y h := c.into.swing _
    rw [strike,← c.link,← at0,
      a.toAudible.rules.consistent _ p _ i (by simpa [ht,hu]) leg hi]
    rw [Voice.tune, Voice.tune, Voice.report, Voice.report]
    exact swap a hi.green p _ _ _ _ _
  rw [pay,hi.weight leg (hz.inf (formula_flash _ _ hu)),hi.weight leg hz]
  have e := (op i hi.green).2 _ (hu.le _ b)
  rw [ec,eqK] at e
  change rk (Z _ i) - rk (Z _ i ⊓ wing (U _ b) (⊤ : Sb F)) =
    (V.tune i p (s-h*rent Y v) K - V.tune i p (s-h*rent Y v) ((l,U)::K)) *
      D.S.total n at e
  change rk (Z _ i ⊓ wing (U _ b) (⊤ : Sb F)) / D.S.total n = _ - (_ - rk (Z _ i) / D.S.total n)
  have d := (D.jewel.positive hi.green).ne'
  field_simp
  linarith

end Chord
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
