module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Light
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Near
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Flush

/-!
# Vertical film cut for a tick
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

variable {n : ℕ} {F : Table T n} {G : FlagChain L n}
variable {p q : Price n} {i : Fin n} {l : ℝ}

variable (V) in
/-- Price difference along shift path between fee at U and fee at low. -/
def Table.ray (F : Table T n) (B : Book g ι m) (Y : M.Sq ι) (k R : ℝ)
    (x v : M.Probe ι) (p : Price n) (i : Fin n) (l h : ℝ) (U : Rule m E) :=
  let f := F.hit V (B.turn Y h) (B.link (x+h • v)) k R p i l (h*rent Y v)
  f U - f (F.cut i.castSucc) + l * D.mass (F.cut i.castSucc) (B.turn Y h)

namespace Chord
variable [SurfaceTheorem] [PriceTheorem]
variable {B' : Book g ι (m.plus J)} {pulse : V.Air J} {r : ℝ}

omit [SurfaceTheorem] [PriceTheorem] in
lemma mono (E W : N) (J : Shape) : Monotone (flash J W (m:=m) (E:=E)) :=
  fun _ _ t _ _ => Wings.wing_mono (t _ _) le_rfl

lemma cast (a : V.Regulated) (c : Chord B Y x v B' V pulse r)
    (py : M.PD Y) (k R : ℝ) (p : Price n) (i : Fin n)
    (F : Table T n) (pl : 0 < l) :
    ∃ W : N, ∃ Z : Rule (m.plus J) (E ⊗ₒ W), len N W = l ∧ D.Formula Z ∧
      flash J W (F.cut i.castSucc) ≤ Z ∧ Z ≤ flash J W (F.cut i.succ) ∧

      ∀ h : ℝ, 0 ≤ h → ∀ u : F.Cell i,
        F.ray V B Y k R x v p i l h u.rule =
        D.mass (Z ⊓ flash J W u.rule) (B'.turn Y h) := by
  have hj : (F.common R p i l).Uses D.Formula := pulses_uses _ _ F.formula
  obtain ⟨W,Z,lenW,hz,shoot⟩ := c.shoot a py F.cap hj (R-1) (ticket k R) l.toNNReal
  rw [Real.coe_toNNReal _ pl.le] at lenW
  refine ⟨W, _, lenW, (formula_flash _ _ (F.formula i.castSucc)).sup
    (hz.inf (formula_flash _ _ (F.formula i.succ))), le_sup_left,
    sup_le (mono E W J (F.mono (Nat.le_succ ..))) inf_le_right, fun h ph u => ?_⟩
  have lo := mono E W J u.lower
  have hi := mono E W J u.upper
  have rule_assoc {x z : Rule (m.plus J) (E ⊗ₒ W)} (y) (le : x ≤ z) :
      (x ⊔ y) ⊓ z = x ⊔ y ⊓ z :=
    funext fun d => funext fun i => sup_inf_assoc_of_le (y d i) (le d i)
  rw [rule_assoc _ lo,inf_assoc, inf_eq_right.mpr hi]
  obtain ⟨o,shot⟩ := shoot h ph
  have leg := B'.turn_legal py.psd ph
  have S := leg.mass_lattice (formula_flash _ _ (F.formula i.castSucc))
    (hz.inf (formula_flash _ _ u.formula))
  have M : D.mass (flash J W (F.cut i.castSucc)) (B'.turn Y h) =
      D.mass (F.cut i.castSucc) (B.turn Y h) * l := by
    rw [flash,leg.mass_amplify ((F.formula _).extend _),
      leg.mass_extend (Arc.free_plus ..) (F.formula _),
      Book.turn,c.into.swing]
    congr 1
    exact (Sb.rk_top _).trans lenW

  rw [M,inf_left_comm (flash J W (F.cut i.castSucc)),inf_eq_left.mpr lo,
    shot _ (F.formula _),shot _ u.formula] at S
  simp only [Table.ray,Table.hit]
  linarith only [S]

end Chord

namespace Table
variable [Nonempty ι] [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]

lemma film (P : Parlor g V ι E Q) (a : V.Resident) (B : Book g ι m) (py : M.PD Y)
    (k R : ℝ) (x v : M.Probe ι) (p : Price n) (i : Fin n)
    (F : Table T n) (pl : 0 < l) :
    let path := F.ray V B Y k R x v p i l
    ∃ t, P.Clear t ∧
      P.view B (F.cut i.castSucc) ≤ t ∧ t ≤ P.view B (F.cut i.succ) ∧
      (∀ u : F.Cell i, path 0 u.rule = l * rk (t ⊓ P.view B u.rule)) ∧
      ∀ η, 0 < η → ∀ᶠ h in 𝓝[>] (0:ℝ),
        path h (F.cut i.succ) - path 0 (F.cut i.succ) ≤ h*l*(P.glow Y t + η) := by
  intro path
  obtain ⟨J,B',_,_,c⟩ := Chord.make a.toAudible B py x v
  obtain ⟨W,Z,e,hz,lo,hi,m⟩ := c.cast a.toRegulated py k R p i F pl
  obtain ⟨r⟩ := P.drain a.toAudible B' (show 0 < len N W by rwa [e])
  obtain ⟨_,B₂,Z₂,hz₂,z₂,q⟩ := r.germ hz

  have amp {U : Rule _ E} (hu : D.Formula U) :
      r.view (Chord.flash J W U) = P.view B U := by
    rw [Chord.flash,r.amp (hu.extend _),P.extend c.into]
  refine ⟨r.view Z, z₂ ▸ P.clear a B₂ hz₂, ?_, ?_, ?_, ?_⟩
  · rw [← amp (F.formula _), ← inf_eq_left, ← r.inf (Chord.formula_flash _ _ (F.formula _)) hz,
      inf_eq_left.mpr lo]
  · rw [← amp (F.formula _), ← inf_eq_left, ← r.inf hz (Chord.formula_flash _ _ (F.formula _)),
      inf_eq_left.mpr hi]
  · intro u
    rw [← amp u.formula, ← r.inf hz (Chord.formula_flash _ _ u.formula),mul_comm]
    conv_rhs => rw [← e]
    rw [r.rank (hz.inf (Chord.formula_flash _ _ u.formula))]
    simpa using m 0 le_rfl u
  · intro η pη
    have eq (h : ℝ) (ph : 0 ≤ h) :
        path h (F.cut i.succ) = D.mass Z₂ (B₂.turn Y h) * l := by
      have z := q _ (B'.turn_legal py.psd ph)
      rw [e] at z
      exact ((m h ph (F.hi i)).trans (congrArg (fun U => D.mass U _) (inf_eq_left.mpr hi))).trans z.symm
    filter_upwards [crawl0 a hz₂ py.psd (neg_lt_neg (show P.glow Y (P.view B₂ Z₂) <
        P.glow Y (r.view Z) + η from by rw [z₂]; linarith)),
      self_mem_nhdsWithin] with h bound (ph : 0 < h)
    rw [eq h ph.le, eq 0 le_rfl, B₂.turn_zero, Book.turn]
    linarith only [mul_le_mul_of_nonneg_left bound pl.le]

end Table
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
