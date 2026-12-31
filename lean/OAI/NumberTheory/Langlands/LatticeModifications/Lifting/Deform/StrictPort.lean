module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.Purify
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Wk.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.Rotate
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Rank
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Law.Split
import OAI.NumberTheory.Langlands.Law.Closed

/-!
# Admissibility after strictification and purification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Deform

open ActionA Wk Kronecker

variable {A H : Ac.{0}} [Tensor A] {T : ActionA H A} {ι : Type}

open Law

variable [Abel H] [Measured H]

private theorem evalScales (b : Flat T) :
    letI := Strict.abel b
    letI := Strict.measured b
    (eval (T := T) (S := regular A) (tUnit A)).Scales 1 :=
  letI := Strict.abel b
  letI := Strict.measured b
  AF.scales_one_iff.mpr ⟨Strict.evalExact b, fun _ => rfl⟩

private theorem strict_real [Abel A] [Measured A] (real : T.IsRealizable) (b : Flat T) :
    letI := Strict.abel b
    letI := Strict.measured b
    (strictAction T).IsRealizable := by
  let := Strict.abel b
  let := Strict.measured b
  have e : T.law.pull (eval (tUnit A)) = (strictAction T).law := by
    funext d
    let I := eval (S := regular A) (T := T) (tUnit A)
    calc
      _ = (len H).rk (d.pair ((strictAction T).post I)) :=
        (len_split H).sq _ _ (Fmt.pair_biAI (evalMove T) d.left d.right)
      _ = (strictAction T).law d := by
        rw [Test.pair, ← Fmt.map_pair]
        exact (evalScales b).rk_eq _
  change Realizable (strictAction T).law
  rw [← e]
  exact Realizable.pull real _

private theorem rot_rk {C : Ac.{0}} {S : ActionA C A} (h : S.Coherent)
    (b : Flat T) {F G : Wk S T} (t : Mor F G) (X : C) :
    letI := Strict.abel b
    letI := Strict.measured b
    (len (Strict T)).rk (app ((rotate h T).map t) X) = (len H).rk (app t X) := by
  let := Strict.abel b
  let := Strict.measured b
  calc
    _ = (len H).rk (app t (S X (tUnit A))) := ((evalScales b).rk_eq _).symm
    _ = _ := (len_split H).sq ((af F).iso (S.unit X)) ((af G).iso (S.unit X))
      (nat t (S.unit X).hom).symm

variable [Abel A] [Measured A]

private theorem Frame.of_rot [Fintype ι] (c : Frame ι T) (b : Flat T) :
    letI := Strict.abel b
    letI := Strict.measured b
    (c.rot b).Admitted → c.Admitted := by
  let := Strict.abel b
  let := Strict.measured b
  have m : (c.rot b).mass = c.mass :=
    congrArg₂ _ ((len H).iso ((af c.F).iso (tRUnit (tUnit A))))
      ((len H).iso ((af c.G).iso (tRUnit (tUnit A))))
  have r : (c.rot b).rk = c.rk := by
    funext D
    dsimp only [rk, rot]
    rw [pencil_rotate, pencil_rotate]
    exact congrArg₂ _ (congrArg₂ _ (rot_rk _ b _ _) (rot_rk _ b _ _)) (rot_rk _ b _ _)
  change (c.rot b).Admitted → _
  rw [Admitted, m, r]
  exact id

variable [TensorMeasured A] [PortCriterion] [PureAPI]

theorem Chart.admitted {n : ℕ} (join : JoinPrinciple A) (real : T.IsRealizable)
    (b : Flat T) (c : Chart (Fin n) T) (hp : c.Pure) :
    c.toFrame.Admitted := by
  let := Strict.abel b
  let := Strict.measured b
  exact Frame.of_rot _ b
    ((c.rot b).admitted_pure join (strict_real real b) (hp.rot b)
      (strong_rotate j_coherent c.P) (strong_rotate j_coherent c.R))

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
