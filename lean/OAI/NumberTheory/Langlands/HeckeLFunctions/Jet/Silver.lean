module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.DarkCabinet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic

/-!
# Nonnegative slopes after boxing with neutrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory.Langlands

open scoped Ac
open ED ArithmeticIntersections Arith
variable [Division] {C : Ac.{0}} [Tensor C] {U : Scope C}
    {R R' : Arith} {P : U.Paint R} {s : Scalar R} {s' : Scalar R'}
    {d e : Type} [Fintype d] [Fintype e]
    {T : Target C} {L : TFun R.B R'.B}

omit [Division] in
theorem silver_epi [R.Coherent] {X Y : R.C}
    {f : Mor X Y} (e : f.Epic) (pos : R.capacity 0 X = R.deg X) :
    R.capacity 0 Y = R.deg Y := by
  have ex : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, e⟩
  have h := R.chi_add_capacity 0 ex
  rw [pos, R.deg_exact ex, chi, zero_mul, add_zero] at h
  exact le_antisymm (le_of_add_le_add_left h)
    (by simpa [chi] using R.chi_le_capacity 0 Y)

theorem silver_box [PencilExtension.{0}] [R.Compatible] [DeviationAPI]
    (v : s.Valid)
    {D E} {A : Diagram d R.B} {B : Diagram e R.B}
    (u : Upper D) (z : Upper E)
    (n : ∀ W ∈ D, Bundle.Neutral (A W)) (p : Silver B E)
    {G} (g : IsBox s.target (tensorBi _) D E A B G) :
    Silver G (joint D E) := by
  have t : SendsShort s.target R.obj := fun _ _ _ _ _ h => h
  intro W h
  obtain ⟨X,hx,Y,hy,q⟩ := (u.mem_joint z _).mp h
  refine (u.joint z).path_induction (sum_mem_joint hx hy) q
    (fun V => R.capacity 0 (R.obj (G V)) = bdeg (G V)) ?_ ?_
  · intro V _ x hv _ h
    apply silver_epi (g.pencil.sq_epic v.effective (u.joint z) t hv)
    rw [R.capacity_bip, R.deg_bip, h]
    rfl
  · apply silver_epi (R.obj.iso (g.splitting.iso hx hy)).inv_epic
    have k : NeutralObj (R.obj (A X)) := Bundle.neutral_iff.mp (n X hx)
    have := k.isBundle
    change R.capacity _ (R.obj (A X) ⊗ₒ R.obj (B Y)) = R.deg (R.obj (A X) ⊗ₒ R.obj (B Y))
    rw [k.capacity_tensor, p Y hy, R.deg_tensor, k.deg]
    unfold bdeg
    ring

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
