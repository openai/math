module

public import OAI.ArithmeticGeometry.Langlands.FoamSpray.FoamBasic
public import OAI.NumberTheory.Langlands.WireSys.UL.FlagPass
import OAI.NumberTheory.Langlands.RankLimit.ScorePassTensor
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! Dyadic relations through a wire ultralimit. -/

public section
namespace OAI.NumberTheory.Langlands.WireSys.UL

open ArithmeticGeometry.Langlands

open scoped Ac
open Filter

variable {C : Ac} [Tensor C] {I : Type} {U : UFrame I} {S : I → WireSys C}
variable [∀ i, (S i).Complete] {T : WireSys C} [T.Complete]
variable (Q : UL U S T) {X Y : C}

theorem rep_trans {x : ∀ i, (S i).Flag X} {a : T.Flag X}
    (e : IsoA X Y) (hx : Q.Rep x a) :
    Q.Rep (fun i => (S i).trans e (x i)) (T.trans e a) :=
  RankLimit.Rep.via_hom hx (Q.rankLimit _) _ _
    (fun z => Q.cls_map _ z) tendsto_const_nhds (Eventually.of_forall fun _ => rfl)

theorem rep_tensor [∀ i, (S i).Independent] [T.Independent]
    {x : ∀ i, (S i).Flag X} {y : ∀ i, (S i).Flag Y}
    {a : T.Flag X} {b : T.Flag Y}
    (hx : Q.Rep x a) (hy : Q.Rep y b) :
    Q.Rep (fun i => (S i).tensor (x i) (y i)) (T.tensor a b) :=
  RankLimit.Rep.tensor (Q.rankLimit _) (fun i => (S i).pair _ _) (T.pair _ _)
    Q.cls_rect (Eventually.of_forall fun _ => (one_mul _).symm) hx hy

variable [Abel C] [Measured C] [TensorMeasured C] {Γ : SG}
    (F : FoamSpray Γ C) {A : Γ}

theorem foam_split {x : ∀ i, (S i).Flag (F.rep 0 A)} {a}
    (h : Q.Rep x a) (hs : ∀ i, F.Split (S i) (A := A) (x i)) :
    F.Split T (A := A) a := by
  intro q r
  apply le_trans _ (a.toScore.ge_eq r).symm.le
  refine le_iInf₂ fun t ht => ?_
  obtain ⟨s,l,u⟩ := exists_rat_btwn ht
  let y := Q.cls fun i => (x i).ge s
  have hl : a.ge r ≤ y := (a.ge_le_gt u).trans (h.hasScore.lower s)
  have hu : y ≤ a.ge t := (h.hasScore.upper s).trans (a.ge_antitone l.le)
  refine (T.map_mono _ hl).trans (le_trans ?_ hu)
  unfold y
  rw [← Q.cls_map]
  exact Q.cls_le (Eventually.of_forall fun i => hs i q s)

theorem foam_square [∀ i, (S i).Independent] [T.Independent]
    {x : ∀ i n, (S i).Flag (F.rep n A)}
    {a} (h : ∀ n, Q.Rep (fun i => x i n) (a n))
    (hs : ∀ i, F.Square (S i) (A := A) (x i)) :
    F.Square T (A := A) a := by
  intro n
  have g := Q.rep_trans ((F.square n).app A) (Q.rep_tensor (h (n+1)) (h (n+1)))
  have hs' (i) : (S i).trans _ ((S i).tensor _ _) = x i n := hs i n
  simp only [hs'] at g
  exact RankLimit.Rep.unique g (h n)

end OAI.NumberTheory.Langlands.WireSys.UL
