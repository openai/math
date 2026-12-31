module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arming.Faster
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.AbbeyChoir
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Neutral and horizontal policies from arithmetic. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Arming

open CategoryTheory.Langlands

set_option autoImplicit false
open ArithmeticIntersections Arith DG Solo Pair.Illum

public theorem scale_of_external [Law.Calc]
    {N M : Ac.{0}}
    [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
    {i : TFun N M} (h : i.External) : i.Scales 1 := by
  obtain ⟨B, _, _, _, _, j, F, hj, e⟩ := Law.Calc.represent h
  have k : len B (F (tUnit M)) = len M (tUnit M) := by
    rw [← Law.observe_mass F j, ← e, Law.observe_mass]; rfl
  apply AF.scales_one_iff_rk.mpr
  intro _ _ g
  have a := congrFun e (.one (aid (tUnit M)) g)
  rw [Law.observe_single, Law.observe_single, AF.map_aid, F.map_aid] at a
  change (len M).rk ((tLeft (tUnit M)).map (i.map g)) =
    (len B).rk ((tLeft _).map (j.map g)) at a
  rwa [(tLeft_scales _).rk_mul, (tLeft_scales _).rk_mul, k, len_tUnit,
    one_mul, one_mul, hj.rk_eq] at a

variable [Law.Calc] [Serre.Available.{0}] [Db.Law]

private theorem core {f : Starlight}
    (bright : f.Bright) (beacon : Beacon f.H) (l : AllLengths f.H)
    (seed : ∃ _ : QLinear f.H, HasSeed f.H) (rich : BatteryRich f.H)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    (l' : AllLengths N) (r : QLinear N)
    {i : TFun N f.H} (e : i.External) (g : Greeting (f := f) i) :
    Entry f i (.id _) where
  scaleN := scale_of_external e
  scale := AF.scales_id _
  external := e
  greeting := ⟨g.len, g.join, g.rote⟩
  measured := inferInstance
  measuredN := inferInstance
  lengths := l
  lengthsN := l'
  seed := seed
  rationalN := r
  current := bright.current
  batteries := rich
  beacon := beacon

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Reamp.{0}] {W : Palace S}

public theorem actors [Morning W] {P : Pulp W} (att : P.seat.sys.Attained)
    (external : (inclusion P).External) (beacon : Beacon (star P).H) :
    Policies P := by
  have b : (star P).Bright := Morning.bright P att
  have l := Morning.lengths P
  have seed := Morning.seed P att
  have rich := Morning.batteries P att
  exact {
    attained := att
    bright := b
    neutral := core b beacon l seed rich (Morning.neutralLengths (W := W)) (star P).linear
      external (Morning.dawn P)
    actor := core b beacon l seed rich l seed.choose
      (Law.realizable_own (AF.id _)) b.hello
    actor_hc := TFun.hc_abbey_unit _
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Arming
