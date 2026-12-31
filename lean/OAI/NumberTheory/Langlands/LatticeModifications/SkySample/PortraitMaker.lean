module

public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Portrays.Portrait
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial
import OAI.NumberTheory.Langlands.PortraitTrial
import OAI.NumberTheory.Langlands.FormalSpecTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.FormalSpecGap
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! The unary horizontal sample portrait. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SkySample

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve Tower ArithmeticShtukas Filter Topology

private def bundle {C : Ac} {S T : PP C}
    (app : ∀ {X}, S.pred X → T.pred X)
    (top : ∀ {X}, app (⊤ : S.pred X) = ⊤)
    (bot : ∀ {X}, app (⊥ : S.pred X) = ⊥)
    (pl : ∀ {X Y} (f : Mor X Y) x y, app (S.map f x ⊔ y) = T.map f (app x) ⊔ app y)
    (mi : ∀ {X Y} (f : Mor X Y) x y, app (x ⊓ S.pre f y) = app x ⊓ T.pre f (app y)) :
    S.Hom T where
  app x := app x
  app_top := top
  app_bot := bot
  app_sup x y := by simpa using pl (aid _) x y
  app_inf x y := by simpa using mi (aid _) x y
  app_map f x := by simpa [bot] using pl f x ⊥
  app_pre f x := by simpa [top] using mi f ⊤ x

variable {R : Arith} [SlopeTensor R] [NeutralTensor R] {v : R.Place} [v.Central] [v.canSpec.Good] [EvalRank]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}]
  [TensorMeasured (FG C)]

omit [EvalRank] [GenericKit] [SlopeTensor R] in
private lemma raw_cyl {X : R.N} (Y : R.N) (x : R.wires.pred X) :
    R.wires.ten.cyl Y x = Sb.tensor (X := (R.ofN X).gen) x (⊤ : (R.ofN Y).Cut) := by
  have : ((R.nInclT.seq R.genT).mul X Y).hom = aid _ :=
    (Mor.aid_seq (R.gen.map _)).trans (R.gen.map_aid (R.nIncl (tObj X Y)))
  apply ((R.nInclT.seq R.genT).wireSys_cyl x Y).trans
  rw [this, Mor.aid_push, Sb.tensor_top]
  rfl

variable (s : SkySample v C)

private theorem via_gap {S : R.wires.Sub}
    (hg : ∀ {X Y} (f : Mor X Y) (x : S.sys.pred X) (y : S.sys.pred Y),
      v.canSpec.GapAt s.h.toLocalExact (R.ofN X) (R.ofN Y) (R.nObj.map f) (S.incl x) (S.incl y)) :
    ∃ r : Still S.sys s.projection, s.Portrays r := by
  have hr := v.canSpec.spGenRank_eval s.h.toLocalExact s.e s.k
  let φ : S.sys.Hom (s.projection.seq (genT C)).wireSys :=
    bundle (fun {X} x => v.canSpec.spGen s.h.toLocalExact (R.ofN X) (S.incl x))
      (v.canSpec.spGen_top ..) (v.canSpec.spGen_bot ..)
      (fun f x y => (hg f x y).plus hr) (fun f x y => (hg f x y).minus hr)
  refine ⟨⟨φ, ?_, fun {X} x => hr (R.ofN X) (S.incl x)⟩, fun _ => rfl⟩
  intro Y X x
  have h := v.canSpec.spGen_tensor s.h (R.ofN X) (R.ofN Y) (S.incl x) ⊤ hr
  rw [v.canSpec.spGen_top, Sb.tensor_top] at h
  refine Eq.trans ?_ h.symm
  exact congrArg (v.canSpec.spGen s.h.toLocalExact _) (raw_cyl Y (S.incl x))

private theorem via_long {S : R.wires.Sub}
    (hl : ∀ {X} (t : PPTrial S.sys.pred Empty X),
      Tendsto (fun d =>
        s.e.trialLen v.canSpec d R.nIncl t (fun x => S.incl x) Empty.elim / d)
        atTop (𝓝 (rk (t.read (fun x => x) Empty.elim)))) :
    ∃ r : Still S.sys s.projection, s.Portrays r := by
  apply s.via_gap
  intro X Y f x y
  unfold Specialization.GapAt
  refine tendsto_nhds_unique (tendsto_gap_push_genRed (s.projection.map f)
    (v.canSpec.spGen s.h.toLocalExact (R.ofN X) (S.incl x))
    (v.canSpec.spGen s.h.toLocalExact (R.ofN Y) (S.incl y))) ?_
  rw [gap_eq]
  refine ((hl (.sup (.map f (.cut x)) (.cut y))).sub (hl (.cut y))).congr ?_
  intro d
  rw [← sub_div, ← s.readTrial, ← s.readTrial, gap_eq]
  rfl

variable {B : Base} [SlopeTensor B.R] [NeutralTensor B.R] (T : Tower B)
variable [(Level.full : T.Level).CompactLaws] [(Level.full : T.Level).WireTrialLaws]

public theorem exists_portrait_compact (w : Option Nat.Primes) [(B.compact w).Central]
    [(B.compact w).canSpec.Good] (s : SkySample (B.compact w) C) :
    ∃ r : Still T.D.sub.sys s.projection, s.Portrays r := by
  let L : T.Level := Level.full
  apply s.via_long
  intro X t
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [L.wireTrialLen_atTop t (fun x => x) Empty.elim ε he] with d hd
  specialize hd (L.compactPt w s.e)
  rw [Level.wireTrialLen_compactPt] at hd
  rw [Real.dist_eq]
  exact hd

public theorem exists_portrait {p : Nat.Primes} [(B.prime p).Central]
    [(B.prime p).canSpec.Good] (s : SkySample (B.prime p) C) :
    ∃ r : Still T.D.sub.sys s.projection, s.Portrays r :=
  letI : (B.compact (some p)).Central := inferInstanceAs (B.prime p).Central
  letI : (B.compact (some p)).canSpec.Good := inferInstanceAs (B.prime p).canSpec.Good
  exists_portrait_compact T (some p) s

end OAI.NumberTheory.Langlands.LatticeModifications.SkySample
