module

public import OAI.NumberTheory.Langlands.LatticeModifications.J.Congruence
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tablet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris

/-!
Verification surface for the second normalization check in the Fiducial path.
Anchors the unit of vertical multiplicity to the marker orientation.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Shape

open Topology.Langlands

variable {R : Roster} (S : Shape R)

abbrev unfoldMat {A : R.Alg} (x : S.atlas ⊤ A) :=
  Matrices.map (R.unjet A) x

/-- Check frame and chain convention simultaneously; on perfect tests. -/
structure Indication (A : R.Alg) [PerfectRing A R.p] : Prop where
  lifts {l : ℕ∞} (hl : 0 < l) :
    Function.Surjective ((S.forget (m:=l) le_top).app (A:=A))
  bridge {m l : ℕ∞} (h : S.Fits m l) (x : S.atlas ⊤ A) :
    (S.bridge h).app ((S.forget le_top).app x) = S.track m (S.unfoldMat x)
  chain (b : Badge S A) (i : R.I) :
    (b.pole.1 i).val =
      Chain.pt ((S.unfoldMat b.data i).steps.gauge
        (Gauge.ghost (R.ratF A (b.g i))))
  aux (b : Badge S A) : b.pole.2 = fun j => S.lamp j (S.unfoldMat b.data)
  moves (b : Badge S A) (j : R.JAll) :
    (j • b).pole = (S.translatePole j).app b.pole ∧
    (j ∈ b.stabilizer ↔ (S.translatePole j).app b.pole = b.pole)
  skips (b : Badge S A) (g : S.Actor ⊤ A) (h : g.Fits 0) :
    (b.act g h).pole = b.pole
  relate (b c : Badge S A) (e : b.pole = c.pole) :
    ∃! g : S.Actor ⊤ A, ∃ h : g.Fits 0, b.act g h = c
  covers [IsLocalRing A] : Function.Surjective (Badge.pole (S:=S) (A:=A))

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [MarkerOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E]
  [ChartChow R.k] [Good (pt R.k)]

/-- Ratio convention, including that compositions are used in BRep setting. -/
structure RatioSpec {k : Type} [Field k] [ChowBM k] [Biv (Space k)] {X Y : Space k} {f : Y ⟶ X}
    (low : Op X.toPt) (high : Op Y.toPt) (through : Op f) : Prop where
  base : BRep X.toPt
  rep : BRep f
  ratio (b : Op f) : low.thenAs b rfl = high ↔ b = through

variable {a l : ℕ} [NeZero l] {q : Eon} {X : Space R.k}

/-- Test with operation over a point in T. -/
def PlumbAt {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    {T Y : Space k} {p : pt k ⟶ T} (α : Op p)
    (g : Y ⟶ T) [Good Y] (y : Y (baseAlg k)) (c : CH Y) : Prop :=
  ∃ i : pt k ⟶ pb g p, OpenImm i ∧ BFlat i 0 ∧ PerfectQP (pb g p) ∧
    (i ≫ pb.fst ..).app () = y ∧ ∀ [Good (pb g p)],
    (flatOp i).eval (α.act (pb.isPullback ..).flip c) = ptClass _

/-- Calibration check via **all** valid lease stages. -/
structure Bearings (f : X ⟶ S.atlas l) (b : Badge S (baseAlg R.k))
    (w : pt R.k ⟶ S.poles) (v : q.Valid S a) (h : (l : ℕ∞) ≤ q.l) : Prop where
  classifies [Good X] :
    ∃ d : S.lease q.t v.fits w ⟶ pb (S.forget h) f,
      d ≫ pb.fst .. = pb.snd .. ∧ BProper d ∧
      ∀ z : ECy X (S.overhead l),
      ((S.rawDegree l).mass f z = 1 / R.Haar.real b.stabilizer ↔
       BM.push d (S.stampClass q.t v.fits w) =
         (S.stampCount q.t v.fits w b : ℚ) •
         ((S.forgetOp h).base (pb.isPullback ..)).eval (ECy.eval (𝟙 _) z))
  counted : 0 < S.stampCount q.t v.fits w b
  volume : R.Haar.real b.stabilizer = S.stampCount q.t v.fits w b *
    R.Haar.real (Subgroup.pi Set.univ (fun _ : R.I => J.congruence R.p R.k R.n R.σ q.t))
  raised_dim : DimLE (pb (S.forget h) f) (S.overhead q.l)
  lease_dim : DimLE (S.lease q.t v.fits w) (S.overhead q.l)
  orbit : PerfectQP X
  raised : PerfectQP (pb (S.forget h) f)
  lease : PerfectQP (S.lease q.t v.fits w)
  raiseNorm : RatioSpec (S.atlasOp l) (S.atlasOp q.l) (S.forgetOp h)
  bridgeNorm : RatioSpec (S.trimOrient q.m) (S.atlasOp q.l) (S.bridgeOp v.fits)
  sharedTest [Good X] [Good (pb (S.forget h) f)] [Good (S.lease q.t v.fits w)]
      (z : ECy X (S.overhead l)) (hz : (S.rawDegree l).mass f z = 1 / R.Haar.real b.stabilizer) :
    ∃ (T : Space R.k) (g : S.atlas q.l ⟶ T) (p : pt R.k ⟶ T) (α : Op p), PerfectQP T ∧
      (∀ y, y.val.1 = b.low q.l → PlumbAt α (pb.fst (S.forget h) f ≫ g) y
        (((S.forgetOp h).base (pb.isPullback ..)).eval (ECy.eval (𝟙 _) z))) ∧
      ∀ d, d.val.2 = b.low q.l → PlumbAt α (pb.snd _ _ ≫ g) d (S.stampClass q.t v.fits w)

/-- Calibration check for each badge. -/
structure Azimuth (f : X ⟶ S.atlas l) (b : Badge S (baseAlg R.k)) : Prop where
  unit : ∃! z, (S.rawDegree l).mass f z = 1 / R.Haar.real b.stabilizer
  begin_at : ∃ w : pt R.k ⟶ S.poles, b.pole = w.app () ∧ ∃ a, S.WithinCores w a
  reach (a : ℕ) : ∃ q : Eon, q.Valid S a ∧ (l : ℕ∞) ≤ q.l
  all (w : pt R.k ⟶ S.poles) (eq : b.pole = w.app ())
    {a} (bound : S.WithinCores w a) {q : Eon} (v : q.Valid S a) (h : (l : ℕ∞) ≤ q.l) :
    S.Bearings f b w v h

structure Protractor : Prop where
  convention (A : R.Alg) [PerfectRing A R.p] : S.Indication A
  aux (j : S.Aux) :
    let P := ProjSpace (pt R.k) (S.auxIndex j)
    BEquiv (perfection.proj R.p P) ∧ ∃ d, BFlat P.toPt d
  positive (b : Badge S (baseAlg R.k)) :
    IsCO b.stabilizer ∧ 0 < R.Haar.real b.stabilizer
  check {l : ℕ} [NeZero l] {X : Space R.k} (f : X ⟶ S.atlas l)
    (b : Badge S (baseAlg R.k)) :
    Cup.Thin (S.gd l) (S.overhead l) f → IrreducibleSpace X.Pt →
    ∀ x, b.low l = f.app x → S.Azimuth f b

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
