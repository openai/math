module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Rebate
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Burn
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Till
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Score
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Palm scoring by marks

A family of marks on the years signs the salary discrepancy. In correction
mode, positive marks eventually kill the incoming blade step; thus they
kill the sustained part, and zero debt there propagates through the seal.
In the invariance mode one mark passes through the outgoing step; thus the
debt of every sustained generator agrees with the debt limit from full
generators, as needed to inherit invariance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open CategoryTheory DG Lab _root_.Filter Topology
open Catalog (family)

variable {I ι κ : Type} {U : UFrame I}
  {L : Lab ι} {M : Lab κ} {p : Route ι κ} {B : Catalog U M} {d : ℕ}

open Keel Collapse Graph.Rep
open Venue (Writer promote)

variable {X : Scene M} {n : Seal.Mode} {x : ∀ i, (yard.box X.seed).Rep (B.C i).Obj}
  {a : Writer κ} {y : ∀ i, (B.C i).Obj → ℂ}

variable [Finite κ]

structure Audit (B : Catalog U M) {G : Graph}
    (x : ∀ i, (yard.box G).Rep (B.C i).Obj)
    (twins : G.Obj → G.Obj → Prop)
    (spec : BP.Spec κ)
    (y : ∀ i, (B.C i).Obj → ℂ)
    (m : ∀ i, ℚ≥0 → Mark (B.C i)) (v : κ → ℝ) : Prop where
  stamp (q) : Stamp B spec.writer y (fun i => m i q) ((q : ℝ) • v)
  adds (i) : Mark.Adds (m i)
  drop : spec.exact → ∀ t q, 0 < q →
    ∀ᶠ i in U.f, Drop (m i q) ((x i).map (hop t 1))
  pass : ¬spec.exact → ∀ t, ∀ᶠ i in U.f, Pass (m i 1) ((x i).map (hop t 2))
  steady : ¬spec.exact → ∀ t u, twins t u → ∀ i,
    bill B spec.writer y i ((x i).obj (2,t)) = bill B spec.writer y i ((x i).obj (2,u))

variable {k : ℝ} (h : Loop L p B d) (s : Salary L p B k y)
  {twins : X.seed.Obj → X.seed.Obj → Prop} {spec : BP.Spec κ}
  {m : ∀ i, ℚ≥0 → Mark (B.C i)} {v : κ → ℝ} (w : Audit B x twins spec y m v)
  (xr : X.Ready) (u : (X.sec n).Staffed)
  [BookLaw] [Price.InitialAPI]

namespace Run

variable (R : Run X n B x)

def collect (R : Run X n B x) (y : ∀ i, (B.C i).Obj → ℂ) :=
  R.f.collect 1 (B.bup.take y)

include h u

omit [Finite κ] [Price.InitialAPI] in
theorem leg : (X.sec n).Leg B.book M (.id _) (.id _) R.f 1 :=
  Venue.Leg.of_shows u h.licenseB.toStaffed R.sees.shows

omit [Finite κ] in
include s in
theorem funds : (X.sec n).Funds (p L.base) k (R.collect y) :=
  (s.take_funds h).collect_quotes (R.leg h u h.base)

omit [Finite κ] in
include s in
theorem through : (X.sec n).Through M.base (R.collect y) :=
  (R.leg h u).through ((s.cash h).take_through h.stock.inPrint)


omit [Price.InitialAPI] in
theorem balance (z) : debt (X.sec n) a (R.collect y) z =
    debt B.book a (B.bup.take y) (R.f.obj z) := by
  have e := (R.leg h u).writer u h.licenseB.toStaffed.here a z
  rw [Venue.promote_id, one_smul] at e
  rw [debt, collect, DMap.collect_one, debt, e]
  rfl

include s w

theorem steady (c : ¬spec.exact) {t r} (e : twins t r) :
    debt (X.sec n) spec.writer (R.collect y) ((X.gen n).obj t) =
    debt (X.sec n) spec.writer (R.collect y) ((X.gen n).obj r) := by
  have g (j) : Tendsto (fun i => bill B spec.writer y i ((x i).obj (2,j))) U.f
      (𝓝 (debt (X.sec n) spec.writer (R.collect y) ((X.gen n).obj j))) := by
    have i : R.f.obj ((X.gen n).obj j) ≅ R.kept.obj j := isoAt R.sees.gen.some j
    rw [R.balance h u, (s.debt_isCharge h spec.writer).iso i]
    exact R.rebate h s (w.stamp 1) j (w.pass c j)
  exact tendsto_nhds_unique ((g t).congr (w.steady c t r e)) (g r)

include xr

theorem prescribed [SealLaw] [BUP.Law] (c : spec.exact) :
    R.collect y = fun z => spec.writer ((X.sec n).P.χ z) := by
  have b := h.stock.inPrint
  let l q := Mark.lift B.bup fun i => m i q
  have add : Mark.Adds l :=
    Mark.Trace.adds (b.valid.evExact b.thin) b.valid (fun q => (w.stamp q).trace h)
      (Eventually.of_forall w.adds)
  have grow := xr.restrict n.finite_le R.sees
  have inc (t) : Burn l (R.kept.obj t) :=
    fun q pos => R.drop h (w.stamp q) t (w.drop c t q pos)
  have cuts := fun z => Burn.cut add b.bench (fun q => (w.stamp q).translates h) (z := z)
  apply debt_ext xr u (R.through h s u)
  intro z
  have eq := xr.finite grow (Burn.stable add) inc cuts z 1 one_pos
  apply sub_eq_zero.mp
  change debt _ _ _ _ = _
  rw [R.balance h u, ← (s.debt_isCharge h spec.writer).iso
    (DMap.objComp (X.grow .finite n) R.f z)]
  exact sub_eq_zero.mpr ((w.stamp 1).sign h s _ eq)

end Run

variable [SealLaw] [BUP.Law] {A : Scene L} {n' : Seal.Mode} {r : A.seed.Map X.seed}

abbrev play (X : Scene M) (n : Seal.Mode) (r : A.seed.Map X.seed)
    (twins : X.seed.Obj → X.seed.Obj → Prop) : BP.Gadget A M where
  V := X.sec n
  g := (X.gen n).pre r
  twins x y := ∃ i j, twins i j ∧ (X.gen n).obj i = x ∧ (X.gen n).obj j = y

include h s w xr

theorem Audit.score {wage}
    (run : Sustain X n B x)
    (ok : BP.Valid n' p (play X n r twins))
    (c : Contract n' p B (fun i => ((x i).col 2).pre r) y wage) :
    BP.Score n' p (play X n r twins) spec k wage := by
  obtain ⟨R⟩ := run.run
  have u : (X.sec n).Staffed := ok.license.toStaffed
  have e := R.prescribed h s w xr u
  refine ⟨R.collect y, (R.through h s u).isCharge, R.funds h s u,
    R.square h ok.ready ok.staffed ok.license s ok.sold c,
    fun pos z => congrFun (e pos) z, ?_⟩
  rintro _ _ ⟨i,j,t,rfl,rfl⟩
  by_cases pos : spec.exact
  · simp only [e pos, play, sub_self]
  · exact R.steady h s w u pos t

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
