module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Nominal
public import OAI.NumberTheory.Langlands.AG.Cup.Probe.Receipt

/-!
# Arena calibration by a trim exhibit
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)

open GD

/-- Geometry needed for arena calibration. leave adds pure jet dimension
and the bridge moves to raw overhead. -/
class ExhibitLaw : Prop where
  arena : PerfectQP S.arena
  trim (m : ℕ) : PerfectQP (S.trim m)
  bridge {l m : ℕ} (h : S.Fits m l) : PQPRep (S.bridge h)
  left {m : ℕ} {X Z : Space R.k} {f : Z ⟶ S.arena}
      {w : X ⟶ Z} {g : X ⟶ S.trim m} (sq : IsPullback g w (S.leave m) f)
      (cz : PerfectQP Z) {d : ℤ} (hd : DimLE Z d) :
      PerfectQP X ∧ DimLE X ((R.jetDimens m : ℤ) + d)
  right {l m : ℕ} (h : S.Fits m l)
      {X Y : Space R.k} {g : X ⟶ S.trim m}
      {u : Y ⟶ X} {p : Y ⟶ S.atlas l} (sq : IsPullback p u (S.bridge h) g)
      (cx : PerfectQP X) {d : ℤ} (hd : DimLE X ((R.jetDimens m : ℤ) + d)) :
      PerfectQP Y ∧ DimLE Y (S.overhead l + d)

variable {m l : ℕ} [NeZero l]


variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartChow R.k] [Good (pt R.k)]
  [ChernAPI R.k]

variable [ChartDimAPI R.k] [ECyAPI R.k] [ChowPointAPI R.k]
  [ArenaLaws R] [TrimOrientLaws R] [AngleLaw R]
  [S.ExhibitLaw] [S.Nominal]

/-- Exhibit calculation: a proper stage over the arena, cycle calibrated by a
relative operation. One exhibits a middle pullback over trim carrying equivariant
lifts of the line classes, whose stained product is pulled from the stage.
Only the raw pullbacks are required to lie in the port.
Here `d` is the effective dimension of the stage. -/
lemma exhibit (h : S.Fits m l)
    {Z X Y : Space R.k} {f : Z ⟶ S.arena}
    {w : X ⟶ Z} {g : X ⟶ S.trim m} (sq : IsPullback g w (S.leave m) f)
    {u : Y ⟶ X} {p : Y ⟶ S.atlas l} (s : IsPullback p u (S.bridge h) g)
    (cz : PerfectQP Z) {d : ℤ} (hd : DimLE Z d) (hf : PQPProper f)
    {G : GD X} {H : GD Y}
    {F : G.Map (S.street m) g} {P : H.Map (S.gd l) p}
    (cF : Cup.Cart F) (cP : Cup.Cart P)
    (U : H.Map G u) (e : P.arr ≫ (S.bridgeMap h).arr = U.arr ≫ F.arr)
    (ls : List G.lineR)
    (hlen : (ls.length : ℤ) = d)
    (port : ∀ x ∈ ls, linePull U x ∈ Cup.port H)
    (b : RA Z) (hb : (ls.map G.stain).prod = RA.pull w b)
    (α : Op f) (ha : α.HasDegree (S.dim - d))

    {n : ℤ} (hn : n = S.overhead l + d) (y : ECy Y n)
    (hy : ECy.eval (𝟙 _) y =
      ((S.atlasOp l).thenAs (α.base (s.paste_vert sq).flip)
        (show p ≫ _ = toPt Y from rfl)).eval (ptClass _)) :
    (S.rawDegree l).cup.app H p (ls.map (linePull U)) y =
      RA.area S.arenaOrient (RA.integral α b) := by

  have ca : PerfectQP S.arena := ExhibitLaw.arena
  have ct : PerfectQP (S.trim m) := ExhibitLaw.trim m
  obtain ⟨cx,dx⟩ := ExhibitLaw.left sq cz hd
  obtain ⟨cy,dy⟩ := ExhibitLaw.right h s cx dx
  have hg := hf.base sq.flip
  have fg := hf.bproper_of_target ca
  have gg := hg.bproper_of_target ct
  have pg := gg.base s.flip
  have ga := ca.good
  have gt := ct.good
  have gx := cx.good
  have gy := cy.good
  have gr := (S.sound_bridge h).rep.source
  let β := α.base sq.flip
  let t := (S.trimOrient m).eval (ptClass _)
  have deg := (ha.base sq.flip).eval ((S.strong_trimOrient m).degree.eval
    (pt_duality R.k).degree)
  have cl : β.eval t ∈ grade X ((R.jetDimens m : ℤ) + d) := by
    convert deg using 2
    ring
  obtain ⟨x,ex⟩ := ECy.exists_eval_id cx cl
  have ec : ECy.cap ((S.bridgeOp h).base s) n x = y := by
    apply ECy.eval_id_injective cy
    have dgb : (S.bridgeOp h).HasDegree ((R.jetDimens m : ℤ) + d - n) := by
      convert S.bridgeOp_degree h using 1
      rw [hn]; ring
    rw [ECy.eval_cap cx.charted cy.charted ((ExhibitLaw.bridge h).base s)
      (hn.symm ▸ dy) (dgb.base s) cx.chart (.id_horiz _),
      ← Op.eval, ex, hy]
    rw [Op.base_eval, Op.exchange, ← Op.base_eval, Op.thenAs_eval _ _ _ pg.rep,
      ← (S.sound_bridge h).eval, Op.thenAs_eval _ _ _ (S.sound_bridge h).rep]
    dsimp [β]
    rw [Op.base_base]

  let μ := (S.trimIntegral m).comp (push g)
  have read : ∀ j (z : ECy X j), Cup.Probe.pull g (S.trimProbe m) j z =
      μ (ECy.eval (𝟙 _) z) := by
    intro j z
    change (Algebra.linearMap ℚ ℝ) (S.trimIntegral m
      (ECy.eval (𝟙 _) (ECy.push g z))) = _
    rw [ECy.eval_push hg ct.chart (.id_horiz _)]
    simp [μ]
  rw [← ec,
    Nominal.formula h s cx.charted dx hg cF cP U e ls port
      (by rw [hlen]) (by rw [hlen,hn]) x,
    Cup.Probe.hits_read cx μ read,hb,ex,
    ← RA.read_integral (S.trimIntegral m) t gg β μ (fun _ => rfl),
    ← RA.pull_integral α fg sq.flip]
  dsimp [t]
  rw [← (S.sound_leave m).eval, Op.thenAs_eval _ _ _ (S.sound_leave m).rep]
  exact RA.read_pull _ _ _ _ (S.trimIntegral_leave m) _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
