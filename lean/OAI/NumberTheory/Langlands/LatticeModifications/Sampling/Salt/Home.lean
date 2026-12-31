module

public import OAI.NumberTheory.Langlands.AG.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Torque
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.LoftDim
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.GD.Discrete

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

open Brooke
variable {C : Coast D O σ d} [ChartDimAPI R.k]

private lemma thin {X : Space R.k} (hx : Charted X) {n : ℕ} (h : PureDim X n) :
    DimLE X n := by
  have := hx.noetherian
  have := hx.t0
  have := hx.quasiSober
  simpa [DimLE] using h.dim_le

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]

lemma Spring.small (h : Spring C) :
    DimLE C.Y.special.space (S.overhead O.level + d) := by
  rw [← O.count_eq]
  exact thin h.firm.sp h.firm.pure_sp

lemma Spring.wash [Finite σ] [Brooke.Sound R] [MeadowQP R.toGround]
    (h : Spring C) {z : ECy C.Y.space (S.overhead O.level + d + 1)}
    (f : C.Y.Flow z) :
    Wash C.Y.vRaw C.Y.generic (Deck.deckOp S O.level σ) z := by
  let := Fintype.ofFinite σ
  have bs := Bay.strand S O.level
  have me : PerfectQP (R.meadow σ) := MeadowQP.pqp _
  refine ⟨C.valid.charted, ?_, rect_perfect (prod.isPullback ..) bs me, ?_,
    Bay.generic.preimage (continuous_ptMap O.t) |>.preimage (continuous_ptMap C.Y.map),
    C.valid.dense, fun u hu e => ⟨h.firm.raw u hu.etale e, f u hu e⟩⟩
  · simpa [O.count_eq] using thin C.valid.charted h.firm.pure
  · have w := Brooke.Sound.rect_dim (prod.isPullback ..) bs.charted me.charted
      (strand_dim S O.level) (Fid.meadow_small R σ)
    have e := C.dim
    simp only [Nat.card_eq_fintype_card,S.card_rung] at e
    convert w using 1
    omega

-- use Gauge.farm by giving an auxiliary arrow field containing all time-preserving pairs
omit [NeZero O.level] [ChartDimAPI R.k] [Good (pt R.k)] [ChartChow R.k] in
lemma Coast.spark_eq [Brooke.Gauge R] (C : Coast D O σ d) :
    (spark O).base C.zone.flip = eulerAt C.Y.timeSec C.Y.spIncl := by
  let sq := C.zone.flip.paste_horiz (origin_pb S O.level)
  let sq' : IsPullback (toPt _) C.Y.spIncl R.origin C.Y.t := sq
  let gd : GD.Map C.Y.special.gd (GD.discrete R.line) (toPt _ ≫ R.origin) :=
    ⟨toPt _ ≫ R.origin, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  let aux : Farm O := {
    space := C.Y.space
    gd := (GD.discrete R.line).restrict C.Y.t
    t := C.Y.t
    invariant a := a.edge.tgt.symm.trans a.edge.src
    special := C.Y.special
    spIncl := C.Y.spIncl
    t_spIncl x := congrArg (fun f => Space.Hom.app f x) sq'.w.symm
    gdSp := gd.lift C.Y.spIncl sq'.w.symm }
  change ((tick R).base _).base _ = _
  rw [Op.base_base]
  exact Brooke.Gauge.farm aux sq'

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
