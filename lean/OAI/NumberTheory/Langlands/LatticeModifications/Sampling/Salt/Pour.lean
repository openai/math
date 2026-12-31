module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeRise
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

open Brooke

variable {P : Layer S}
  {C : Coast D O σ d} {C' : Coast D P σ d}
  [NeZero P.level] {u : Floe C' C} (w : Dock u)
  [ChartDimAPI R.k] [Brooke.Sound R] [MiniEtaleAPI R.k]

local notation "n" => S.overhead O.level + d
local notation "n'" => S.overhead P.level + d

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [ECyAPI R.k] [Brooke.Gauge R] [MeadowQP R.toGround] [Finite σ] [FlatAPI R.k] [Slick R.k]
  [AngleLaw R] [RiseAPI R]

public lemma Floe.pour (u : Floe C' C) (h : Spring C) (h' : Spring C')
    {z : ECy C.Y.space (n + 1)} {z' : ECy C'.Y.space (n' + 1)}
    (hz : C.Y.Flow z) (hz' : C'.Y.Flow z') :
    (u.p.spTether (S.forgetOp u.p.le)).app u.sp n' (C.Y.fall z n) = C'.Y.fall z' n' := by
  have := h.firm.closed.mono
  obtain ⟨w⟩ := u.dock
  obtain ⟨B,lift⟩ := w.rise h h' hz hz'
  have pb := w.left.paste_vert C.zone.flip
  have lo := Bay.strand S O.level
  have hi := Bay.strand S P.level
  have raw := Bay.raw S O.level
  have raw' := Bay.raw S P.level
  have := lo.good
  have := hi.good
  have := raw.good
  have := raw'.good
  have hp := (hi.rep lo.charted u.ice).base w.top
  have hv := (raw'.rep hi.charted _).base w.mid
  have hq := (raw'.rep raw.charted _).base w.left
  have hincl := (raw.rep lo.charted _).base C.zone.flip
  have tooth :
      ((cog O P u.ice).base w.top).thenAs ((spark P).base w.mid) w.right.w =
        ((spark O).base C.zone.flip).thenAs ((S.forgetOp u.p.le).base w.left)
          (show _ = w.q ≫ C.Y.spIncl from rfl) := by
    have e := congrArg (fun op => Op.base op pb) (meshed O P u.ice u.p.le u.edge.w)
    rw [Op.thenAs_base _ _ (.of_good _) (.of_good _) w.top w.mid w.right.w,
      Op.thenAs_base _ _ (.of_good _) (.of_good _) C.zone.flip w.left rfl] at e
    exact e
  have deg : (cog O P u.ice).HasDegree (n + 1 - (n' + 1)) := by
    convert cog_degree O P u.ice using 1; omega
  have fg := S.forgetOp_degree u.p.le
  have dg : (S.forgetOp u.p.le).HasDegree (n - n') := by convert fg using 1; omega
  have d0 : (spark O).HasDegree (n + 1 - (n)) := by
    rw [add_sub_cancel_left]; exact Brooke.Gauge.tick_degree.base _
  have d1 : (spark P).HasDegree (n' + 1 - (n')) := by
    rw [add_sub_cancel_left]; exact Brooke.Gauge.tick_degree.base _
  have rise := u.p.rises C.valid.layer C'.valid.layer (NeZero.pos _)
  obtain ⟨mj,via⟩ := rise.via u.sp h.firm.sp w.left w.j w.jb w.jq
  rw [via fg h.small (show n - n' = _ by omega)]
  change ECy.pull w.j (ECy.cap ((S.forgetOp u.p.le).base w.left) n' (C.Y.fall z n)) = _
  unfold Deck.fall
  rw [← C.spark_eq,
    ← ECy.cap_thenAs C.valid.charted h.firm.sp B.Z hincl hq h.small B.Zdim
      (d0.base C.zone.flip) (dg.base w.left) rfl,
    ← tooth,ECy.cap_thenAs C.valid.charted B.W B.Z hp hv B.Wdim B.Zdim
      (deg.base w.top) (d1.base w.mid),
    B.mini.pull_cap mj B.W B.Z C'.valid.charted h'.firm.sp hv B.Zdim
      (d1.base w.mid) w.high,
    ← lift,Op.base_base, Op.base_congr (t := C'.zone.flip) _ w.jb w.ia,C'.spark_eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
