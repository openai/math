module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungQWatch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-! # Inverses by profile -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

open Dial

variable [Stations L] [Normal L]

private theorem profile_inverse (e : IsoA X Y) (he : (s L).rat e.hom) (p : L.Pt) :
    Profile (fun t => (s L).rank e.hom - (s L).q p t e.hom)
      (fun t => (s L).q p t e.inv) ((s L).depth p e.inv) := by
  obtain ⟨i,hi,m,n⟩ := lifts_iso he
  rw [iso_tgt, ← m, ← n]
  have h (t) : room L Y - (s L).q p t (L.liftArrow i.hom) =
      (W L Y).obsDefect (W L X) (speed p t) i.inv := by
    obtain ⟨w,sc,hw⟩ := Normal.watch p t
    rw [obs_q L p hi, ← hw,Bundle.obsRank,Bundle.obsDefect,
      hi.im_eq_domain,w.regular.apply_bundle,sc,one_mul,wire_space,sub_sub_cancel]
  rw [funext h]
  exact (Stations.reads _ hi.inv).prof

theorem inverse (e : IsoA X Y) : (s L).Inverse (s L) e.hom e.inv where
  rat := rat_inv
  height := height_inv
  strictAt {p} h := by
    rw [eq_comm,← sub_eq_zero,← (profile_inverse L e h.rat p).nonneg]
    exact ⟨fun k => k.ok, fun k => ⟨rat_inv h.rat,k⟩⟩
  pole h := (profile_inverse L e h.rat _).pole

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
