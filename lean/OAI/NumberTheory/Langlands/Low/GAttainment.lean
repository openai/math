module

public import OAI.NumberTheory.Langlands.Low.Generic
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecAttained
import OAI.CategoryTheory.Langlands.SaturatedDown
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Generic attainment reconstructed from all finite windows. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {N C : Ac.{0}} [Tensor N]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] [LengthComplete C]
    (F : TFun N (FB C))

open Filter
variable [GenericKit.{0}]

private def ladder {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) :
    WireSys.Spec.Ladder (genSpec F hb) (genSpec F ha) where
  proj {X} := (down (F X) h).push
  sp p := genRed_down p h
  cyl {X} Y p := by
    change Sb (win b (F X)) at p
    change (down _ h).push ((port F hb).cyl Y p) = (port F ha).cyl Y ((down _ h).push p)
    rw [port_cyl, port_cyl, ← Mor.seq_push, ← down_nat, Mor.seq_push]
    congr 1
    change (tMap (down (F X) h) (down (F Y) h)).push _ = _
    rw [Sb.push_tensor, Mor.push_top, (epic_down _ h).range]
  lip := by
    use b / a
    intro X p q
    change dist ((port F ha).tag ((down _ h).push p)) ((port F ha).tag ((down _ h).push q))
      ≤ b / a * dist ((port F hb).tag p) ((port F hb).tag q)
    rw [Porthole.dist_tag, Porthole.dist_tag, div_mul_eq_mul_div,
      show (port F hb).W = b from rfl, mul_div_cancel₀ _ hb.ne']
    exact div_le_div_of_nonneg_right ((down (F X) h).dist_push_le p q) ha.le

public theorem genPort_attained
    (h : ∀ {d} (hd : 0 < d), (port F hd).sys.Attained) :
    (genPort F).sys.Attained := by
  refine WireSys.Spec.attained
    (fun i : {d : ℝ // 0 < d} => genSpec F i.prop) (fun i => h i.prop) ?_ ?_
  · intro X p q r hr
    change Sb (gen C (F X)) at p q
    change dist ((genPort F).tag p) ((genPort F).tag q) ≤ _
    rw [Porthole.dist_tag, show (genPort F).W = 1 from rfl, div_one, dist_eq_rdist]
    apply le_of_tendsto (tendsto_rdist_genRed p q)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    have e : dist ((port F hd).tag (genRed d p)) ((port F hd).tag (genRed d q)) ≤ r :=
      hr ⟨d, hd⟩
    rwa [Porthole.dist_tag, dist_eq_rdist] at e
  intro X x hproj hrk
  let y (d : ℝ) : Sb (win d (F X)) := if hd : 0 < d then x ⟨d, hd⟩ else ⊥
  let r := rk (x ⟨1, one_pos⟩)
  have sat : Saturated y := by
    refine saturated_of_down (len_faithful C) y ?_ (r := r) ?_
    · intro d e hde
      rcases le_or_gt d 0 with hd | hd
      · exact sb_win_nonpos hd _ _
      · have he := hd.trans_le hde
        rw [show y d = _ from dite_eq_left hd, show y e = _ from dite_eq_left he]
        exact hproj ⟨e,he⟩ ⟨d,hd⟩ (ladder F hd he hde)

    intro d
    unfold y
    split
    · next hd =>
        rw [max_eq_left hd.le, mul_comm, ← div_eq_iff hd.ne']
        exact hrk ⟨d,hd⟩ ⟨1, one_pos⟩
    · next hd => rw [Length.sb_bot, max_eq_right (not_lt.mp hd), zero_mul]
  obtain ⟨p, hp⟩ := (genRedIso (F X)).surjective ⟨y, sat⟩
  refine ⟨p, fun i => ?_⟩
  have hh : genRed i.val p = y i.val := congrFun (congrArg Subtype.val hp) i.val
  exact hh.trans (dite_eq_left i.prop)

end OAI.NumberTheory.Langlands.Low
