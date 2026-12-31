module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot.Plan.KnotWidth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot.KnotJet
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sprout
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Check

/-!
# Realizing a picker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Knot

open OC Sprout Filter
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac

variable [RawAPI] {s : Scale} {B : Base} [B.Valid]
  (r : Realization s B) {F : LField}

omit [B.Valid] in
private lemma play_seq (X Y Z T : Wire s)
    {u : Mat X.space Y.space F} {v : Mat Y.space Z.space F}
    {u' : Mat X.space T.space F} {v' : Mat T.space Z.space F}
    (hu : u.Admissible) (hv : v.Admissible)
    (hu' : u'.Admissible) (hv' : v'.Admissible)
    (e : ∀ᶠ i in s.U, u.seq v i = u'.seq v' i) :
    r.map X Y u ≫ₐ r.map Y Z v = r.map X T u' ≫ₐ r.map T Z v' := by
  rw [← (r.good F).seq hu hv, ← (r.good F).seq hu' hv']
  exact (r.good F).congr ((RawAPI.admission s F).seq hu hv) e


private lemma play_sum (X Y : Wire s) {ι : Type} [Fintype ι]
    {u : ι → Mat X.space Y.space F} {v : Mat X.space Y.space F}
    (grade : X.space.grade = Y.space.grade) (ok : ∀ a, (u a).Admissible)
    (e : ∀ᶠ i in s.U, ∑ a, u a i = v i) :
    ∑ a, r.map X Y (u a) = r.map X Y v := by
  have key (t : Finset ι) : (∑ a ∈ t, u a).Admissible ∧
      ∑ a ∈ t, r.map X Y (u a) = r.map X Y (∑ a ∈ t, u a) := by
    classical
    induction t using Finset.induction with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      exact ⟨(RawAPI.admission s F).zero grade, ((gLect r F).zero X Y grade).symm⟩
    | insert a t ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha,ih.2]
      exact ⟨(RawAPI.admission s F).add (ok a) ih.1,
        ((r.good F).add (ok a) ih.1).symm⟩
  obtain ⟨hu,h⟩ := key Finset.univ
  refine h.trans ((r.good F).congr hu ?_)
  filter_upwards [e] with i eq
  rw [Finset.sum_apply, eq]


namespace Plan

variable {l : Lens} (p : Plan l)

private def runPass :=
  r.map (bin s p.y) (bin s p.w) (p.passM s ⊥)

private def runChop :=
  r.map (bin s p.w) (bin s (p.w-l.f)) (p.chopM s ⊥)

private def runSend (a : l.Row) :=
  r.map (pair s p.y l.f) (pair s (p.w-l.f) l.f) (p.sendM s ⊥ a)

private lemma spin (z : DyadRoot) :
    (axes r p.y).rot z ≫ₐ p.runPass r =
      p.runPass r ≫ₐ (axes r p.w).rot (z ^ l.n.factorial) := by
  obtain ⟨F,hz,hj⟩ := ((root_event z).and (root_event (z ^ l.n.factorial))).exists
  rw [rot_view r hz, rot_view r hj, runPass,
    ← r.full.incl (bot_le : ⊥ ≤ F) (p.pass_paid s).adm, pass_map]
  refine play_seq r (bin s p.y) (bin s p.y) (bin s p.w) (bin s p.w)
    (paid_unit hz).adm (p.pass_paid s).adm (p.pass_paid s).adm (paid_unit hj).adm ?_
  rw [unit_power hz hj]
  exact (cycle s hz (depth l).le).mono fun i hi => pass_rot _ hi


private lemma send_sum :
    ∑ a, p.runSend r a = (p.runPass r ≫ₐ p.runChop r) ⊗ₐ aid _ := by
  have ok := (RawAPI.admission s ⊥).seq (p.pass_paid s).adm (p.chop_fair s).adm
  rw [runPass, runChop, ← (r.good ⊥).seq (p.pass_paid s).adm (p.chop_fair s).adm]
  apply Eq.trans _ ((tensor_map r ⊥ (bin s p.y) (bin s (p.w-l.f))
    (bin s l.f) (bin s l.f) ok ((gLect r ⊥).ok_id _)).trans (by rw [(r.good ⊥).id]))
  refine play_sum r (pair s p.y l.f) (pair s (p.w-l.f) l.f) (Eq.refl 2)
    (fun a => (p.send_fair s a).adm) ?_
  filter_upwards [p.fits s] with i hi
  rw [Mat.tensor, Mat.id_apply]
  exact hi.send_sum


private lemma packet (a : l.Row) (z : DyadRoot) :
    (p.runSend r a).push (((axes r p.y).pkt (.ofDyad z) l.h).tensor ⊤) ≤
      Sb.tensor ⊤ ((axes r l.f).pkt (.ofDyad (z ^ Lens.step a)) (2*l.h)) := by
  obtain ⟨F,hz,hj⟩ := ((root_event z).and (root_event (z ^ Lens.step a))).exists
  rw [two_mul, runSend, ← r.full.incl (bot_le : ⊥ ≤ F) (p.send_fair s a).adm, send_map]
  have hh := l.pos.le
  refine connect
    ((source_pkt r hz hh p.long).tensor (source_id r F (bin s l.f)))
    ((sink_pkt r l.f hj (add_nonneg hh hh)).right (bin s (p.w-l.f)))
    (p.send_fair s a).adm ?_
  filter_upwards [p.fits s, wid_add s hh hh, wid_sub s l.f (add_nonneg hh hh)]
    with i hi add sub
  rw [unit_power hz hj, Mat.seq_apply, Mat.seq_apply, Mat.tensor, Mat.tensor,
    Mat.id_apply, Mat.id_apply]
  exact hi.send_dead _ a add sub


private lemma build {δ : ℝ} (wide : 0 < p.w) (room : l.f < δ*p.w) :
    Nonempty (Picker (axes r) l δ) := by
  refine ⟨{
    y := p.y
    r := l.f
    m := l.n.factorial
    W := p.w
    long := p.long
    depth := depth l
    power := l.n.factorial_pos
    wide := wide
    room := room
    pass := p.runPass r
    whole := (p.pass_paid s).integral r (bin s p.y) (bin s p.w)
    epic := Mor.epic_iff_range.mpr (RawAPI.onto r (bin s p.y) (bin s p.w)
      (p.pass_paid s).adm (p.pass_rank s))
    spin := p.spin r
    short := (shelf r (p.w-l.f)).gen
    chop := p.runChop r
    ker := ?_
    move := p.runSend r
    add := p.send_sum r
    packet := p.packet r
  }⟩
  have e := (sink_pkt r p.w (F := ⊥) DyadRoot.over_one (depth l).le).catch'
  rw [unitAt_one] at e
  exact e

end Plan

theorem pickers (kn : Knots) : Pickers (axes r) := by
  intro l δ hδ _
  obtain ⟨g⟩ := kn l.n
  obtain ⟨w,hw⟩ := exists_nat_gt (l.f/δ)
  have wp := Nat.cast_pos.mp ((div_pos (Plan.depth l) hδ).trans hw)
  exact Plan.build r ⟨g,w⟩ wp ((div_lt_iff₀' hδ).mp hw)

end Knot

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
