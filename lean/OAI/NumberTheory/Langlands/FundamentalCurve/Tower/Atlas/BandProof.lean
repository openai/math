module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BandContact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.DiagMeetLong
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagMeetMono
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.BandPressure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Box lengths on diagonal bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

namespace Atlas

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    [TowerCompletionAPI] [LevelSourceAPI]
    (A : T.Atlas) [A.Valid] {w : ℝ} (hw : 0 ≤ w) {x u : Box (1/50)}

theorem unary_notch (q : LieQuotient T.K) (x : Box (1/50)) :
    A.unaryKernel hw x.profile = (A.proj_isTape (.lie q)).notch hw x.profile := by
  apply T.D.sub.incl.injective
  exact (A.isTape.label.kernel_profile A.isTape.tape hw x).trans
    ((A.proj_isTape _).label.kernel_profile A.isTape.tape hw x).symm

variable [HaveContact] [HaveUnaryGerm] [T.ProductLaws]

theorem band_ultimate (hn : Halo T) (hi : i ≠ y) (q : LieQuotient T.K)
    (hx : u.mass + x.mass ≤ w)
    {s : ℝ} (hs : (x.age + u.age) * u.band.upper ≤ s) (z : T.Z) :
    T.diagMeet y i z s (A.unaryKernel hw x.profile) (A.unaryKernel hw u.profile) =
      A.tape.mult * u.profile.interaction x.profile (TimeGroup.map q.proj z) := by
  rw [A.unary_notch hw q,A.unary_notch hw q]
  refine (A.proj_isTape _).ultimate hw hn hi z ?_ ?_ (fun b c hb hc =>
    (pressure b c hb hc).trans hs)
  · exact (mul_pos (add_pos x.pos u.pos) u.band.upper_pos).le.trans hs
  · rwa [Box.mass_profile,Box.mass_profile]


theorem band_contact [ChamberGrade] (hn : Halo T) (hn' : Needle T) (hi : i ≠ y)
    (hb : x.band = u.band) (h : x.mass + u.mass < w) :
    A.BandContact y i hw x u := by
  let q : LieQuotient T.K := ⊥
  have eq (s) : A.bandLength y i hw x u s =
      T.diagMeet y i 1 s (A.unaryKernel hw x.profile) (A.unaryKernel hw u.profile) := by
    rw [bandLength,kernel_axis,kernel_axis]
    rfl
  have hlong {s} (hs : (x.age + u.age) * u.band.upper ≤ s) :
      A.bandLength y i hw x u s = A.tape.mult * x.age * u.moment := by
    rw [eq,A.band_ultimate hw hn hi q ((add_comm ..).trans_le h.le) hs,
      map_one, band_interaction hb,mul_assoc]
  refine ⟨?_, ?_, hlong⟩
  · intro s hs hs'
    rw [eq,A.unary_notch hw q,A.unary_notch hw q,
      (A.proj_isTape _).erode_here hw hn' hi hs, Box.mass_profile]
    · rw [Box.mass_profile]; linarith [u.mass_pos]
    · rw [Box.mass_profile]; linarith [x.mass_pos]
    · exact fun hs'' => short_pressure hb hs'' hs'
  · intro s
    rw [← hlong (le_max_left _ s),eq,eq]
    exact diagMeet_mono hi _ _ _ (le_max_right ..)

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
