module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Stunt
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Polar
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.Rack.Side.SideOps
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Making stunt doubles: project at a pole
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open EN Lab Rack FB
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {P : Pool}

variable {B J : Row (FB C)} {v : Season Ω (system C) P} {s : Side}

local instance : RankCC (system C B) := BTMetric.rankCC _

private lemma pin_tint [Subsingleton (Eval C)] (r : Pin B J)
    {u : P.X → system C B} (h : Tint v s u) :
    Tint v s (fun x => r.crop s (u x)) where
  same hxy := by rw [h.same hxy]
  bends hx _ _ _ _ k := s.trans
    (by cases s <;> exact r.mono _ (h.bends hx k))
    (r.bends _ _ _ k.parameter)
  signed a := r.signed (h.signed a)
  still a := (h.still a).map _

omit [GenericKit] [LengthComplete C] in
private lemma pad_at (m : Micro) (P : Pool) (o : system C B) :
    ∃ b, IsScalarBound 0 b ∧ ∀ x, P.active x →
      Blur (reserve m) (microstep m * P.H x)
        (interp 0 o (fraction P (P.H x))) (interp 0 b (fraction P (P.H x))) := by
  have pt := P.top_pos
  obtain ⟨w,hw⟩ := B.dense_point.exists_dist_lt o
    (show 0 < reserve m * (microstep m * P.top) from by positivity)
  refine ⟨_, B.bound_point w, fun x hx => ?_⟩
  have hu := fraction_range hx
  have d : dist (interp 0 o (fraction P (P.H x)))
      (interp 0 (B.point w) (fraction P (P.H x))) ≤ reserve m * (microstep m * P.H x) := by
    apply (dist_interp_interp_le _ _ _ _ hu.1 hu.2).trans
    rw [dist_self,mul_zero,zero_add]
    apply (mul_le_mul_of_nonneg_left hw.le hu.1).trans
    apply le_of_eq
    unfold fraction
    field_simp
  apply Blur.ofGap (mul_nonneg (by positivity) (P.pos hx).le) <;>
    apply (BTMetric.gap_le_dist ..).trans <;>
    rw [LMS.mass,Real.sqrt_one,one_mul]
  · exact d
  · rwa [dist_comm]

omit [GenericKit] [LengthComplete C] in
private lemma backend {m} {L : Row (FB C)} {f : P.X → system C L}
    (a : Pad (system C)) {u}
    (h : Stunt m v s (fun x => (system C).mul (a.point P (P.H x)) (f x)) u) :
    Doubled m v s f :=
  ⟨a,_,h.act (.mulComm ..) _ fun _ => (system C).act_mulComm ..⟩

private lemma stunt [VelocityKit.{0}] (q : Singer R p C)
    {L : Lab K} {m : Micro} {c : ℝ} {f : P.X → State q.geo L} (hm : Massive m)
    (s : Side) (dy : Dye (q.ink v) c 1 (tolerance m) f) :
    Doubled m v s (fun x => q.sing (f x)) := by
  let := q.valid.scalar
  obtain ⟨A,N,u,h⟩ := dy
  obtain ⟨B,r,hr⟩ := q.frost A N c m s
  let o h := r.crop s (q.sing ((q.ballast A N c).point h))
  obtain ⟨b,bd,hb⟩ := pad_at m P (o P.top)
  let d := -s.orient (drift m (wind q.geo A N L c).variance)
  have ht : Tint v s (fun x => q.dress s r (u x)) :=
    pin_tint (r.withRight (q.row L)) (Tint.act (h.bright s) (q.tandem _ _).symm)
  refine backend ⟨_,b,bd⟩
    ⟨ht.shiftH (fun z => d*z) (fun _ _ a => (v.data a).height.const_mul _), ?_, ?_⟩
  · intro x hx
    have hpos := P.pos hx
    have k := ((hr.pole L).heat hm (u x) hpos).trans ((hr.pole L).blur hm hpos.le (h.heat hx))
    have eq : q.dress s r (promote A N (c * P.H x) (f x)) =
        (system C).mul (interp 0 (o P.top) (fraction P (P.H x))) (q.sing (f x)) := by
      rw [promote,q.dress_pair,fraction]
      exact congrArg (fun z => (system C).mul z (q.sing (f x)))
        (hr.interpolates hpos.le (P.bound hx)).symm
    rw [eq] at k
    exact (k.trans ((hb x hx).rightMul _)).widen (by positivity)
      (by nlinarith only [mul_nonneg (microstep_pos m).le hpos.le])
  · intro t x y hxy
    have ht : 0 ≤ P.H x * t :=
      mul_nonneg (P.pos (P.tiny_level hxy).1).le (P.tiny_range hxy).1
    have k := h.tiny hxy
    rw [mul_assoc] at k
    rw [(P.tiny_level hxy).2.2]
    exact ((hr.pole L).blur hm ht k).move _

theorem StuntAPI.proved [VelocityKit.{0}] : StuntAPI where
  doubled q _ _ _ _ _ _ _ s _ _ _ hm dy := stunt q hm s dy

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
