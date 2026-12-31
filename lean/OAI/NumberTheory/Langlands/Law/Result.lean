module

public import OAI.NumberTheory.Langlands.Law.Classic
import OAI.NumberTheory.Langlands.Law.Optim.New
import OAI.NumberTheory.Langlands.Mixing

/-! # Subquotient readout -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

namespace PPObs

variable {C A : Ac.{0}} [Abel A] (o : PPObs C)

/-- Value of the observation, as image modulo denominator. -/
def value (F : AF C A) := (o.den.cut F).proj.push (o.num.cut F)

/-- PP subcondition (representative in numerator satisfying U). -/
def piece (F : AF C A) (U : Binder o.x) : Sb (o.value F).obj :=
  (o.value F).incl.pull ((o.den.cut F).proj.push (o.num.cut F ⊓ U.cut F))

variable {F G H : AF C A}

theorem passes (t : AT F G) :
    (t.app o.x).Sends (o.den.cut F) (o.den.cut G) :=
  o.den.maps t

theorem in_value (t : AT F G) :
    (o.passes t).onQuot.Sends (o.value F) (o.value G) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_, o.num.maps t hx, ((o.passes t).proj_onQuot_apply x).symm⟩

/-- Induced map on observations. -/
def readout (t : AT F G) : Mor (o.value F).obj (o.value G).obj :=
  (o.in_value t).restrict

theorem incl (t : AT F G) :
    o.readout t ≫ₐ (o.value G).incl = (o.value F).incl ≫ₐ (o.passes t).onQuot :=
  (o.in_value t).restrict_incl

theorem sends_piece (t : AT F G) (U : Binder o.x) :
    (o.readout t).Sends (o.piece F U) (o.piece G U) := by
  rintro x ⟨z,⟨h,k⟩,e⟩
  exact ⟨_, ⟨o.num.maps t h,U.maps t k⟩, by
    rw [← Mor.seq_apply (o.readout t),incl,Mor.seq_apply,← e,Mor.Sends.proj_onQuot_apply]⟩

theorem readout_id : o.readout (.id F) = aid _ := by
  have h : (o.passes (.id F)).onQuot = aid _ :=
    Mor.Sends.onQuot_aid _
  apply (o.value F).incl_monic.cancel.mp
  rw [incl,h,Mor.seq_aid,Mor.aid_seq]

theorem readout_seq (t : AT F G) (s : AT G H) :
    o.readout (t.seq s) = o.readout t ≫ₐ o.readout s := by
  have h : (o.passes (t.seq s)).onQuot =
      (o.passes t).onQuot ≫ₐ (o.passes s).onQuot :=
    Mor.Sends.onQuot_seq ..
  apply (o.value H).incl_monic.cancel.mp
  rw [incl,h,Mor.seq_assoc (o.readout t),incl,← Mor.seq_assoc (o.readout t),incl,
    Mor.seq_assoc]

theorem readout_add (t s : AT F G) :
    o.readout (t+s) = o.readout t + o.readout s := by
  have h : (o.passes (t+s)).onQuot = (o.passes t).onQuot + (o.passes s).onQuot :=
    (o.den.cut F).proj_epic.cancel.mp (by simp [Mor.add_seq,Mor.seq_add])
  apply (o.value G).incl_monic.cancel.mp
  rw [incl,h,Mor.seq_add,Mor.add_seq,incl,incl]

variable [Measured A]

theorem value_dim (F : AF C A) :
    (len A).sb (o.value F) = o.width F := by
  rw [width,Sb.gap_eq_rk,Length.rk_incl_seq,value]

theorem piece_dim (F : AF C A) (U : Binder o.x) :
    (len A).sb (o.piece F U) = gap (o.num.cut F ⊓ U.cut F) (o.den.cut F) := by
  rw [Sb.gap_eq_rk,Length.rk_incl_seq,
      ← (len A).sb_push_monic (o.value F).incl_monic (o.piece F U),piece,
      Mor.push_pull,Sb.range_incl,inf_eq_left.mpr]
  exact Mor.push_mono _ inf_le_left

theorem readout_rank (t : AT F G) :
    (len A).rk (o.readout t) = o.pay (running t) := by
  change _ = gap ((t.app _).push _) _
  rw [← (len A).rk_seq_monic _ (o.value G).incl_monic,incl,Length.rk_incl_seq,
    value,← Mor.seq_push,Mor.Sends.proj_onQuot,Mor.seq_push,Sb.gap_eq_rk,Length.rk_incl_seq]

def wrapCondition (U : Binder o.x) : Binder o.x :=
  (o.num.meet U).join o.den

theorem cost_wrap (F G : AF C A) (U : Binder o.x) :
    o.cost F G (o.wrapCondition U) =
      o.width F - ((len A).sb (o.piece F U) - (len A).sb (o.piece G U)) := by
  rw [piece_dim,piece_dim,width,cost,wrapCondition]
  simp only [Binder.join_cut,Binder.meet_cut,gap_eq]
  rw [← sup_assoc,sup_inf_self,sup_assoc (o.num.cut G ⊓ U.cut G),sup_idem]
  ring

theorem le_cost (F G : AF C A) (U : Binder o.x) :
    o.width F - ((len A).sb (o.piece F U) - (len A).sb (o.piece G U)) ≤
      o.cost F G U := by
  rw [piece_dim,piece_dim,width,cost,sub_sub_eq_add_sub]
  have h := gap_triangle (o.num.cut F) (o.num.cut F ⊓ U.cut F) (o.den.cut F)
  have e : gap (o.num.cut F) (o.num.cut F ⊓ U.cut F) = gap (o.num.cut F) (U.cut F) := by
    rw [gap,gap,← inf_assoc,inf_idem]
  rw [e] at h
  have k : gap (o.num.cut G ⊓ U.cut G) (o.den.cut G) ≤ gap (U.cut G) (o.den.cut G) :=
    gap_mono_left inf_le_right _
  linarith only [h,k]

end PPObs
end OAI.NumberTheory.Langlands.Law

/-! ## The PP kernel formula -/

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {C A B : Ac.{0}} [Tensor A]

namespace PPObs

open CategoryTheory.Langlands

variable (o : PPObs (bx C A))

/-- Observation with another independent coefficient, `FZ`. -/
@[instance_reducible]
def times (Z : A) := o.map ((BoxAc.action C A).right Z)

variable [Abel A] [Measured A]

/-- Normalized PP deficits, using all positive-length coefficients. -/
def deficits (M N : AF C A) : Set ℝ :=
  {r | ∃ (Z : A), 0 < len A Z ∧ ∃ U : Binder (o.times Z).x,
    r = ((len A).sb ((o.times Z).piece (spin M) U) -
         (len A).sb ((o.times Z).piece (spin N) U)) / len A Z}

variable [TensorMeasured A]

theorem deficits_nonempty (M N : AF C A) : (o.deficits M N).Nonempty :=
  ⟨_, tUnit A, by rw [len_tUnit]; exact zero_lt_one, (o.times (tUnit A)).num,rfl⟩

theorem width_times (Z : A) (M : AF C A) :
    (o.times Z).width (spin M) = o.width (spin M) * len A Z := by
  have p (a : PPObs (bx C A)) :
      a.width (spin M) = a.pay ((running (.id M)).out (.id A)) := by
    change _ = gap (((spin.lift (.id M)).app a.x).push (a.num.cut (spin M))) _
    rw [spin.lift_id,AT.id_app,Mor.aid_push]
    rfl
  rw [p,p]
  exact Rail.out_pay ..

theorem upper_iff (M N : AF C A) (r : ℝ) :
    r ∈ upperBounds (o.deficits M N) ↔
      o.Low (BoxAc.action C A) (spin M) (spin N) (o.width (spin M) - r) := by
  constructor
  · intro g Z U
    rcases ((len A).nonneg Z).eq_or_lt with e|e
    · rw [← e, mul_zero]
      exact add_nonneg (gap_nonneg ..) (gap_nonneg ..)
    · refine le_trans ?_ ((o.times Z).le_cost _ _ U)
      rw [width_times,sub_mul]
      exact sub_le_sub_left ((div_le_iff₀ e).mp (g ⟨Z,e,U,rfl⟩)) _
  · rintro g _ ⟨Z,e,U,rfl⟩
    apply (div_le_iff₀ e).mpr
    have h : _ ≤ (o.times Z).cost _ _ _ := g Z ((o.times Z).wrapCondition U)
    rw [cost_wrap,width_times,sub_mul] at h
    exact (sub_le_sub_iff_left _).mp h

end PPObs

variable [Abel A] [Measured A] [Tensor B] [Abel B] [Measured B]

/-- Kernel formula for all PP observations with coefficients in A.
On the left, test the actual intertwiner in B (bringing coefficients by j);
on the right, use the original sides. Spectator is a battery so no rescaling.
-/
def KernelFormula (M N : AF C A) {F G : AF C B} (t : AT F G) (j : TFun A B) :=
  ∀ o : PPObs (bx C A),
    IsLUB (o.deficits M N)
      ((len B).sb (o.readout ((running t).out j).wire).ker)

namespace Optim

variable [TensorMeasured A] [TensorMeasured B]
variable {M N : AF C A} {Z : AF (Edge C) B} {j : TFun A B}

theorem Master.formula (h : Master M N Z j) :
    KernelFormula M N (run Z).wire j := by
  intro o
  let r := (run Z).out j
  have len_eq : o.width (spin M) = len B (o.value r.left).obj :=
    (o.width_same h.same_left).trans (o.value_dim _).symm
  have f (x : ℝ) : x ∈ upperBounds (o.deficits M N) ↔
      (len B).sb (o.readout r.wire).ker ≤ x := by
    rw [o.upper_iff,← h.optimal,len_eq,← (len B).ker_add_rk (o.readout r.wire),
      o.readout_rank]
    change _ + o.pay r - x ≤ o.pay r ↔ _
    rw [sub_le_iff_le_add',add_le_add_iff_right]
  exact ⟨(f _).mpr le_rfl,fun _ => (f _).mp⟩

end Optim
end OAI.NumberTheory.Langlands.Law

end

/-! ## Result with new coefficients -/

namespace OAI.NumberTheory.Langlands.Law

open Optim

variable [Serre.Available.{0}]

/-- Kernel formula after n further steps. Sides transported diagonally. -/
@[expose] public def AfterSteps (n : ℕ)
    {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    (M N : AF C A) {F G : AF C A} (t : AT F G) : Prop :=
  match n with
  | 0 => KernelFormula M N t (.id _)
  | n+1 => ∀ (I : Type) (U : UFrame I),
      AfterSteps n (M.seq (U.rankedDiag A)) (N.seq (U.rankedDiag A)) (t.post (U.rankedDiag A))

variable {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]

/-- One stable intertwiner giving the formula here and with new coefficients. -/
@[expose] public def Unifies (M N : AF C A) :=
  ∃ (I : Type) (U : UFrame I) (W : Step U A)
    (t : AT (M.seq (via U W)) (N.seq (via U W))),
    len _ W = 1 ∧ KernelFormula M N t (U.rankedDiagT A) ∧
      ∀ n, AfterSteps n (M.seq (U.rankedDiag A)) (N.seq (U.rankedDiag A)) t

private theorem nextCrown {M N : AF C A} {Z : AF (Edge C) A}
    (h : Master M N Z (.id _)) {I : Type} (U : UFrame I) :
    Crown M N (send U Z) := by
  have d : Descends (own Z) (send U Z) := descends_diag U Z
  have e : descProj (send U Z) = own Z := d.observe
  exact ⟨h.transfer (U.rankedDiag_scales A) e,by rw [e]; exact d⟩

variable [QLinear A] [AllLengths A] [ClassicAPI] [LadderAPI]

private theorem after_all (hs : HasSeed A) {M N : AF C A} {Z : AF (Edge C) A}
    (h : Master M N Z (.id _)) (n : ℕ) :
    AfterSteps n M N (run Z).wire := by
  induction n generalizing A with
  | zero =>
    rw [AfterSteps]
    exact h.formula
  | succ _ ih =>
    rw [AfterSteps]
    exact fun _ U => ih (hs.step U) (up_master hs (nextCrown h U))

public theorem unifies (hs : HasSeed A) (M N : AF C A) :
    Unifies M N := by
  obtain ⟨_,U,W,t,w,z⟩ := ClassicAPI.optimize hs M N
  exact ⟨_,U,W,t,w,z.master.formula, after_all (hs.step U) (up_master hs z)⟩

end OAI.NumberTheory.Langlands.Law
