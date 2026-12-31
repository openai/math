module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Woven
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Image
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.BLWindow

/-!
# A ticket packet for analytic variations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real

open MeasureTheory BLine ArithmeticIntersections.Reel FB
open scoped Ac

variable [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
variable {P : Pool} {A : Row (FB C)}

structure Take (Ω : Type) [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    (P : Pool) where
  T : Theater Ω (system C)
  x : Ω → P.X
  arc : ArcData P T x
  pass : T.Pass
  rep : T.Repertoire
  pad : Pad (system C)

namespace Take

open Combinatorics.Langlands

variable (r : Take Ω C P)

abbrev height (z : Ω) := P.H (r.x z)

lemma bounds {z} (hz : pt z ∈ r.T.U) : r.height z ∈ Set.Ioc 0 P.top :=
  ⟨P.pos (r.arc.active hz), P.bound (r.arc.active hz)⟩

abbrev rho (z) := r.pad.point P (r.height z)
abbrev scene (A : Row (FB C)) := A * r.pad.row
abbrev seat (A : Row (FB C)) (z) := Crop.seat A r.pad P (r.height z)

def lift (A : Row (FB C)) (z) (b : Sb (win (r.height z) A.obj)) : system C (r.scene A) :=
  (system C).mul (slot A b) (r.rho z)

def Booked (A : Row (FB C)) (X : Ω → system C (r.scene A)) (m : Ω → ℝ) : Prop :=
  ∀ z, pt z ∈ r.T.U →
    r.T.Ticket z (Measure.dirac (r.height z)) (r.seat A z) (X z) (m z) X m

abbrev Films (A : Row (FB C)) :=
  (z : Ω) → P.Token → Sb (win (r.height z) A.obj)

/-- Error in probability units. -/
def Pack (A : Row (FB C)) (b : r.Films A) (e : ℝ) :=
  ∃ X m, r.Booked A X m ∧ ∃ a, ∀ z, pt z ∈ r.T.U → ∀ k, P.admits (r.x z) k →
    gap (X z) (r.lift A z (b z k)) ≤ e*r.height z ∧
    gap (r.lift A z (b z k)) (X z) ≤ e*r.height z ∧
    |m z - a*r.height z| ≤ e*r.height z

lemma region {y} (hy : y ∈ r.T.U) : ∀ᶠ z in y.cn, pt z ∈ r.T.U :=
  ⟨_,r.arc.valid.isOpen.mem_nhds hy,fun _ e => e⟩

lemma lift_ge {z} (h : 0 ≤ r.height z) (b : Sb (win (r.height z) A.obj)) :
    shift (r.seat A z) (-r.height z) ≤ r.lift A z b := by
  unfold lift seat Crop.seat
  rw [← LMS.shift_mul]
  exact (system C).mul_mono (slot_ge A h b) le_rfl

lemma rho_rank : HarmOn r.T.U (fun z => rk (r.rho z)) :=
  ((r.arc.height.const_mul (P.top)⁻¹).const_mul (rk r.pad.fill)).congr fun _ hy => by
    filter_upwards [r.region hy] with z hz
    have : RankCC (system C r.pad.row) := BTMetric.rankCC _
    have f := fraction_range (r.arc.active hz)
    rw [rho,Pad.point,BT.rk_interp 0 r.pad.fill f.1 f.2,LMS.rk_zero]
    unfold fraction
    ring

lemma padded {b : (z : Ω) → Sb (win (r.height z) A.obj)}
    (h : r.T.Pos (fun z => slot A (b z))) :
    r.T.Pos (fun z => r.lift A z (b z)) :=
  h.mul ((r.arc.mark_level _).signed _)

lemma booking {b : (z : Ω) → Sb (win (r.height z) A.obj)}
    (h : r.T.Pos (fun z => slot A (b z))) :
    r.Booked A (fun z => r.lift A z (b z)) 0 := by
  have p := r.padded h
  have l : r.T.Lit (fun z => r.lift A z (b z)) := by
    obtain ⟨d,hd⟩ := r.pad.bounded
    refine ⟨p.reg, fun y hy => ⟨P.top+d, ?_⟩⟩
    filter_upwards [r.region hy] with z hz
    have u := r.bounds hz
    rw [Theater.Between,neg_add]
    unfold scene
    rw [← (system C).mul_zero_zero,← LMS.shift_mul_shift,← LMS.shift_mul_shift]
    exact ⟨(system C).mul_mono ((shift_mono le_rfl (neg_le_neg u.2)).trans
        (slot_ge _ u.1.le _)) (hd _ _).1,
      (system C).mul_mono ((slot_le ..).trans (le_shift _ P.top_pos.le)) (hd _ _).2⟩
  intro z _
  rw [Pi.zero_apply, ← neg_zero, ← gap_self (r.lift A z (b z))]
  exact r.pass.pass l p

lemma exact_pack {b : (z : Ω) → Sb (win (r.height z) A.obj)}
    (h : r.T.Pos (fun z => slot A (b z))) :
    r.Pack A (fun z _ => b z) 0 := by
  exact ⟨_,_,r.booking h,0, by simp⟩

omit [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] in
lemma slot_bot (A : Row (FB C)) {H} (h : 0 ≤ H) :
    slot A (d := H) ⊥ = shift 0 (-H) := by
  apply le_antisymm _ (slot_ge _ h _)
  rw [← gap_eq_zero, gap_eq, sup_eq_left.mpr (slot_ge _ h _),slot_rank A h]
  simp [BT.rk_shift,Sb.rk_bot]

lemma pos_bot (A : Row (FB C)) :
    r.T.Pos (fun z => slot A (d := r.height z) ⊥) :=
  ((Jensen.SignedOn.const _).shift r.arc.height.neg).congr r.arc.valid.isOpen
    (fun _ hz => (slot_bot A (r.bounds hz).1.le).symm)

variable {r} {e e' : ℝ} {B : Row (FB C)} {b : r.Films A}

lemma Booked.sup {X Y a c} (h : r.Booked A X a) (j : r.Booked A Y c) :
    r.Booked A (X ⊔ Y) (a + c) :=
  fun _ hz => r.pass.sup (h _ hz) (j _ hz)

private lemma slot_bring (A B : Row (FB C)) (f : Mor A.obj B.obj)
    {H} (h : 0 ≤ H) (b : Sb (win H A.obj)) (c : Sb (win H B.obj)) :
    slot B (c ⊔ ((win H).map f).push b) =
      BF.bring ((bd C).map f) (slot A b) (slot B c) := by
  have h₁ : slot B (((win H).map f).push b) =
      BF.bring ((bd C).map f) (slot A b) (shift 0 (-H)) := by
    rw [← B.point_base,← B.point_shift,slot,slot,BF.bring_point,BL.ofSb_push h]
    rfl
  rw [slot_sup _ h,h₁,sup_comm,← BF.bring_sup_right,sup_eq_right.mpr (slot_ge _ h _)]

private lemma seat_bring (r : Take Ω C P) (f : Mor A.obj B.obj) (z) :
    BF.bring (BF.pad ((bd C).map f) _) (r.seat A z) (r.seat B z) = r.seat B z := by
  have h₁ := slot_bring A B f (le_refl 0) ⊤ ⊤
  rw [top_sup_eq,slot_top,slot_top] at h₁
  unfold seat Crop.seat
  rw [← BF.bring_mul,← h₁]

lemma Pack.withImage {c : r.Films B} (f : Mor A.obj B.obj)
    (h : r.Pack A b e) (j : r.Pack B c e') :
    r.Pack B (fun z k => c z k ⊔ ((win _).map f).push (b z k)) (A.dim/B.dim*e+e') := by
  have ratio : A.dim / B.dim = (r.scene A).dim / (r.scene B).dim := by
    unfold scene
    rw [Row.dim_mul,Row.dim_mul,mul_div_mul_right _ _ r.pad.row.dim_ne_zero]
  rw [ratio]
  obtain ⟨X,m,t,a,h⟩ := h
  obtain ⟨Y,n,u,d,j⟩ := j
  refine ⟨_,_,fun z hz => r.rep.image (.fixed _) (seat_bring r (A := A) (B := B) f z)
      (t z hz) (u z hz), (r.scene A).dim / (r.scene B).dim * a + d, ?_⟩
  intro z hz k hk
  obtain ⟨p,q,s⟩ := h z hz k hk
  obtain ⟨p',q',s'⟩ := j z hz k hk
  have nn := div_nonneg (r.scene A).dim_pos.le (r.scene B).dim_pos.le
  rw [lift,slot_bring _ _ _ (r.bounds hz).1.le,BF.bring_mul,
    add_mul,mul_assoc _ e]
  refine ⟨(BF.gap_bring ..).trans (add_le_add (mul_le_mul_of_nonneg_left p nn) p'),
    (BF.gap_bring ..).trans (add_le_add (mul_le_mul_of_nonneg_left q nn) q'),?_⟩
  rw [add_mul,mul_assoc _ a,add_sub_add_comm,← mul_sub]
  refine (abs_add_le ..).trans (add_le_add ?_ s')
  rw [abs_mul,abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left s nn

lemma Pack.sup {c : r.Films A} (h : r.Pack A b e) (k : r.Pack A c e') :
    r.Pack A (fun z i => b z i ⊔ c z i) (e+e') := by
  rw [add_comm]
  simpa [A.dim_ne_zero] using k.withImage (aid _) h

lemma Pack.finset {ι : Type} (s : Finset ι) {b : ι → r.Films A}
    (h : ∀ i, r.Pack A (b i) e) :
    r.Pack A (fun z k => s.sup (fun i => b i z k)) (s.card * e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using r.exact_pack (r.pos_bot A)
  | @insert i s hi ih =>
    simpa [hi,add_mul,add_comm] using (h i).sup ih

lemma Pack.earn [CompleteSpace Ω] (h : r.Pack A b e) :
    ∃ w, WPSHOn r.T.U w ∧ ∀ z, pt z ∈ r.T.U → ∀ k, P.admits (r.x z) k →
      |w z - rk (b z k)| ≤ A.dim * (2 * (e*r.height z)) := by
  obtain ⟨X,m,t,a,h⟩ := h
  have h₁ := r.pass.tensor_wpsh (u := X) (m := m) (r.padded (r.pos_bot A)) (by
    intro z hz
    refine ⟨_,_,r.lift_ge (r.bounds hz).1.le _,?_⟩
    simpa only [neg_neg] using t z hz)
  refine ⟨_,(h₁.add ((r.arc.height.sub (r.arc.height.const_mul a)).sub
    r.rho_rank).wpshOn).const_mul A.dim_pos.le, ?_⟩
  intro z hz k hk
  obtain ⟨p,q,s⟩ := h z hz k hk
  have lo : r.lift A z ⊥ ≤ r.lift A z (b z k) :=
    (system C).mul_mono (slot_mono _ bot_le) le_rfl
  have v : |rk (X z ⊔ r.lift A z ⊥) - rk (r.lift A z (b z k))| ≤ e*r.height z := by
    rw [abs_sub_le_iff]
    refine ⟨(sub_rk_le_gap ..).trans ?_,
      (sub_rk_le_gap ..).trans ((gap_anti_right le_sup_left _).trans q)⟩
    rwa [gap_floor _ lo]
  rw [lift.eq_def _ _ _ (b z k),LMS.rk_mul,slot_rank _ (r.bounds hz).1.le] at v
  rw [← mul_div_cancel₀ (rk (b z k)) A.dim_ne_zero]
  rw [← mul_sub,abs_mul,abs_of_pos A.dim_pos]
  refine mul_le_mul_of_nonneg_left ?_ A.dim_pos.le
  rw [abs_le] at s v ⊢
  constructor <;> linarith only [s,v]

end Take
end OAI.NumberTheory.Langlands.LatticeModifications.Crop
