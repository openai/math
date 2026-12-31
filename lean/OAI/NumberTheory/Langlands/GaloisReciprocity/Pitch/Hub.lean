module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Auxiliary
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PanelCharges
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Large
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rebate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Auxiliary star budget at a mid-pitch hub
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

variable {s : Scale} {g : Geo} {A : Alphabet} {y : g.F.board.Flag A}
  {b : Box} {R : ℝ} {a : Arc}

lemma widen_sym {L : Type} [CompleteLattice L] {F : Score L}
    (h : F.InRange (-R) R) {R'} (hr : R ≤ R') : F.InRange (-R') R' :=
  ⟨(Score.constant_mono (neg_le_neg hr)).trans h.1, h.2.trans (Score.constant_mono hr)⟩

structure Probe.Ranged (t : Probe g A) (R : ℝ) : Prop where
  basic : t.D.InRange (-R) R
  draw : ∀ i, (t.F i).InRange (-R) R

theorem Probe.Ranged.mono {t : Probe g A} (h : t.Ranged R) {R' : ℝ} (hr : R ≤ R') :
    t.Ranged R' :=
  ⟨widen_sym h.basic hr, fun i => widen_sym (h.draw i) hr⟩

namespace AuxiliaryRecurrence

def refund (y : g.F.board.Flag A) (X : Shape g.K) (d : Shot) (Y : Shape g.K)
    (t : Probe g A) : ℝ :=
  (g.F.left d X Y).rebate ((g.stage y X).base t.D) ((g.scene X).draw t.F)

/-- Star accounting budget. -/
structure Hub (s : Scale) (g : Geo) {A} (y : g.F.board.Flag A)
    (b : Box) (R : ℝ) (a : Arc) : Prop where
  large : s.Large
  sound : g.F.Sound
  mid : s.Mid b
  mini : s.Mini b.band
  avoid : s.Mini a
  radius : 0 ≤ R
  range : y.InRange (-R) R
  gaps {ι : Type} [Fintype ι] (d) (D : ι → Shot) (c : ι → Box) :
    let X := g.box .low b
    let Y := fun i => g.box d (c i)
    Shot.Star D X Y →
    (∀ i, s.d ≤ (c i).band.len) →
    (∀ i, Disjoint a.region (c i).band.region) →
    ∑ i, (D i).area X (Y i) * gap y (D i) X (Y i) ^ 2 ≤ 100 * R^5 * b.mass
  refunds {ι : Type} [Fintype ι] (D : ι → Shot) (Y : ι → Shape g.K)
      (t : Probe g A) :
    let X := g.box .low b
    Shot.Star D X Y → t.Ranged R →
    ∑ i, (D i).area X (Y i) * refund y X (D i) (Y i) t ≤ 100 * R^5 * b.mass

section
variable {K : Sky}

private lemma bound (mid : s.Mid b) (h : s.Large) (hr : s.M ≤ R) :
    R * b.mass * b.age * b.band.lower ≤ R^3 * b.mass := by
  have hr' := h.pos.le.trans hr
  rw [mul_assoc (_ * _) _ _, mul_comm b.age]
  have e := mid.t_cap.trans (pow_le_pow_left₀ h.pos.le hr 2)
  exact (mul_le_mul_of_nonneg_left e (mul_nonneg hr' b.mass_pos.le)).trans_eq (by ring)

private lemma size (mid : s.Mid b) (h : s.Large) (hr : s.M ≤ R) :
    b.moment ≤ R^2 := calc
  _ ≤ b.age * (b.band.upper * b.band.len) :=
    mul_le_mul_of_nonneg_left (upper_len _) b.pos.le
  _ ≤ _ := by
    rw [← mul_assoc, mul_comm b.age]
    refine (mul_le_mul mid.upper
      (show b.band.len ≤ 1 from b.band.short.trans (by norm_num [bandwidth]))
      b.band.len_pos.le (sq_nonneg _)).trans ?_
    rw [mul_one]; exact pow_le_pow_left₀ h.pos.le hr _

private lemma allowance {L : Shape K} (hl : s.Admissible L)
    (mid : s.Mid b) (mini : s.Mini b.band) (h : s.Large) (hr : s.M ≤ R)
    (energy : (box K .low b).energy ≤ R^3 * b.mass) {r} (rR : r ≤ R) :
    Surface.allowance L (box K .low b) (r * L.mass) 1 ≤
      4 * R^3 * b.mass := by
  obtain ⟨side,_,l,u,_⟩ := hl
  have u1 := u.trans (pow_le_one₀ s.d_pos.le h.d_le)
  have lp := (half_pos s.c_pos).trans_le l
  have m := mid.mass_one h mini.1
  have r1 := h.one.trans hr
  have rp := h.pos.le.trans hr
  rw [Surface.allowance, one_mul, side]
  change _ + L.mass * (box K .low b).mass +
    (1 + (box K .low b).otherMass / L.mass) * (r * L.mass) ≤ _
  rw [box_low_mass, box_low_otherMass, add_mul (1 : ℝ),
    one_mul, mul_comm r, ← mul_assoc (_ / _), div_mul_cancel₀ _ lp.ne']
  have r3 : R ≤ R^3 := by simpa using pow_le_pow_right₀ r1 (show 1 ≤ 3 from by decide)
  have endstep := mul_le_mul_of_nonneg_left m (pow_nonneg rp 3)
  calc
    _ ≤ (R^3 * b.mass + R^3 * b.mass) + (1 * R^3 + R^2 * R) := by
      refine add_le_add (add_le_add energy ?_) (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right ((u1.trans r1).trans r3) b.mass_pos.le
      · exact (mul_le_mul_of_nonneg_left (rR.trans r3) lp.le).trans
          (mul_le_mul_of_nonneg_right u1 (pow_nonneg rp _))
      · exact (mul_le_mul_of_nonneg_left rR b.moment_pos.le).trans
          (mul_le_mul_of_nonneg_right (size mid h hr) rp)
    _ ≤ _ := by linarith

end

lemma base_range (X) (hy : y.InRange (-R) R) {B} {D : g.S.Flag B} (hd : D.InRange (-R) R) :
    ((g.stage y X).base D).InRange (-(2*R)) (2*R) := by
  rw [two_mul,neg_add]
  exact Screen.adjoin_inRange _ ((g.F.reduce X).flag_inRange hy) hd

private lemma refunds (hsub : PayAdd) (law : g.F.Sound)
    (mid : s.Mid b) (mini : s.Mini b.band) (h : s.Large) (hr : s.M ≤ R)
    (budget : g.C.Budget s R) (hy : y.InRange (-R) R)
    (pay : (g.F.fee (g.box .low b)).pay ((g.F.reduce (g.box .low b)).flag y) ≤
      ↑(8 * R^4 * b.mass : ℝ))
    {ι : Type} [Fintype ι] (D : ι → Shot) (Y : ι → Shape g.K) (t : Probe g A)
    (star : Shot.Star D (g.box .low b) Y) (ht : t.Ranged R) :
    ∑ i, (D i).area (g.box .low b) (Y i) * refund y (g.box .low b) (D i) (Y i) t ≤
      100 * R^5 * b.mass := by
  let X := g.box .low b
  obtain ⟨hx,ex⟩ := budget.atBox .low mini.1
  obtain ⟨hc,ec⟩ := budget.cellsAt .low mini.1
  have rp := h.pos.le.trans hr
  have rp2 : 0 ≤ 2*R := by positivity

  have base : (g.F.fee X).toll (2*R) ((g.stage y X).base t.D) ≤ ↑(11*R^4*b.mass : ℝ) := by
    refine (toll_adjoin hsub (g.F.fee X) ht.basic
      ⟨_,_,(g.F.reduce X).flag_inRange hy⟩ pay (2*R)).trans ?_
    rw [law.fee_total hx,EReal.coe_le_coe_iff]
    have := mul_le_mul_of_nonneg_left (ex.trans (bound mid h hr)) (add_nonneg rp rp2)
    linarith

  have draw : (g.F.fee X).toll R ((g.scene X).draw t.F) ≤ ↑(4*R^4*b.mass : ℝ) := by
    refine (toll_draw law.toSlotLaw hx hc (neg_le_self rp) ht.draw).trans ?_
    rw [EReal.coe_le_coe_iff, box_low_mass, box_low_otherMass]
    have top : b.moment ≤ R^3 :=
      (size mid h hr).trans (pow_le_pow_right₀ (h.one.trans hr) (by decide))
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (ec.trans (bound mid h hr)) (mul_le_mul_of_nonneg_left top b.mass_pos.le))
      (add_nonneg rp rp)).trans_eq (by ring)

  rw [← EReal.coe_le_coe_iff]
  refine (Fee.Charges.rebate_le (law.charges_left D X Y star hx) rp2 rp
    (base_range X hy ht.basic)
    ((g.scene_sound law.toSlotLaw X).draw_inRange ht.draw)).trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left base (EReal.coe_nonneg.mpr rp2))
    (mul_le_mul_of_nonneg_left draw (EReal.coe_nonneg.mpr (by positivity)))).trans ?_
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have := mul_nonneg (pow_nonneg rp 5) b.mass_pos.le
  linarith

theorem hub (hsub : PayAdd) (law : g.F.Sound)
    (mid : s.Mid b) (mini : s.Mini b.band) (h : s.Large) (hr : s.M ≤ R)
    (budget : g.C.Budget s R) {r} (rR : r ≤ R) (act : s.Activated g r y) :
    ∃ a, Hub s g y b R a := by
  have range := widen_sym (act.range law) rR
  obtain ⟨rp,L,x,hl,rfl,fuel⟩ := act
  have active : L.Active := ⟨hl.2.1, (half_pos s.c_pos).trans_le hl.2.2.1⟩
  obtain ⟨c,hc,_,_,mem,_⟩ := hl.2.2.2.2
  have apart {d} {u : Box} (hu : Disjoint c.band.region u.band.region) :
      L.Apart (box g.K d u) := Filter.Eventually.of_forall fun z => by
    by_cases hz : L.thick z = 0
    · exact Or.inl hz
    right
    have hcz : (box g.K d c).thick z ≠ 0 := by
      rw [box_thick, ← (mem z).resolve_left hz]
      exact hz
    by_contra huz
    exact Set.disjoint_left.mp hu ((mem_box ..).mp hcz) ((mem_box ..).mp huz)
  have apartX : L.Apart (box g.K .low b) := by
    apply apart
    rw [Set.disjoint_left]
    intro z hz hzb
    linarith [mid.right,hzb.2,hc.left,hz.1,h.big 74,h.big 65]

  obtain ⟨hx,ex⟩ := budget.atBox .low mini.1
  have bound' := allowance hl mid mini h hr (ex.trans (bound mid h hr)) rR
  have p := rp.le.trans rR
  have mb := b.mass_pos
  refine ⟨c.band, h, law, mid, mini, hc.mini, p, range, ?_, ?_⟩
  · intro ι _ d D u X Y star len dis
    refine (sum_gap law active x rp.le fuel star hx apartX
      (fun i => (budget.atBox d (len i)).1) (fun i => apart (dis i))).trans ?_
    calc
      _ ≤ (2*r)^2 * (2 * (4 * R^3 * b.mass)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left bound' (by norm_num)) (sq_nonneg _)
      _ ≤ (2*R)^2 * (2 * (4 * R^3 * b.mass)) := by gcongr
      _ ≤ _ := by linarith [mul_nonneg (pow_nonneg p 5) mb.le]
  · intro ι _ D Y t
    refine refunds hsub law mid mini h hr budget range ?_ D Y t
    refine (pay_out law active x rp.le fuel hx apartX).trans ?_
    rw [EReal.coe_le_coe_iff]
    calc
      _ ≤ 2*r * (4 * R^3 * b.mass) :=
        mul_le_mul_of_nonneg_left bound' (by positivity)
      _ ≤ 2*R * (4 * R^3 * b.mass) := by gcongr
      _ = _ := by ring

end AuxiliaryRecurrence
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
