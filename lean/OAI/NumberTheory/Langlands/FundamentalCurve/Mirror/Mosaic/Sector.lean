module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Cover
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic

/-! Sector semistability. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


open Filter Topology

namespace Mosaic

variable [Phases] [Division] [TorsionData] [UnaryLaws]
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [Space C]
variable {L : Type} [AddCommGroup L] {X : C} (a : Mosaic L X)

def degree (x : L) := (a.ribbon x).deg

abbrev q (i) := (a.tile i).q

def sector (i : a.ι) : Sb X := (a.split.incl i).range

section
omit [Division] [TorsionData] [UnaryLaws] [Measured C] [LengthComplete C]

lemma incl_monic (i) : (a.split.incl i).Monic := by
  intro x y e
  simpa only [← Mor.seq_apply,a.split.diag,Mor.aid_apply]
    using congrArg (a.split.proj i).act e

lemma sup_sector : Finset.univ.sup a.sector = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [← Fold.tuple_proj a.split x]
  exact Sb.sum_mem _ (fun i _ => (Finset.le_sup (f := a.sector) (Finset.mem_univ i)) ⟨_,rfl⟩)

lemma proj_other {x} {i j} (hne : i ≠ j) (hx : x ∈ a.sector i) : a.split.proj j x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  rw [← Mor.seq_apply,a.split.off hne]; simp

end

omit [Division] [TorsionData] [UnaryLaws] [LengthComplete C] in
lemma rk_sector (i) : rk (a.sector i) = len C (a.piece i) :=
  (len C).rk_monic (a.incl_monic i)

variable [PhaseLaws] [TorsionLaws] [Random.API]

lemma degree_top (x) : a.degree x ⊤ = a.total x := (a.full x).top

lemma degree_scale (n : ℤ) [NeZero n] (x) (B) :
    a.degree (n • x) B = ↑((n:ℝ)^2) * a.degree x B := by
  have h := a.full (n • x)
  rw [a.total_scale] at h
  exact Ribbon.Covered.degree (fun _ _ _ f => a.scale f n) (a.full x) h B

lemma degree_sector_lower (x i) :
    ↑((a.q i x:ℝ)*rk (a.sector i)) ≤ a.degree x (a.sector i) := by
  refine ge_of_tendsto ((a.full x).lim (a.sector i)) ?_
  filter_upwards [eventually_gt_atTop (-(a.q i x))] with d hd
  let U := (a.tile i).roll x d 0
  let V := (a.ribbon x).cloud d 0 (fun _ => a.sector i)
  have h : U.routes V id (fun _ => a.split.incl i) :=
    Ribbon.routes_cloud (fun _ hf => Tape.incl_collect hf) (fun _ _ _ => ⟨_,rfl⟩)
  have hm := h.mass_le (fun _ _ hz => funext (fun s => a.incl_monic i
    ((hz s).trans (Mor.map_zero _).symm)))
  rw [EReal.coe_le_coe_iff, le_sub_iff_add_le, a.rk_sector, add_comm, ← add_mul]
  exact ((a.tile i).roll_mass (show 0 < d + a.q i x by omega) _).symm.trans_le hm

lemma upper_add_one (x) (m : ℤ) (B : Sb X)
    (hb : ∀ i, m < a.q i x → ∀ y ∈ B, a.split.proj i y = 0) :
    a.degree x B ≤ ↑(((m:ℝ)+1)*rk B) := by
  let T := (a.ribbon x).cloud (-m-1) 0 (fun _ => B)
  have hz (y) : T.read y = 0 := by
    have mem := T.read_mem y
    have hc : T.read y ∈ a.curve x (-m-1) 0 := Ribbon.cloud_le mem
    funext s; apply Fold.ext a.split
    intro i; simp only [Pi.zero_apply,Mor.map_zero]
    rcases lt_or_ge m (a.q i x) with hi|hi
    · exact hb i hi _ (Ribbon.cloud_mem mem s)
    · exact congrFun ((a.tile i).roll_detect (e := Empty.elim)
        (fun i => i.elim) (by unfold q at hi; omega) (a.proj hc i)
        (fun i => i.elim)) s
  have ht : T.mass = 0 :=
    have he : (0 : Mor T.src T.src).Monic := fun y z _ =>
      T.read_injective ((hz y).trans (hz z).symm)
    ((len C).rk_monic he).symm.trans ((len C).rk_zero ..)
  refine ((a.full x).law.degree_le (-m-1,0) B).trans ?_
  rw [EReal.coe_le_coe_iff]
  change T.mass - ↑(-m-1) * _ ≤ _
  rw [ht]
  push_cast; apply le_of_eq; ring

lemma upper (x) (m : ℤ) (B : Sb X)
    (hb : ∀ i, m < a.q i x → ∀ y ∈ B, a.split.proj i y = 0) :
    a.degree x B ≤ ↑((m:ℝ)*rk B) := by
  by_contra! h
  have he := EReal.coe_toReal ((a.degree x).ne_top B) ((bot_le.trans_lt h).ne')
  let r := (a.degree x B).toReal
  have hr : (m:ℝ)*rk B < r := EReal.coe_lt_coe_iff.mp (he.symm ▸ h)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (rk B / (r - m*rk B)))
  obtain ⟨hn,hn'⟩ := max_lt_iff.mp hn
  have : NeZero (n:ℤ) := ⟨by exact_mod_cast (zero_lt_one.trans hn).ne'⟩
  have : a.degree ((n:ℤ) • x) B ≤ ↑((↑((n:ℤ)^2*m)+1)*rk B) := by
    refine a.upper_add_one _ _ _ (fun i hi => hb i ?_)
    contrapose! hi
    simpa only [q, Tile.q, Badge.q_smul] using
      mul_le_mul_of_nonneg_left hi (sq_nonneg (n:ℤ))
  rw [a.degree_scale, ← he, ← EReal.coe_mul,EReal.coe_le_coe_iff] at this
  push_cast at this
  rw [div_lt_iff₀ (sub_pos.mpr hr)] at hn'
  have := hn'.trans_le (mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ n^2 by nlinarith) (sub_pos.mpr hr).le)
  unfold r at this
  linarith

lemma sector_le (x i) {B : Sb X} (h : B ≤ a.sector i) :
    a.degree x B ≤ ↑((a.q i x:ℝ)*rk B) :=
  a.upper _ _ _ (fun _ hi _ y => a.proj_other (ne_of_apply_ne (fun i => a.q i x) hi.ne) (h y))

lemma degree_sector (x i) :
    a.degree x (a.sector i) = ↑((a.q i x:ℝ)*rk (a.sector i)) :=
  (a.sector_le x i le_rfl).antisymm (a.degree_sector_lower x i)

lemma floor (x) (m : ℝ) (hm : ∀ i, m ≤ a.q i x) (B) :
    a.degree x B ≤ ↑(a.total x + m * (rk B - rk (⊤ : Sb X))) := by
  suffices ∀ (s : Finset a.ι) (B), B ⊔ s.sup a.sector = ⊤ →
      a.degree x B ≤ ↑(a.total x + m * (rk B - rk (⊤ : Sb X))) from
    this _ _ (by rw [a.sup_sector,sup_top_eq])
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro B h; simp only [Finset.sup_empty,sup_bot_eq] at h
    simp [h,a.degree_top]
  | @insert i s _ ih =>
    intro B h
    rw [Finset.sup_insert,← sup_assoc] at h
    have hle := (a.degree x).supermod B (a.sector i)
    rw [a.degree_sector] at hle
    refine (EReal.addLECancellable_coe _).add_le_add_iff_right.mp <|
      hle.trans ((add_le_add (ih _ h) (a.sector_le x i inf_le_right)).trans ?_)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlo := rk_mono (inf_le_right (a:=B) (b:=a.sector i))
    nlinarith only [congrArg (m * ·) (rk_sup_add_rk_inf B (a.sector i)), hm i, hlo]



end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
