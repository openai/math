module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Warehouse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.RollGap

/-! Profile order and lattice. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
open ArithmeticIntersections Arith Filter Topology
open scoped Ac
variable {R : Arith} {f g : ℕ → Gauge R} {I J : R.Ideal}

lemma Lands.delta (a : Lands f I) (b : Lands g J) :
    Tendsto (fun n => (f n).delta (g n)) atTop (𝓝 ((ofIdeal I).delta (ofIdeal J))) := by
  let u := ofIdeal I
  let v := ofIdeal J
  have h : Tendsto (fun n => (f n).delta u + (g n).delta v) atTop (𝓝 0) := by
    simpa using Tendsto.add a b
  change Tendsto _ _ (𝓝 (u.delta v))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
  rw [Real.dist_eq,abs_le]
  constructor
  · linarith [u.triangle (f n) v,(f n).triangle (g n) v,u.delta_comm (f n)]
  · linarith [(f n).triangle u (g n),u.triangle v (g n),v.delta_comm (g n)]

lemma pair_ideal (I J : R.Ideal) :
    (ofIdeal I).pair (ofIdeal J) = R.deg (I.sub ⊔ J.sub).quot := by
  change R.deg (I.quot ⊗ₒ J.quot) / (R.unit.rank * R.unit.rank) = _
  rw [show R.unit.rank = 1 from R.rank_unit,mul_one,div_one,
    ← R.deg_iso (J.quot_act I.quot).some]
  have push : I.sub.proj.push J.sub = J.act I.quot := by
    rw [← J.act_unit]
    exact (J.push_act _).trans (by rw [I.sub.short.epic.range,J.actSub_top]; rfl)
  change R.deg (J.act I.sub.quot).quot = _
  rw [R.deg_quot,R.deg_quot,R.deg_quot]
  change I.sub.proj.push J.sub = J.act I.sub.quot at push
  rw [← push,R.deg_proj_push,inf_comm]
  linarith [R.deg_sup_add_deg_inf I.sub J.sub]

lemma sub_equal {X : R.C} {U V : Sb X} [IsTorsion U.quot]
    (h : U ≤ V) (k : R.deg U.quot = R.deg V.quot) : U = V := by
  rw [R.deg_quot,R.deg_quot] at k
  have e : U.proj.push V = ⊥ := by
    refine R.eq_bot_of_deg_eq_zero ?_
    rw [R.deg_proj_push]
    simp only [inf_eq_right.mpr h]
    linarith
  exact h.antisymm (by simpa using Mor.push_le_iff.mp e.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L} {S : Arith} {ι : Map L.H S}

namespace Warehouse
open Gauge Filter

variable {p q : L.Pt → ℝ} (P : D.Warehouse ι)
include P

lemma delta (a : InCone (eta L) p) (b : InCone (eta L) q) :
    (ofIdeal (D.ideal ι p)).delta (ofIdeal (D.ideal ι q)) = rollGap (eta L) p q := by
  obtain ⟨_,_,h,t⟩ := P.receipt ι a
  obtain ⟨_,_,k,s⟩ := P.receipt ι b
  refine tendsto_nhds_unique ((P.lands h (ships t)).delta (P.lands k (ships s)))
    ((P.toCorrespondence.isometry h k).congr fun n => ?_)
  rw [(Gauge.unitFare ι).delta (ships t n) (ships s n),one_mul]


lemma join_mass (a : InCone (eta L) p) (b : InCone (eta L) q) :
    S.deg ((D.ideal ι p).sub ⊔ (D.ideal ι q).sub).quot =
      ∫ x, min (p x) (q x) ∂eta L := by
  have k := P.delta a b
  rw [delta_mass,pair_ideal,ideal_mass,ideal_mass,P.mass a,P.mass b] at k
  have h : rollGap (eta L) p q = (∫ x, p x ∂eta L) + (∫ x, q x ∂eta L)
      - 2 * ∫ x, min (p x) (q x) ∂eta L := by
    have i : Integrable (fun x => min (p x) (q x)) (eta L) := a.integrable.inf b.integrable
    rw [← integral_add' a.integrable b.integrable, ← integral_const_mul,
      ← integral_sub (a.integrable.add b.integrable) (i.const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.add_apply, min_def]
    split
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  linarith

lemma ideal_inf (a : InCone (eta L) p) (b : InCone (eta L) q) :
    InCone (eta L) (p ⊓ q) ∧
    (D.ideal ι (p ⊓ q)).sub = (D.ideal ι p).sub ⊔ (D.ideal ι q).sub := by
  have c : InCone (eta L) (p ⊓ q) := ⟨le_inf a.nonneg b.nonneg,a.integrable.inf b.integrable⟩
  have : IsTorsion ((D.ideal ι p).sub ⊔ (D.ideal ι q).sub).quot :=
    have : IsTorsion (D.ideal ι p).sub.quot := (D.ideal ι p).torsion
    .of_epic (Sb.quotOfLE_epic le_sup_left)
  refine ⟨c, (sub_equal (sup_le ?_ ?_) ((P.join_mass a b).trans (P.mass c).symm)).symm⟩
  · exact (Ideal.sub_order ..).mpr (P.law.antitone c a inf_le_left)
  · exact (Ideal.sub_order ..).mpr (P.law.antitone c b inf_le_right)

lemma order (a : InCone (eta L) p) (b : InCone (eta L) q) :
    (D.ideal ι p).sub ≤ (D.ideal ι q).sub ↔ q ≤ᵐ[eta L] p := by
  refine ⟨fun h => ?_, fun h => (Ideal.sub_order ..).mpr (P.law.ae_antitone b a h)⟩
  obtain ⟨c,i⟩ := P.ideal_inf a b
  rw [sup_eq_right.mpr h] at i
  have eq := le_antisymm ((Ideal.sub_order ..).mp i.le) ((Ideal.sub_order ..).mp i.ge)
  have k := P.delta c b
  rw [eq,delta_self_ideal] at k
  exact ((rollGap_zero c b).mp k.symm).mono fun _ e => e.ge.trans inf_le_left

lemma ideal_sup (a : InCone (eta L) p) (b : InCone (eta L) q) :
    InCone (eta L) (p ⊔ q) ∧
    (D.ideal ι (p ⊔ q)).sub = (D.ideal ι p).sub ⊓ (D.ideal ι q).sub := by
  have c := a.sup b
  have : IsTorsion (D.ideal ι (p ⊔ q)).sub.quot := (D.ideal ι _).torsion
  refine ⟨c, sub_equal (le_inf
    ((Ideal.sub_order ..).mpr (P.law.antitone a c le_sup_left))
    ((Ideal.sub_order ..).mpr (P.law.antitone b c le_sup_right))) ?_⟩
  obtain ⟨d,i⟩ := P.ideal_inf a b
  have k : (D.ideal ι (p ⊔ q)).mass + (D.ideal ι (p ⊓ q)).mass =
      (D.ideal ι p).mass + (D.ideal ι q).mass := by
    rw [P.mass c,P.mass d,P.mass a,P.mass b, ← integral_add c.integrable d.integrable,
      ← integral_add a.integrable b.integrable]
    exact integral_congr_ae (.of_forall fun x => max_add_min ..)
  change S.deg (D.ideal ι (p ⊔ q)).sub.quot + S.deg (D.ideal ι (p ⊓ q)).sub.quot =
    S.deg (D.ideal ι p).sub.quot + S.deg (D.ideal ι q).sub.quot at k
  rw [i] at k
  simp only [S.deg_quot] at k ⊢
  linarith [S.deg_sup_add_deg_inf (D.ideal ι p).sub (D.ideal ι q).sub]

end Warehouse
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
