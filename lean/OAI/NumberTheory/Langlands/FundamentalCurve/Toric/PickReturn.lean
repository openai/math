module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FocusLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PickLimit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Spin.Printed.PrintWheel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Period.RecoveryBack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic

/-!
# Return from interpolation and shear
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac Reg

variable {B : Base} [Compatible B.R] [Excess B.R] {G : Type} [Finite G]
  {H : Axes B.R} {S : SectorRay B G} {σ : Set Nat.Primes}

namespace Focus.Bright
variable {l : Lens} {s : Spin} {δ ε β M : ℝ} {p : Picker H l δ}
  {F : Focus p s} [Fintype s.posn]
  {cen : Fin s.d → ℝ} {r : s.Printed (H s.A) S cen}
  {q : Nat.Primes} [(B.prime q).canSpec.Good]
  {e : Fin s.d → ℤ}

lemma back (b : F.Bright r.wheel (B.prime q) (key e) ε)
    (shears : Shears H S) (away : q ≠ S.r)
    (tr : ∀ c, (H p.W).Translation S c)
    (era : s.Era ε) (fine : p.Fine M ε β)
    (sign : Signed (s := s) e) :
    ∃ U, Back (H p.W) S q (newCenter (s := s) p.m e cen) U
      (M⁻¹*s.T) s.T (δ*p.W) M⁻¹ := by
  obtain ⟨N,lo,up,f,whole,epi,h⟩ :=
    shears s p.m ε p.W p.r e cen p.power p.wp p.depth fine.pos era fine.narrow sign
  let c := newCenter (s := s) p.m e cen
  let law := F.law p.wp
  have wp : 0 < (H p.W).E.rank := law.rank.symm ▸ p.wp
  let J : Reg B.R := ⟨_, law.neutral, wp⟩
  let A : Reg B.R := ⟨_, (tr c).neutral, wp⟩

  let pass : Coupler F.Y J := ⟨p.pass, p.whole, p.epic⟩
  let shear : Coupler (r.frame ⊗ᵣ J) (A ⊗ᵣ N) := ⟨f,whole,epi⟩
  apply b.o.toPeriod.back (tr c) away fine.grade
  refine b.lift fine.bp fine.half fine.loss fine.small (U := A) law.rank lo up
    (((Coupler.id _).tensor pass).seq shear) ?_
  intro i
  rw [Coupler.aim_seq, Coupler.aim_tensor, Coupler.aim_id]
  refine le_trans ?_ ((h i).trans (Sb.tensor_mono (law.mono _ fine.room) le_rfl))
  exact shear.mono (Sb.tensor_mono le_rfl (Mor.push_le_iff.mpr le_rfl))

end Focus.Bright

theorem pick_return [∀ q, (B.prime q).canSpec.Good]
    (pick : Pickers H) (shear : Shears H S)
    (L : ∀ {w : ℝ}, 0 < w → (H w).Law)
    (tr : ∀ {w : ℝ}, 0 < w → ∀ c, (H w).Translation S c)
    (stamp : ∀ {s : Spin}, 0 < (s.A : ℝ) → ∀ c, s.Printed (H s.A) S c)
    (wt : ∀ q, (B.prime q).weight = 1)
    (kit : ∀ {q T}, Period (B.prime q) T → TaxKit (B.prime q) T)
    (nr : S.r ∉ σ) (h : BeaconHits H S σ) :
    ReturnI H S σ := by
  obtain ⟨l,hit⟩ := h
  intro δ pos lt
  obtain ⟨p⟩ := pick l δ pos lt
  refine ⟨p.W,p.wide, fun M m => ?_⟩
  obtain ⟨ε,β,fine⟩ := p.fine L M m
  obtain ⟨Q,Qm⟩ := exists_nat_gt M
  obtain ⟨q,hq,large,s,era,d,good,input⟩ := hit ε fine.pos (Q+3)
  have tp : 0 < s.T := pos_of_mul_pos_left (zero_lt_one.trans_le era.large) fine.pos.le
  have away : q ≠ S.r := fun e => nr (e ▸ hq)
  let a := s.T / p.W
  obtain ⟨b, cost⟩ := fresh_centers s p.power (M*a)
  obtain ⟨e,sign,cheap⟩ := input b
  obtain ⟨c,hc,cc⟩ := cost e sign
  let := Fintype.ofFinite s.posn
  have r := stamp (s := s) (by linarith only [era.A]) (fun i => b i)
  let F : Focus p s := ⟨d,good,L⟩
  have per : Period (B.prime q) s.T := ⟨wt _,tp⟩
  have bright : F.Bright r.wheel (B.prime q) (key e) ε := by
    refine ⟨⟨per,r.vibrant q away (by omega) s.T,r.stamp_rational⟩,
      kit per, (mul_comm s.T ε) ▸ era.large, fun i => ?_⟩
    rw [Wheel.spin, Finset.sup_univ_eq_iSup]
    exact cheap (Lens.step i) i.isLt
  have ma := (le_div_iff₀ p.wp).mpr ((mul_le_mul_iff_left₀ fine.pos).mp
    (fine.long.trans era.large))
  refine ⟨q,hq,Qm.le.trans (Nat.cast_le.mpr (by omega)), a,c,ma,cc,?_⟩
  have dur : a * p.W = s.T := div_mul_cancel₀ _ p.wp.ne'
  rw [hc, mul_assoc, dur]
  exact bright.back shear away (tr p.wp) era fine sign
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
