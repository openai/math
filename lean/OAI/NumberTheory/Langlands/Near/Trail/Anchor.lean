module

public import OAI.NumberTheory.Langlands.Near.Trail.Rail
import OAI.NumberTheory.Langlands.Near.Trail.Harness
import OAI.NumberTheory.Langlands.Near.Low
import OAI.NumberTheory.Langlands.Near.Patch

/-!
# Anchor a rail by frame perturbation
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped Analysis.Langlands.MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type} [Group H] [TopologicalSpace H]

namespace Trail

open Analysis.Langlands ArithmeticGeometry.Langlands

variable {T : Trail p n H} {u v w : Bool} {X Y : Panel p n I H} {K : ℝ}

omit [Group H] [TopologicalSpace H] in
private lemma climb_apply (m) (Z : Panel p n I H) (i j) :
    climb m Z i j = ridge p I H 0 ^ m * Z i j := rfl

omit [Group H] [TopologicalSpace H] in
private lemma climb_one (Z : Panel p n I H) (i j) :
    climb 1 Z i j = ridge p I H 0 * Z i j := by rw [climb_apply,pow_one]

omit [Theory] in
private lemma pair (M : Type) [NormedAddCommGroup M] [IsUltrametricDist M] :
    IsUltrametricDist (M × M) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => max_le ?_ ?_
  · exact NA.add_le ((le_max_left ..).trans (le_max_left ..))
      ((le_max_left ..).trans (le_max_right ..))
  · exact NA.add_le ((le_max_right ..).trans (le_max_left ..))
      ((le_max_right ..).trans (le_max_right ..))

section
omit [TopologicalSpace H]

private lemma cc (m) : Continuous (climb (p:=p) (n:=n) (I:=I) (H:=H) m) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun X => by rw [one_mul]; exact climb_le ..

private lemma ce : Continuous (eye (p:=p) (n:=n) (I:=I) (H:=H)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun X => by rw [one_mul]; exact eye_le ..

omit [Group H] in
private lemma cw (k) : Continuous (wave (p:=p) (n:=n) (I:=I) (H:=H) k) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun X => by rw [one_mul]; exact wave_le ..
end

variable [IsTopologicalGroup H] [CompactSpace H]

private lemma detect_plain (s : Safe I T.S) (gap : Gaps p I K)
    (hx : T.Band false false X) (hy : T.Band false false Y) (xe : eye X = 0) (k)
    {r : ℝ} (rp : 0 < r) (d : ‖wave k X - climb 1 Y‖ ≤ r) :
    ∃ Z, T.Band false false Z ∧ ‖X - climb 1 Z‖ ≤ K*r := by
  have b (i j) := gap.low_detect (hx.shelves s i j) (hy.shelves s i j)
    (congrArg (fun z => z i j) xe) k rp (by
      simpa only [Matrix.sub_apply,wave_apply,climb_one] using
        (MNA.entry_le _ i j).trans d)
  choose z m e using b
  have kn := zero_le_one.trans gap.large
  refine ⟨Matrix.of z,.plain m,(Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_⟩
  rw [Matrix.sub_apply,climb_one]
  exact e i j

private lemma solve_plain (s : Safe I T.S) (gap : Gaps p I K)
    (hx : T.Band false false X) (xe : eye X = 0) (k)
    {r b : ℝ} (rp : 0 < r) (rb : r ≤ b) (xb : ‖X‖ ≤ b) :
    ∃ Y Z, T.Band false false Y ∧ eye Y = 0 ∧ T.Band false false Z ∧
      ‖Y‖ ≤ K*b ∧ ‖X - wave k Y - climb 1 Z‖ ≤ r := by
  have t (i j) := gap.low_solve (hx.shelves s i j)
    (congrArg (fun z => z i j) xe) k rp rb ((MNA.entry_le X i j).trans xb)
  choose y m e d last using t
  choose z mz dz using last
  have kn := zero_le_one.trans gap.large
  refine ⟨Matrix.of y,Matrix.of z,.plain m,Matrix.ext e,.plain mz,
    (Matrix.norm_le_iff (mul_nonneg kn (rp.le.trans rb))).mpr d,
    (Matrix.norm_le_iff rp.le).mpr fun i j => ?_⟩
  rw [Matrix.sub_apply,Matrix.sub_apply,wave_apply,climb_one]
  exact dz i j

section

variable {δ : ℝ}
variable (s : Safe I T.S) (gap : Gaps p I K) (h : T.Harness I δ u v)

omit [IsTopologicalGroup H] [CompactSpace H] in
private lemma on_climb (m : ℕ) (Z : Panel p n I H) : h.on (climb m Z) = climb m (h.on Z) :=
  h.on.map_smul _ _

include s gap h

private lemma climb_iso (hx : T.Band u v X) (m) :
    ‖climb m X‖ = ‖X‖ := by
  obtain ⟨Y,rfl⟩ := h.on.surjective X
  rw [← on_climb,h.iso,h.iso]
  have b := (h.band _).mp hx
  refine le_antisymm (climb_le ..)
    ((Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_)
  rw [← gap.ridge_mul (b.shelves s i j) m,← climb_apply]
  exact MNA.entry_le _ i j

variable (d : 0 < δ) (dh : K*δ = 1/2)
include d dh

private lemma detect_step (k) (hx : T.Band u v X) (xe : eye X = 0)
    (step : T.Deep u v 1 (wave k X))
    {r : ℝ} (rp : 0 < r) (xb : ‖X‖ ≤ r) :
    ∃ Z, T.Band u v Z ∧ ‖X - climb 1 Z‖ ≤ r*(1/2) := by
  obtain ⟨Y,b,e⟩ := step
  obtain ⟨X,rfl⟩ := h.on.surjective X
  obtain ⟨Y,rfl⟩ := h.on.surjective Y
  rw [h.iso] at xb
  rw [h.band] at hx b
  rw [h.kernel] at xe
  have small : ‖wave k X - climb 1 Y‖ ≤ δ*r := by
    rw [← h.iso,map_sub, on_climb,e,norm_sub_rev]
    exact (h.comm_error d.le _ (wave_le k) X).trans (mul_le_mul_of_nonneg_left xb d.le)
  obtain ⟨Z,g,c⟩ := detect_plain s gap hx b xe k (mul_pos d rp) small
  refine ⟨_,(h.band _).mpr g,?_⟩
  rwa [← on_climb,← map_sub,h.iso,mul_comm r,← dh,mul_assoc]

private lemma solve_step (k) (hx : T.Band u v X) (xe : eye X = 0)
    {r : ℝ} (rp : 0 < r) (xb : ‖X‖ ≤ r) :
    ∃ Y Z, T.Band u v Y ∧ eye Y = 0 ∧ T.Band u v Z ∧
      ‖Y‖ ≤ K*r ∧ ‖X - wave k Y - climb 1 Z‖ ≤ r*(1/2) := by
  obtain ⟨X,rfl⟩ := h.on.surjective X
  rw [h.iso] at xb
  rw [h.band] at hx
  rw [h.kernel] at xe
  obtain ⟨Y,Z,m,c,n,b,g⟩ := solve_plain s gap hx xe k
    (r:=r*(1/2)) (by positivity) (by linarith) xb
  refine ⟨_,_,(h.band _).mpr m,(h.kernel _).mpr c,(h.band _).mpr n,
    (h.iso _).trans_le b,?_⟩
  rw [← h.iso,map_sub,map_sub,on_climb] at g
  have q := (h.comm_error d.le _ (wave_le k) Y).trans (mul_le_mul_of_nonneg_left b d.le)
  rw [← mul_assoc,mul_comm δ K,dh,mul_comm] at q
  convert! NA.sub_le g q using 2
  abel

variable (spin : T.Spins I)
include spin

private lemma detect_final (hx : T.Band u v X) (xe : eye X = 0) (k)
    (target : T.Deep u v 1 (wave k X)) : T.Deep u v 1 X := by
  let P r Y := T.Band u v Y ∧ ‖X-climb 1 Y‖ ≤ r
  have step (r) (rp : 0 < r) (Y) (hp : P r Y) :
      ∃ Z, P (r*(1/2)) Z ∧ ‖Z-Y‖ ≤ 1*r := by
    obtain ⟨hy,b⟩ := hp
    have def' : T.Deep u v 1 (wave k (X-climb 1 Y)) := by
      rw [map_sub,wave_climb]
      exact target.sub ((hy.wave spin _).deep _)
    obtain ⟨Z,hz,c⟩ := detect_step s gap h d dh k (hx.sub (hy.climb _))
      (by rw [map_sub,xe,eye_climb Nat.one_pos,sub_self]) def' rp b
    refine ⟨Y+Z,⟨hy.add hz,by rwa [map_add,← sub_sub]⟩,?_⟩
    rw [add_sub_cancel_left,one_mul,← climb_iso s gap h hz 1]
    simpa using NA.sub_le b (c.trans (by linarith))
  have closed : IsClosed {z : ℝ × Panel p n I H | P z.1 z.2} :=
    ((closed_band ..).preimage continuous_snd).inter
      (isClosed_le (continuous_const.sub ((cc _).comp continuous_snd)).norm continuous_fst)
  have init : P ‖X‖ 0 := ⟨.zero, by simp⟩
  obtain ⟨Z,⟨hz,e⟩,_⟩ := patch_limit (by norm_num) (by norm_num)
    (norm_nonneg _) zero_le_one P closed init step
  exact ⟨Z,hz,(sub_eq_zero.mp (norm_le_zero_iff.mp e)).symm⟩

private lemma solve_final (hx : T.Band u v X) (xe : eye X = 0) (k) :
    ∃ Y, T.Band u v Y ∧ eye Y = 0 ∧ T.Deep u v 1 (X - wave k Y) ∧ ‖Y‖ ≤ K*‖X‖ := by
  let P r (y : Panel p n I H × Panel p n I H) :=
    T.Band u v y.1 ∧ eye y.1 = 0 ∧ T.Band u v y.2 ∧ ‖X - wave k y.1 - climb 1 y.2‖ ≤ r
  have step (r) (rp : 0 < r) (y) (hp : P r y) :
      ∃ z, P (r*(1/2)) z ∧ ‖z-y‖ ≤ K*r := by
    obtain ⟨a,e,b,c⟩ := hp
    let F := X - wave k y.1 - climb 1 y.2
    have m : T.Band u v F := (hx.sub (a.wave spin k)).sub (b.climb 1)
    obtain ⟨Y,Z,my,ey,mz,Yb,g⟩ := solve_step s gap h d dh k m (by
      rw [map_sub,map_sub,xe,eye_wave,e,smul_zero,eye_climb Nat.one_pos]; simp) rp c
    have kr : r ≤ K*r := le_mul_of_one_le_left rp.le gap.large
    have z : ‖Z‖ ≤ K*r := by
      rw [← climb_iso s gap h mz 1]
      have f : ‖F - wave k Y‖ ≤ K*r :=
        NA.sub_le (c.trans kr) ((wave_le ..).trans Yb)
      simpa using NA.sub_le f (g.trans (by linarith))
    refine ⟨y+(Y,Z), ⟨a.add my,?_,b.add mz,?_⟩,?_⟩
    · rw [Prod.fst_add,map_add,e,ey,add_zero]
    · change ‖X - wave k (y.1+Y) - climb 1 (y.2+Z)‖ ≤ _
      rwa [map_add,map_add,← sub_sub,← sub_sub,sub_right_comm _ _ (climb 1 y.2)]
    · rw [add_sub_cancel_left]; exact max_le Yb z
  have init : P ‖X‖ (0,0) := ⟨.zero,map_zero _,.zero,by simp⟩
  have closed : IsClosed {z : ℝ × _ | P z.1 z.2} :=
    ((closed_band ..).preimage continuous_snd.fst).inter <|
    (isClosed_eq (ce.comp continuous_snd.fst) continuous_const).inter <|
    ((closed_band ..).preimage continuous_snd.snd).inter <|
    isClosed_le ((continuous_const.sub ((cw k).comp continuous_snd.fst)).sub
      ((cc 1).comp continuous_snd.snd)).norm continuous_fst
  let := pair (Panel p n I H)
  obtain ⟨z,⟨m,e,b,c⟩,t⟩ := patch_limit (by norm_num) (by norm_num)
    (norm_nonneg _) (zero_le_one.trans gap.large) P closed init step
  rw [Prod.mk_zero_zero,sub_zero] at t
  exact ⟨_,m,e,⟨_,b,(sub_eq_zero.mp (norm_le_zero_iff.mp c)).symm⟩,(max_le_iff.mp t).1⟩
end

/-- With small deck and uniform gaps, the rail conclusions hold. -/
public theorem rail (s : Safe I T.S) (spin : T.Spins I) (gap : Gaps p I K)
    (small : ∀ k, ‖T.mat k - 1‖ ≤ (1/2/K)/2) :
    T.Rail I K := by
  have kp := zero_lt_one.trans_le gap.large
  have dp : 0 < (1/2/K) := by positivity
  have do' : (1/2/K) < 1 := (div_lt_one kp).mpr ((by norm_num : (1:ℝ)/2 < 1).trans_le gap.large)
  have e : K*(1/2/K) = 1/2 := mul_div_cancel₀ _ kp.ne'
  let h u v := (harness s do' small u v).some
  exact {
    gaps := gap
    spins := spin
    raise u v := (h u v).raise
    iso := climb_iso s gap (h _ _)
    detect := detect_final s gap (h _ _) dp e spin
    solve_zero := solve_final s gap (h _ _) dp e spin
  }

end Trail
end OAI.NumberTheory.Langlands.Near
