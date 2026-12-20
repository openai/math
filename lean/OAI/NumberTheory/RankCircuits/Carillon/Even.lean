module
public import OAI.NumberTheory.RankCircuits.Carillon.Tally
public import OAI.NumberTheory.RankCircuits.Marker.Reflection

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

open MatTrop

/-- Resonance on a rotation-steady state, with retirement budget. -/
structure EvenTone (D : Instrument E V) (P : Sync.Play V)
    (k : ℕˢ) (r : Row) (t : ℝˢ) (Y : V.Pt) : Prop extends D.Resonant P r t Y where
  ok : RetireOK k
  steady : Steady P k Y

variable {D : Instrument E V} {P : Sync.Play V} {k : ℕˢ}
variable {r : Row} {t : ℝˢ} {Y : V.Pt}

namespace EvenTone

theorem rotate (h : D.EvenTone P k r t Y) {x y : ScoreVec}
    (m : gS.Mod (hvnorm x)) (e : hvnorm x = hvnorm y)
    (off : ∀ i, i ∉ pool k → x i = y i) :
    D.pitchAt r t (pad x) Y =ₐ[gS.v] D.pitchAt r t (pad y) Y := by
  have rm : gS.Mod (hvnorm (pad x)) := by simpa
  have u := reflector_turn (x-y)
  have r := realizes_follow_turn u
  have near := h.steady.turn r u (reflector_off _ (by intro i p; simp [off i p]))
  have z := (h.after r).pitch rm
  rw [wide_trans_pad,hm_reflector,mirrorMat_transpose,
    ← hm_reflector,reflector_match x y e] at z
  trop only [z,h.turnClose r u rm near]

theorem live (h : D.EvenTone P k r t Y) {x : ScoreVec}
    (m : gS.Mod (hvnorm x)) (off : ∀ i, i ∉ pool k → x i = 0)
    {i} (hi : i ∈ pool k) :
    D.pitchAt r t (pad x) Y =ₐ[gS.v] hvnorm x ^ 2 * D.coax r t Y (markCol i) := by
  have e : hvnorm x = hvnorm (hvnorm x • hsingle i 1) := by
    rw [hvnorm_smul,abs_of_nonneg (hvnorm_nonneg _),hvnorm_hsingle, abs_one,mul_one]
  have z := h.rotate m e (by
    intro j p
    rw [off j p]
    have n : j ≠ i := by rintro rfl; contradiction
    generalize hvnorm x = a; standardize with n; simp [n])
  rw [pad_smul,pad_single] at z
  unfold coax
  trop only [z,h.tune.scale (x:=hsingle (markCol i) 1) (by trop) m]

theorem coax_live (h : D.EvenTone P k r t Y) {i j} (hi : i ∈ pool k) (hj : j ∈ pool k) :
    D.coax r t Y (markCol i) =ₐ[gS.v] D.coax r t Y (markCol j) := by
  have z := h.live (x:=hsingle i 1) (by trop)
    (by intro l p; have n : l ≠ i := by rintro rfl; contradiction
        standardize with n; simp [n]) hj
  rwa [hvnorm_hsingle,abs_one,one_pow,one_mul,pad_single] at z

theorem live_sum (h : D.EvenTone P k r t Y) {i} (hi : i ∈ pool k) :
    hcard (ISub (pool k)) * D.coax r t Y (markCol i) ≤ₐ[gS.v] m * D.rateAt r t Y :=
  h.tune.trace.lower _ _ (fun _ hj => by trop only [h.coax_live hi hj])

theorem live_le (h : D.EvenTone P k r t Y) {i} (hi : i ∈ pool k) :
    D.coax r t Y (markCol i) ≤ₐ[gS.v] 2 * D.rateAt r t Y := by
  xtrop only [h.ok.plenty,h.live_sum hi]

theorem bent_le (h : D.EvenTone P k r t Y) {i} (hi : i ∈ pool k)
    (j : Col) {a : ℝˢ} (e : |a| ≤ (hsqrt m)⁻¹) :
    D.pitchAt r t (hsingle (markCol i) 1 + a • hsingle j 1) Y ≤ₐ[gS.v]
      6 * D.rateAt r t Y := by
  have u := h.live_le hi
  have b := h.tune.trace.single j
  have n : a^2 * m ≤ 1 := by
    have b : (hsqrt m)^2=m := by trop
    have p : 0 < hsqrt m := by trop
    rw [← b]
    rw [← mul_pow]
    have : |a * hsqrt m| ≤ 1 := by cash only [p,e]
    cash only [this]
  have v : D.pitchAt r t (a • hsingle j 1) Y ≤ₐ[gS.v] D.rateAt r t Y := by
    unfold coax at b
    xtrop only [b,n,h.tune.scale (x:=hsingle j 1) (by trop) (a:=a) (by trop)]
  unfold coax at u
  xtrop only [u,v, h.tune.para (x:=hsingle (markCol i) 1) (y:=a • hsingle j 1)
    (by trop) (by trop)]

end EvenTone
end Harp.Instrument
end OAI.NumberTheory.RankCircuits
