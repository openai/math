module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplingTriangular
import OAI.NumberTheory.Langlands.LatticeModifications.LiftBox
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Pixel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.Riff

/-! # Dense buttons -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof

open ArithmeticGeometry.Langlands Langlands
open Tags Langlands.Witt

variable {R : Roster} {F : FieldOver R.toGround}
variable {S : Shape R} {C : Scene S F}
local notation "D" => F.osc.Frame
local notation "A" => F.osc.W
local notation "O" => F.osc.ball
local notation "ι" => algebraMap A D
local notation "J" => F.osc.depth
open Shape Gauge
open Scene Tune Sampling
variable {b : Prism F} {c : C.Framed}

lemma scale (b : Prism F) (x : A) (h : ι x ∈ J b.a) :
    ∃ y, x = WittVector.teichmuller R.p b.α * y := by
  rw [← Ideal.mem_comap,F.osc.comap_depth,Osc.bracket,mem_integralDepth_iff] at h
  have ha : (b.α : F.K) ≠ 0 := norm_pos_iff.mp (b.norm ▸ Real.exp_pos _)
  have k (i) : (x.digit i : F.K) / b.α ∈ unitBall F.K := by
    change ‖_ / _‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr ha)]
    exact (h i).trans_eq b.norm.symm
  obtain ⟨y,hy⟩ := WittVector.exists_digit (p := R.p) (fun i => (⟨_,k i⟩ : O))
  refine ⟨y,WittVector.ext_digit fun i => ?_⟩
  rw [WittVector.digit_teichmuller_mul,hy]
  exact Subtype.ext (mul_div_cancel₀ _ ha).symm

lemma approximate [TriangularLaw] {y : C.Strings}
    (h : C.Near (.const b.a) c.strings y) (d : ℝ) (hd : b.a ≤ d) :
    ∃ z, Depths.Button (.const b.a) z ∧ C.Near (.const d) y (c.button z).strings := by
  have ok (i) : (C.tags i).BoxOK J R.p := ofTag_boxOK _ _
  have nat : (Depths.const b.a : S.Depths).Native := .const b.pos
  choose f hf e using fun i =>
    Tags.Framed.exists_perturb (ok i) (nat i) (c i) (y i) (h i)
  let x : C.Framed := fun i => (c i).perturb J (f i)
  have near : Tune.Near (.const b.a) (ofFramed c) (ofFramed x) :=
    near_iff.mpr (fun i => (c i).perturb_box (ok i).toDepthOK (nat i) (hf i))
  choose g hg using fun i r => scale b _ (hf i r)
  let u (r : S.Rung) := g (rungEquiv.symm r).1 (rungEquiv.symm r).2
  have data : (ofFramed x).data = (ofFramed c).data *
      shear (WittVector.teichmuller R.p b.α • u) := by
    funext i
    rw [mul_shear]
    refine ((c i).perturb_data (ok i).toDepthOK (nat i) (hf i)).trans ?_
    congr 1
    funext r
    change f i r = _ * u (rungEquiv ⟨i,r⟩)
    unfold u
    rw [Equiv.symm_apply_apply]
    exact hg _ _
  let X : Flutter b c (S.Rung ⊕ S.Rung) :=
    ⟨fun _ => x, fun _ => u, fun _ => data, fun _ => near, fun _ => shimmer_const _ _⟩
  obtain ⟨s,hs,H⟩ := tuneSingle (.refl _) X (fun _ _ _ _ _ => rfl) d
  obtain ⟨z,hz⟩ := hush s hs 0
  refine ⟨_,prism_button b z,?_⟩
  rw [← show x.strings = y from funext e]
  exact (H _ ⟨hd,le_rfl⟩ 0 z).mpr (fun i => by rw [hz,norm_zero]; exact Real.exp_nonneg _)

lemma recover {d e : S.Depths} {z} (he : e.Native) (hz : e.Button z)
    (hd : d.Native) (h : C.Near d c.strings (c.button z).strings) :
    d.Button z := by
  intro r
  obtain ⟨⟨i,r⟩,rfl⟩ := bijective_toRung.2 r
  have ok : (C.tags i).DepthOK J R.p := C.depthOK F.osc i
  have a : Tags.Framed.Box J (e i) (c i) (c.button z i) :=
    ((ofFramed c).button_near he hz).box i
  have y := congrFun ((ofFramed c).button_data he hz) i
  rw [rise,mul_shear] at y
  have v := Tags.Framed.inBox_of_compare ok (hd i) (a.near (he i)) y ?_ (h i) r
  · rw [Depths.rung_toRung, ← F.osc.teich_mem_bracket, ← F.osc.comap_depth]
    exact v
  · intro j t
    dsimp only
    rw [F.osc.comap_depth]
    exact teich_recover (C.tag ⟨i,j.1⟩)

public theorem buttons [TriangularLaw] : ButtonAPI where
  recover _ _ he hz hd h := recover he hz hd h
  dense {R S F C d} c {y} hd hy t := by
    let f (i : (i : R.I) × (S.profile i).BoxIdx) := d i.1 i.2
    obtain ⟨a,ha,ad⟩ : ∃ a, 0 < a ∧ ∀ i, a ≤ f i := by
      cases isEmpty_or_nonempty ((i : R.I) × (S.profile i).BoxIdx)
      · exact ⟨1, zero_lt_one, fun i => isEmptyElim i⟩
      obtain ⟨i,hi⟩ := Finite.exists_min f
      exact ⟨_, (hd i.1).pos i.2,hi⟩
    have hp := Nat.one_lt_cast (α := ℝ) |>.mpr (Nat.Prime.one_lt (p := R.p) Fact.out)
    have hl := Real.log_pos hp
    obtain ⟨q,q0,qa⟩ := exists_rat_btwn (div_pos ha hl)
    have hq := mul_pos q0 hl
    have g : ‖F.scale q‖ = Real.exp (-(q * Real.log R.p)) := by
      rw [F.norm_scale,pRad,Real.rpow_def_of_pos (zero_lt_one.trans hp),mul_neg,mul_comm]
    let b : Prism F := ⟨⟨_,g.trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq.le))⟩, _, hq,g⟩
    obtain ⟨m,hm⟩ := (Set.finite_range f).bddAbove
    have lo : Depths.const b.a ≤ d :=
      fun i j => ((lt_div_iff₀ hl).mp qa).le.trans (ad ⟨i,j⟩)
    let e := max b.a (max t m)
    obtain ⟨z,hz,h⟩ := approximate (b := b) (hy.mono lo) e (le_max_left ..)
    have le : d ≤ Depths.const e := fun i j =>
      (hm (Set.mem_range_self ⟨i,j⟩)).trans ((le_max_right ..).trans (le_max_right ..))
    exact ⟨z, recover (.const b.pos) hz hd (hy.trans (h.mono le)),
      h.mono (Depths.const_mono ((le_max_left ..).trans (le_max_right ..)))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
