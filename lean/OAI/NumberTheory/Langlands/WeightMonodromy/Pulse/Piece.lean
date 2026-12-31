module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Peak
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Console
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High.Integral
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template.Angles
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Path
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Bundle
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Project

/-!
# High pulse: cast one bit, one home

Use moments and Hermite interpolation. Compare
`tests-interpolation`, The high digits in the full test.
Guard moments through single suffix cuts. Project final
output also within this bit here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle
open Finset

lemma Combines.sum {P : ∀ {X : Type}, (Ω → X) → Prop} (h : Combines P)
    {X : Type} [AddCommMonoid X] {ι : Type*} {I : Finset ι} {f : ι → Ω → X}
    (hf : ∀ j ∈ I, P (f j)) : P (∑ j ∈ I, f j) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact h.const 0
  | insert i I hi ih =>
    simp only [forall_mem_insert] at hf
    rw [sum_insert hi]
    exact h.map (h.pair hf.1 (ih hf.2)) (fun a => a.1 + a.2)

namespace Peak

open High

abbrev Letter := Ω → 𝓞 Q

variable {W : Web}

def N (P : Peak W) := (W.p : ℕ) ^ P.t

variable {P : Peak W} {T : Template P.X}

lemma exp_q (P : Peak W) : (P.N : ℝ) = exp P.q := by
  rw [N,q,Nat.cast_pow, exp_nat_mul, Web.L,
    exp_log (by exact_mod_cast W.p.2.pos : 0 < ((W.p:ℕ):ℝ))]

lemma base_power (P : Peak W) :
    (P.N : Letter) ^ (4*P.k) = (W.p : Letter) ^ P.base := by
  rw [N,Nat.cast_pow,←pow_mul,mul_comm,base]

def pieceSize (P : Peak W) := (4*P.k : ℝ)*P.q + 4*P.w

namespace Valid

variable (h : P.Valid)
include h

lemma hH : 0 ≤ P.H := h.temp.pos.le

lemma share : P.H ≤ 1/10 * P.light := by
  rw [light, ← mul_assoc]
  have hk : 1 ≤ (P.k:ℝ)^3 := one_le_pow₀ (by exact_mod_cast h.pos)
  exact le_mul_of_one_le_left h.hH (by linarith)

lemma hot : 0 ≤ P.light := by linarith [h.share,h.hH]

lemma guard_nonneg : 0 ≤ P.shield := by
  have := h.hH
  have := (Large.gap_pos h.large).le
  unfold shield
  positivity

lemma big : BigMarker P.k P.N P.q P.w :=
  ⟨h.w_ge,h.gap,by simpa using h.k_w,(exp_q P).le⟩

lemma q_nonneg : 0 ≤ P.q := h.big.w_nonneg.trans h.big.q_ge

variable [FineWeb W] {s t : Set ℕ} {a M : Letter}

structure HasMoments (P : Peak W) (T : Template P.X) (s : Set ℕ) (L : ℕ → Letter) (i : ℕ) :
    Prop where
  beam (j) : j ≤ i → Beam W s (T.tailCut P.k j) (L j)
  fits (j) : j ≤ i → Fits (L j) (P.w + j * (P.q + 4*P.w))

lemma moments (ht : T.Good) (hst : Space s t)
    (ha : Beam W s (T.anchor 1) a) (wa : Fits a P.w)
    (uM : Uses s M) (wM : Fits M (P.q+P.w)) {n} (hn : n ≤ 4*P.k) :
    ∃ (d : Deal W) (L : ℕ → Letter),
      d.Step s t (n * P.per P.shield) ∧
      HasMoments P T t L n ∧ L 0 = a ∧
      ∀ i m, d.ask i m → ∀ j, 1 ≤ j → j ≤ n →
        m.Tap (patch (T.tailCut P.k j) P.shield) (center M L j) := by
  induction n generalizing t with
  | zero =>
    refine ⟨0,fun _ => a,by simpa using Deal.Step.zero (W := W) hst.st,⟨?_,?_⟩,
      rfl,fun _ _ _ _ _ _ => by omega⟩
    · rintro _ hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact (ha.mono hst.st).widen ht.sector_one.meas (ht.sector_tail _ _).meas (ht.anchor_tail _)
    · simpa using wa
  | succ n ih =>
    obtain ⟨u,hsu,hut⟩ := hst.half
    obtain ⟨d,L,hd,hm,e,tap⟩ := ih hsu (by omega)
    have up : Uses u (pre M L (n+1)) := by
      unfold pre
      have c := Combines.uses u
      apply ReadsOnly.map (c.sum ?_) Neg.neg
      intro j hj
      exact (uM.mono hsu.st).map₂ (hm.beam j (Nat.lt_succ_iff.mp (mem_range.mp hj))).uses
        (fun x y => (n+1).choose j * (-x)^((n+1)-j) * y)
    have wp := h.big.pre_width wM hn (L := L) (fun j hj => hm.fits j (by omega))
    have nn := h.q_nonneg
    have wn := h.big.w_nonneg
    have cap : ((n+1:ℕ):ℝ) * (P.q + 4*P.w) ≤ P.U := by
      refine le_trans ?_ h.cap
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    obtain ⟨g,y,hg,hy,wy,ty⟩ :=
      project_suffix (W := W) hut ⟨_, ht.tail_eq P.k (n+1)⟩ h.gate h.guard_nonneg
        (by positivity) cap up wp
    let L' := Function.update L (n+1) y
    have new : L' (n+1) = y := Function.update_self ..
    have old (j) (hj : j ≤ n) : L' j = L j := Function.update_of_ne (by omega) _ _
    refine ⟨d+g,L',?_,⟨?_,?_⟩,(old _ (Nat.zero_le n)).trans e,?_⟩
    · rw [Nat.cast_add_one, add_mul, one_mul]
      exact hd.add hg
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|hl
      · simpa only [new] using hy
      rw [old j (by omega)]
      exact (hm.beam j (by omega)).mono hut.st
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|hl
      · rw [new]; exact wy.mono (by linarith [h.gate_w])
      rw [old j (by omega)]
      exact hm.fits j (by omega)
    · rintro i m ⟨hm,hg⟩ j hj hj'
      rcases Nat.eq_or_lt_of_le hj' with rfl|hl
      · rw [center_update]; exact ty i m hg
      rw [center_congr (L' := L) (fun _ h => old _ (by omega))]
      exact tap i m hm _ hj (by omega)

variable {e γ : Letter} {L : ℕ → Letter}

lemma predict (ht : T.Good) (he : IsBit e)
    (be : Beam W s T.drive e) (bg : Beam W s T.drive γ)
    (mom : HasMoments P T s L (4*P.k)) {i} {m : Model (W.B i)}
    (mark : m.Ear (P.S.box P.I 1 P.light i) (marker P.N e γ))
    (tap : ∀ j, 1 ≤ j → j ≤ 4*P.k →
      m.Tap (patch (T.tailCut P.k j) P.shield) (center (marker P.N e γ) L j)) :
    m.Ear ((P.S.s i).box P.J T.home P.k P.H) (out P.k P.N e γ L) := by
  have g := h.ready.active i
  have lit := g.lit_box P.J ht.sector_home.meas P.k h.hH
  rw [out_predict _ _ L he]
  apply ear_sub
  · -- fixed moment combination; terms transparent on home
    apply ear_sum
    intro j hj
    have hj := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have bm := (mom.beam j hj).map
      (((hermite P.k P.N).coeff j : 𝓞 Q) * ·)
    have off := (Flame.off (bm.typed i m) (ht.sector_tail _ _).meas h.hH).narrow
      (ht.sector_tail _ _).meas.compl ht.sector_home.meas
      (ht.tail_off h.pos hj) h.hH
    exact off.ear lit
  · -- centered moment combination
    apply ear_sum
    intro j hj
    have hk := (mem_Ico.mp hj).1
    have hj := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
    have reg := ht.sector_drive.region
    have bm : Beam W s T.drive (marker P.N e γ) :=
      be.map₂ bg reg (fun x y => P.N*x+y)
    have bv : Beam W s T.drive (centeredCoeff P.k P.N j e γ) :=
      be.map₂ bg reg (fun x y => (centered P.k P.N (zed y) (zed x) j : 𝓞 Q))
    rw [mul_comm]
    refine Model.Ear.mono ?_
      (g.box_mono' h.small (Filter.Eventually.of_forall fun _ => le_rfl) le_rfl le_rfl)
    apply (h.high.optics i).activate ht.polar h.k_ge hj hk h.temp.pos h.r_pos
      (le_refl P.shield) (bm.typed _ _) (bv.typed _ _)
    · exact mark.mono (g.box_mono' h.wide
        (Filter.Eventually.of_forall (Set.subset_univ _)) le_rfl le_rfl)
    · exact fun l hl => (mom.beam l (hl.trans hj)).typed _ _
    · exact fun l hlo hl => tap l hlo (hl.trans hj)

lemma peel (ht : T.Good) (bg : Beam W s T.drive γ)
    (mom : HasMoments P T s L (4*P.k)) {i} {m : Model (W.B i)}
    (pad : Warm m P.light γ) (e : Letter) :
    Flame m T.home P.H (out P.k P.N e γ L - (W.p : Letter)^P.base * (L 0 * e)) := by
  rw [mul_comm (L 0), ← mul_assoc, out, base_power, add_sub_cancel_left]
  apply Flame.sum
  intro j hj
  have hj := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have ta := (mom.beam j hj).typed i m
  exact Warm.interpolate (ht.sector_tail _ _) ht.sector_drive ht.sector_home.meas
    (fun _ ha _ hb => ht.tail_sep h.pos hj ha hb)
    le_rfl h.hot h.hH
    (fun _ ha _ hb _ hc _ _ he he' => by
      rw [mul_zero, zero_add]
      exact h.share.trans (mul_le_mul_of_nonneg_right
        (ht.tail_share h.pos hj ha hb hc he he') h.hot))
    (typed_zero ta) pad ta (bg.typed i m)
    (fun x y => correction P.k P.N (zed y) j * x)

structure Piece (P : Peak W) (T : Template P.X) (s : Set ℕ)
    (a e γ : Letter) (d : Deal W) (y : Letter) : Prop where
  beam : Beam W s T.home y
  fits : Fits y P.pieceSize
  hit {i} {m : Model (W.B i)} :
    d.ask i m → m.Ear (P.S.box P.I 1 P.light i) (marker P.N e γ) →
    m.Ear (P.target i) y
  peel {i} {m : Model (W.B i)} :
    d.ask i m → Warm m P.light γ →
    Flame m T.home P.H (y - (W.p : Letter)^P.base * (a * e))

lemma piece (ht : T.Good) (hst : Space s t)
    (ha : Beam W s (T.anchor 1) a) (wa : Fits a P.w)
    (he : IsBit e) (be : Beam W s T.drive e)
    (bg : Beam W s T.drive γ) (wg : Fits γ P.w) :
    ∃ d : Deal W, d.Step s t P.pieceFee ∧ ∃ y, Piece P T t a e γ d y := by
  obtain ⟨u,hsu,hut⟩ := hst.half
  have uses : Uses s (marker P.N e γ) :=
    be.uses.map₂ bg.uses (fun x y => P.N*x + y)
  obtain ⟨d,L,hd,mom,zero,tap⟩ :=
    h.moments ht hsu ha wa uses (h.big.marker_width he wg) le_rfl
  have be' := be.mono hsu.st
  have bg' := bg.mono hsu.st
  have uo : Uses u (out P.k P.N e γ L) := by
    have u1 := be'.uses.map₂ (mom.beam 0 (Nat.zero_le _)).uses
      (fun x y => (P.N : 𝓞 Q)^(4*P.k)*x*y)
    have u2 : Uses u (∑ j ∈ range (4*P.k+1), corr P.k P.N j γ * L j) :=
      (Combines.uses u).sum (fun j hj =>
        bg'.uses.map₂ (mom.beam j (Nat.lt_succ_iff.mp (mem_range.mp hj))).uses
          (fun x y => correction P.k P.N (zed x) j * y))
    exact u1.map₂ u2 (·+·)
  have wo := h.big.out_width he wg mom.fits
  have nn := h.q_nonneg
  have wn := h.big.w_nonneg
  have cap : 4 * (P.k : ℝ)*P.q + 3*P.w ≤ P.U := by
    refine le_trans ?_ h.cap
    gcongr
    linarith
  obtain ⟨g,y,hg,by',wy,err⟩ :=
    project (W := W) hut ht.sector_home h.gate h.hH (by positivity) cap uo wo
  refine ⟨d+g,?_,y,by',?_,?_,?_⟩
  · push_cast at hd
    exact hd.add hg
  · exact wy.mono (by unfold pieceSize; linarith [h.gate_w])
  · rintro i m ⟨hd,hg⟩ mark
    have eo := h.predict ht he be' bg' mom mark (tap i m hd)
    have a := h.ready.active i
    have ey := ear_add ((err i m hg).ear
      (a.lit_box _ ht.sector_home.meas _ h.hH)) eo
    rw [sub_add_cancel] at ey
    exact (a.full_box ht.sector_home.meas (by'.typed i m) ey).mono
      (h.ready.ramp_le_box _ _ h.hH _)
  · rintro i m ⟨-,hg⟩ pad
    rw [← zero]
    exact (err i m hg).through (h.peel ht bg' mom pad e)

end Valid
end Peak
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
