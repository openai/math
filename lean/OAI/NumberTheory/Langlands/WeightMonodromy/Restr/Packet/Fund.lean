module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart
public import OAI.NumberTheory.Langlands.MarkLeakage
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Trial
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Calibrate
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Meter
import OAI.NumberTheory.Langlands.BandBasic
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Funding rule via horizontal quotient

Pay the leakage into a second profile, plus residuals for trimming
and space not covered by that second profile.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick Set

private lemma pay_push {I : Type} {n : I → ℝ} {R : AR n} {x y : R.C}
    {q : Mor x y} {u K J : Sb (R.gen x)} {d T b r : ℝ}
    (hf : R.Flat) (hd : 0 ≤ d) (hT : 0 ≤ T) (hk : gap K J ≤ r)
    (h : ↑(d * rk u + T * gap J u) - R.d x u ≤ ↑(b - T * r)) :
    ∃ v, -R.d y v + ↑(d * rk v + T * (rk (v ⊔ (R.gen.map q).push K) - rk v)) ≤ ↑b := by
  let p := R.gen.map q
  refine ⟨p.push u, ?_⟩
  rw [sup_comm, ← gap_eq]
  have ha : d * rk (p.push u) + T * gap (p.push K) (p.push u) ≤
      d * rk u + T * gap J u + T * r := by
    rw [add_assoc, ← mul_add, add_comm _ r]
    have hr : rk (p.push u) ≤ rk u := by simpa [gap] using p.gap_push u ⊥
    exact add_le_add (mul_le_mul_of_nonneg_left hr hd)
      (mul_le_mul_of_nonneg_left ((p.gap_push K u).trans
        ((gap_triangle _ J _).trans (add_le_add hk le_rfl))) hT)
  refine (add_le_add (EReal.neg_le_neg_iff.mpr (hf.d_le_push q u)) (EReal.coe_le_coe ha)).trans ?_
  rw [EReal.coe_add, ← add_assoc, add_comm (-_)]
  exact (add_le_add h le_rfl).trans (by rw [← EReal.coe_add, sub_add_cancel])

variable [PitchAPI] {K P : GField} {r : Request K P} {s : Press r} {Ω : Type}
    {D : ℝ} {A : Source s Ω D} {l : Panel.Law Ω} {C : Chart A}
    {ν μ : Digits} {W d T k η b : ℝ} {x y : StepProfile K.G}

omit [PitchAPI] in
private lemma support {L : Type} [CompleteLattice L]
    {g : Score L} (hg : g ≤ .constant 1) :
    g ≤ .ind (g.gt 0) := by
  intro t
  rw [Score.ge_ind]
  split
  · exact le_top
  split
  · exact g.ge_le_gt (by order)
  · simpa [*] using hg t

private lemma support_test (h : A.Good l) (hμ : FitsCut D μ)
    (hx : Admit r D x) (hk : 0 < k) (hη : 1 - η ∈ Icc (0:ℝ) 1) (ht : 2*T ≤ η*k) (C : Chart A) :
    ∃ a, A.comp.Rec a ∧ (∀ t, (s.R.gen.map (s.desk.proj K r.anchor D (rest D μ) μ)).push (a.ge t)
        ≤ ((Score.ind (s.ink.mark (rest D μ) x)).scale k).ge t) ∧
      C.stroke μ x (1-η) ≤ (A.ar.gen.map (C.send μ)).push ((A.comp.S a).ge (2*T)) := by
  have hg := h.calibrated hx
  refine ⟨_, A.comp.rec_scale hg k, fun t => ?_, ?_⟩
  · rw [Score.ge_scale _ hk, Score.ge_scale _ hk]
    apply ((h.law.cue_projects hμ.cut x).ge_le _).trans
    rw [← h.law.gt_cue_zero hμ.rest_nonneg]
    exact support (h.law.cue_cuts hμ.rest_nonneg x).range.2 _
  · apply Mor.push_mono
    rw [← (h.cuts hx).gt hη, sub_sub_cancel, A.comp.scale (A.comp.rec_bounded hg),
      Score.ge_scale _ hk]
    exact ((Score.gt_antitone _) ((div_le_iff₀ hk).mpr ht)).trans (Score.gt_le_ge ..)

omit [PitchAPI] in
public lemma Press.Law.mass_at (hs : s.Law) {W : ℝ} {v}
    (hx : (r.phase v).cost x ≤ W) : rk (s.ink.mark W x) = x.mass :=
  (hs.paint.paints v).len (by rwa [hs.phase])

private lemma second (h : A.Good l) (hμ : FitsCut D μ)
    (hy : Admit r D y) (hy' : (r.phase s.star).cost y ≤ rest D μ) :
    let p := s.R.gen.map (s.desk.proj K r.anchor D (rest D μ) μ)
    ∃ v, A.comp.Rec v ∧ v.gt 0 ⊓ p.ker = ⊥ ∧ rk (v.gt 0) = y.mass ∧
      p.push (v.gt 0) = s.ink.mark (rest D μ) y := by
  intro p
  refine ⟨_, h.calibrated hy, ?_⟩
  rw [h.law.gt_cue_zero h.width.le]
  have hm := h.law.mass_at (hy'.trans hμ.rest_le)
  have hp := h.law.paint.project hμ.cut y
  refine ⟨?_, hm, hp⟩
  have hsum : rk (p.push (s.ink.mark D y)) + rk (s.ink.mark D y ⊓ p.ker) =
    rk (s.ink.mark D y) := (len _).sb_push_add ..
  rw [hp, h.law.mass_at hy', hm] at hsum
  exact (eq_of_le_of_rk_ge bot_le (by simpa using (add_eq_left.mp hsum).le)).symm

/-- Funding bound via leakage into a second region. -/
public theorem Chart.Law.fund (hc : C.Law) (h : A.Good l)
    (hν : FitsCut D ν) (hW : rest D ν ≤ W) (hWD : W ≤ D)
    (hx : Admit r D x) (hx' : (r.phase s.star).cost x ≤ W)
    (hy : Admit r D y) (hy' : (r.phase s.star).cost y ≤ W)
    (hk : 0 < k) (hd : 0 ≤ d) (hT : 0 ≤ T) (hη : 1 - η ∈ Icc (0:ℝ) 1)
    (ht : 2*T ≤ η*k)
    (hb : (scorch s.R k (s.ink.mark W x)).pair (.ind (s.ink.mark W y)) +
      (K.d * W - y.mass) * d + T * (x.mass * η) < b) :
    ∃ u, -A.ar.d (C.row ν) u + ↑(d * rk u + T * (rk (u ⊔ C.mark ν x) - rk u)) ≤ ↑b := by
  obtain ⟨μ,hμ,hle,rfl⟩ := hν.interpolate hW hWD
  have hdig := h.law.desk.digits K r.anchor
  obtain ⟨a,ha,ha1,ha2⟩ := hc.head hμ
  rw [← hdig.proj_ker hμ.cut (rest_total ..)] at ha1
  have hkern := Compress.Tag.rank (C := A.comp) ⟨_,ha,ha1,ha2.symm⟩
  obtain ⟨_,hv,hv1,hv2,hv3⟩ := second h hμ hy hy'
  have hf := test_range (F := s.ink.mark (rest D μ) x) hk.le
  have hp := hdig.proj_epic hμ.cut
  have htop : rk (⊤ : Sb (s.R.gen (s.tile (rest D μ)))) = K.d * rest D μ := by
    rw [Sb.rk_eq, Length.sb_top, hdig.len_tile, max_eq_left hμ.rest_nonneg]
  obtain ⟨u,hu⟩ := horizontal_trial (C := A.comp) (B := b - T * (x.mass * η))
    hp (h.tower.flat 0) hkern.symm hf.1 (scorch_range h.law.flat hk.le).bounded
    (h.law.flat.eventually_hn_canopy hp hf.bounded) ⟨_,ha,ha1.le,ha2.le⟩ hT
    (support_test h hμ hx hk hη ht C) hv hv1 hd (by
      rw [hv3, htop, hv2]; exact lt_sub_iff_add_lt.mpr hb)
  rw [← hc.proj_mark hμ hν hle]
  refine pay_push (h.tower.flat 0) hd hT ?_ hu
  have hr := hc.ramp hμ hx s.star hx'
  have he : C.mark μ x = C.stroke μ x 1 := by simp [stroke]
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  rw [he, gap, inf_eq_right.mpr (hr.mono hη h1 hη.2), hr.rk_eq h1, hr.rk_eq hη]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
