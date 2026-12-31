module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Restring
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Windows
import OAI.NumberTheory.Langlands.Score.JoinedScore
import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Entropy side at an affordable budget

Also generic version of Clean transfer phrased with pair join preservation
at the end of the two ramps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber

open Real Set

section

variable {L L' : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice L'] [Ranked L'] [CutOK L']
  {X Y : Type}
  [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [RankCC X] [BT.Flat X] {o : X}
  [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y] [RankCC Y] [BT.Flat Y] {o' : Y}
  {R : Prism L o} {S : Prism L' o'} {χ : Chord R S}
  {p q : ℝ → L} {p' q' : ℝ → L'} {m n : ℝ}

lemma Bridges.clean_of_join (hp : Bridges χ p p' m) (hq : Bridges χ q q' n)
    (h : Clean R (p 1) (q 1)) (hj : rk (p' 1 ⊔ q' 1) = rk (p 1 ⊔ q 1)) :
    Clean S (p' 1) (q' 1) := by
  apply hp.clean hq h
  have e : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hh : rk (p' 1 ⊓ q' 1) = rk (p 1 ⊓ q 1) := by
    apply add_left_cancel (a := rk (p' 1 ⊔ q' 1))
    rw [rk_sup_add_rk_inf, hj, rk_sup_add_rk_inf, hp.ramp.rk_eq e, hq.ramp.rk_eq e,
      hp.ramp'.rk_eq e, hq.ramp'.rk_eq e]
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [hh, h.direct]
  simp

end

section

variable {G : Type} [Finite G] {P : PhaseData G} (hp : P.Valid)
  {B : ℝ} {x : StepProfile G}

include hp

private lemma fold_le (hx : Fits P B x) (s r) : P.fold x s r ≤ B := by
  obtain ⟨l, b, z, v, hb, he⟩ := hx
  refine (P.fold_mono hp.L_pos he s r).trans (le_trans ?_ hb)
  apply (P.raw z).fold_le_of_short hp.L_pos P.step (z.lump_support P.row v.interval)
  intro s' r'
  rcases v.flat s' r' with e|e
  · rw [e]; exact v.nonneg
  · exact e.le

lemma Fits.bound (hx : Fits P B x) (s g) : x s g ≤ B :=
  (P.le_fold hp.L_pos x s g).trans (fold_le hp hx ..)

variable [Nonempty G]

lemma Fits.cost_le (hx : Fits P B x) : P.cost x ≤ B * (P.L / P.e) := by
  have e : (0 : ℝ) < P.e := Nat.cast_pos.mpr hp.e_pos
  rw [show B * (P.L / P.e) = (B / P.e) * P.L by ring]
  apply hp.cost_le
  intro r
  rw [mul_div_cancel₀ _ e.ne']
  exact P.peak_le x (fold_le hp hx · r)

lemma cost_full (hx : P.Full B x) : P.cost x = B * (P.L / P.e) := by
  cases nonempty_fintype P.Row
  have e : (0 : ℝ) < P.e := Nat.cast_pos.mpr hp.e_pos
  have h r : P.peak x r = B := by
    obtain ⟨s, hs⟩ := P.exists_eq_peak hp.L_pos x r
    exact hs.symm.trans (hx s r)
  rw [PhaseData.cost, div_eq_iff (Nat.cast_pos.mpr Nat.card_pos).ne', hp.card, Nat.cast_mul]
  simp only [tsum_fintype, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  field_simp

lemma mass_full (hx : P.Full B x) : x.mass = Nat.card G * (B * (P.L / P.e)) := by
  rw [← cost_full hp hx]
  exact (P.mass_eq_iff hp.L_pos x).mpr (fun s t r => (hx s r).trans (hx t r).symm)

end

variable {K P : GField} {r : Request K P} {s : Press r} {v : FinPlace P} {B D : ℝ}

lemma awning (h : s.Law) (hw : B * ((r.phase v).L / (r.phase v).e) ≤ D) :
    (s.imprint D v).Good (r.phase v) B := by
  have bound {x} (hx : Fits (r.phase v) B x) := (hx.cost_le (r.label_valid v)).trans hw
  exact {
    valid := r.label_valid v
    size := fun hx => h.rk_mark (bound hx)
    join := fun _ => h.paint.join _ _ _
    apart := fun hx ha => h.clean_apart (bound hx) ha _
    match_lamp := fun hk hb => h.cluster_needle hk
      (bound (fits hk.left hb)) (bound (fits hk.right hb))
    exists_lub := Score.exists_joined
  }

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber
