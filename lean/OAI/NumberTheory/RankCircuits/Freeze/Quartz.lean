module

public import OAI.NumberTheory.RankCircuits.Freeze.Erosion
public import OAI.NumberTheory.RankCircuits.Freeze.Mine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena St
open scoped Surf

variable {E : Env}
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Reef

variable (R : Reef E V)

def loss (rate : g.R) (u : Wave E) : Loss V :=
  rate • Loss.owe (R.act u) 0

theorem loss_apply {r : g.R} (hr : 0 ≤ r) (u : Wave E) (X) :
    R.loss r u X = r * R.splash X u := by
  rw [loss, Loss.smul_apply, max_eq_left hr, Loss.owe_apply, min_self, splash_eq]

@[legal] theorem legal_loss : Legal R.loss := by unfold loss; legal

theorem act_comm {u v} (hu : Buoy u) (hv : Buoy v) (X) :
    R.act u (R.act v X) = R.act v (R.act u X) := by
  rw [← Obj.Iso.mul_apply, ← R.mul hu hv, mul_comm, R.mul hv hu, Obj.Iso.mul_apply]

theorem loss_act (r : g.R) {u v} (hu : Buoy u) (hv : Buoy v) (X) :
    R.loss r u (R.act v X) = R.loss r u X := by
  simp only [loss, Loss.smul_apply, Loss.owe_apply,R.act_comm hu hv, Obj.Iso.owe]

variable [A.BoxCompact] {a b c d u : Wave E}

theorem splash_envelope (r s : g.R) (ha : Buoy a) (hu : Buoy u) (X) :
    R.splash ((s • R.loss r a).envelope.P X) u ≤ R.splash X u := by
  let L := s • R.loss r a
  have k (Y) : L (R.act u Y) = L Y := by
    simp only [L,Loss.smul_apply,R.loss_act r ha hu]
  rw [splash_eq, splash_eq, ← L.envelope_P_map _ _ _ k]
  exact Envelope.owe ..

theorem calm_envelope (r s : g.R) (ha : Buoy a) {δ : g.R} {X}
    (h : R.Calm X δ) :
    R.Calm ((s • R.loss r a).envelope.P X) δ := by
  rw [calm_iff] at h ⊢
  exact fun x hx nx => (R.splash_envelope r s ha (.salt hx nx) X).trans (h x hx nx)

private theorem prox_bridge (Ju Ja : Loss V) (X) {m k z w C : g.R}
    (hm : 0 < m) (hz : 0 < z) (hw : 0 < w)
    (hmz : m ≤ k*z)
    (h : let F := ((w/z) • Ja).envelope.P X; Ju F ≤ k * Ja F + C) :
    m * ((w/m) • Ju).envelope.D X ≤ k*z * ((w/z) • Ja).envelope.D X + w*C := by
  rw [Loss.envelope_eq ((w/z) • Ja)]
  dsimp only at h
  generalize ((w/z) • Ja).envelope.P X = F at *
  apply (mul_le_mul_of_nonneg_left (((w/m) • Ju).envelope_le X F) hm.le).trans
  simp only [Loss.smul_apply,max_eq_left (div_nonneg hw.le hm.le),
    max_eq_left (div_nonneg hw.le hz.le)]
  rw [mul_add,mul_add,← mul_assoc m,mul_div_cancel₀ _ hm.ne',
      ← mul_assoc (k*z), mul_assoc k, mul_div_cancel₀ _ hz.ne']
  cash

theorem cut_price {r : g.R} (hr : 0 ≤ r)
    (ha : Buoy a) (hb : Buoy b) (hc : Buoy c) (hd : Buoy d) (hu : Buoy u)
    {k : ℕ} (cut : Cut k a b c d u 1)
    {δ X} (h : R.Calm X δ)
    {m z w : g.R} (hm : 0 < m) (hz : 0 < z) (hw : 0 < w) (hmz : m ≤ k*z) :
    m * ((w/m) • R.loss r u).envelope.D X ≤
      k*z * ((w/z) • R.loss r a).envelope.D X +
        w * (2 * (R.loss r b X + Fintype.card (Recto k) *
          (r*δ + (k * R.loss r c X + R.loss r d X)))) := by
  apply prox_bridge _ _ X hm hz hw hmz
  intro F
  simp only [R.loss_apply hr]
  refine (mul_le_mul_of_nonneg_left (R.cut_bound F ha hb hc hd
    (R.calm_envelope _ _ ha h) hu .one cut) hr).trans ?_
  calc
    _ ≤ r * (k * R.splash F a + 2 * (R.splash X b + Fintype.card (Recto k) *
          (δ + (k * R.splash X c + R.splash X d)))) := by
      gcongr
      · exact R.splash_envelope _ _ ha hb _
      · exact R.splash_envelope _ _ ha hc _
      · exact R.splash_envelope _ _ ha hd _
    _ = _ := by ring

def residue (k : ℕ) : ℝ :=
  1 / (Fintype.card (Recto k)*(k+1):ℝ)

theorem residue_pos (k) : 0 < residue k := by unfold residue; positivity

theorem cut_std {r : g.R} (hr : 0 ≤ r)
    (ha : Buoy a) (hb : Buoy b) (hc : Buoy c) (hd : Buoy d) (hu : Buoy u)
    {k : ℕ} (cut : Cut k a b c d u 1)
    {δ X} (h : R.Calm X δ) (hδ : r*δ ≺ 1)
    {m z w : ℝ} (hm : 0 < m) (hz : 0 < z) (hw : 0 < w) (hmz : m ≤ k*z)
    (bu : 5/2 ≤ₐ[2] (g.ofReal (w/m) • R.loss r u).envelope.D X)
    {S : ℝ} (ba : (g.ofReal (w/z) • R.loss r a).envelope.D X ≤ₐ[2] g.ofReal S)
    (bb : R.loss r b X ≤ₐ[2] g.ofReal z)
    (bc : R.loss r c X ≤ₐ[2] g.ofReal (residue k))
    (bd : R.loss r d X ≤ₐ[2] g.ofReal (residue k)) :
    m * (5/2) ≤ k*z*S + w * (2 * (z+1)) := by
  -- cast comparison. shadow_part force approximate via dummy HasSt S
  have e : (Fintype.card (Recto k):ℝ) * (0 + (k * residue k + residue k)) = 1 := by
    unfold residue
    field_simp; simp
  have hk : (k:g.R) ≼ 1 := (HasSt.natCast k).bdd
  shadow_part g.R [HasSt.ofReal g S]
  shadow_part g.R at hm
  shadow_part g.R at hz
  shadow_part g.R at hw
  shadow_part g.R at hmz
  shadow_part g.R at e
  rw [cast_div] at bu ba
  refine (bu.mul_left_nonneg hm.le (by trop)).trans ?_
  refine (AlmostLE.of_le (R.cut_price hr ha hb hc hd hu cut h hm hz hw hmz)).trans ?_
  rw [← e]
  refine (ba.mul_left_nonneg (by positivity) (by trop)).add ?_
  refine AlmostLE.mul_left_nonneg ?_ hw.le (by trop)
  refine AlmostLE.mul_left_nonneg ?_ (by norm_num) (by trop)
  refine bb.add (AlmostLE.mul_left_nonneg ?_ (by positivity) (by trop))
  exact AlmostLE.add (by trop) ((bc.mul_left_nonneg (by positivity) (by trop)).add bd)

end Reef
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
