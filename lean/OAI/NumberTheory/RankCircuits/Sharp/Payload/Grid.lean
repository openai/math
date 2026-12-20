module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Parameters

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


namespace Stage

variable [NumberField K] (s : Stage K)

/-- Fine mesh (prefix always uses this). -/
def dust := exp (-2*s.g)

lemma dust_pos : 0 < s.dust := exp_pos _
lemma dust_small : s.dust ≤ 1/1000 := by
  have h : 1000 * exp (-2*s.g) ≤ 1 := soak_one (by linarith [s.huge])
  unfold dust; linarith

/-- Token mesh. -/
def mesh := if s.soft then s.dust else 1/1000

lemma mesh_ge : s.dust ≤ s.mesh := by
  unfold mesh
  split
  · exact le_rfl
  · exact s.dust_small

lemma mesh_le : s.mesh ≤ 1/1000 := by
  unfold mesh
  split
  · exact s.dust_small
  · exact le_rfl

lemma mesh_pos : 0 < s.mesh := s.dust_pos.trans_le s.mesh_ge

/-- A grid spot and its staffing radius (in log mass). -/
structure Spot where
  x : ℝ
  lo : -log s.A ≤ x
  hi : x ≤ log s.A
  r : ℝ
  ge : s.dust ≤ r
  le : r ≤ s.mesh

def central : s.Spot :=
  ⟨0, neg_nonpos.mpr (log_nonneg s.hA), log_nonneg s.hA, s.dust, le_rfl, s.mesh_ge⟩

def samples := ⌊2*log s.A / s.mesh⌋₊ + 1

lemma sample_bound : (⌊2*log s.A / s.mesh⌋₊ : ℝ) ≤ 2*log s.A / s.mesh :=
  Nat.floor_le (div_nonneg (by linarith [log_nonneg s.hA]) s.mesh_pos.le)

def sample (i : Fin s.samples) : s.Spot where
  x := -log s.A + i.val * s.mesh
  lo := le_add_of_nonneg_right (mul_nonneg (by positivity) s.mesh_pos.le)
  hi := by
    have h : (i.val : ℝ) ≤ 2*log s.A / s.mesh := by
      apply le_trans _ s.sample_bound
      exact_mod_cast Nat.le_of_lt_succ i.isLt
    rw [le_div_iff₀ s.mesh_pos] at h
    linarith
  r := s.mesh
  ge := s.mesh_ge
  le := le_rfl

lemma cover {u : ℝ} (h : 1/s.A ≤ u) (h' : u ≤ s.A) :
    ∃ i, |log u - (s.sample i).x| ≤ (s.sample i).r := by
  rw [one_div] at h
  have pos := inv_pos.mpr s.A0
  have hlu := log_le_log pos h
  rw [log_inv] at hlu
  let y := (log u + log s.A) / s.mesh
  have hi : ⌊y⌋₊ < s.samples := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith [log_le_log (pos.trans_le h) h']) s.mesh_pos.le
  have hlo := (le_div_iff₀ s.mesh_pos).mp
    (Nat.floor_le (show 0 ≤ y from div_nonneg (by linarith) s.mesh_pos.le))
  have hup := (div_lt_iff₀ s.mesh_pos).mp (Nat.lt_floor_add_one y)
  refine ⟨⟨_, hi⟩, ?_⟩
  rw [abs_le]
  dsimp [sample]
  constructor <;> linarith [s.mesh_pos]

lemma samples_count : s.samples * s.mesh ≤ 3*s.A := by
  unfold samples
  push_cast
  have h := (le_div_iff₀ s.mesh_pos).mp s.sample_bound
  linarith [log_le_sub_one_of_pos s.A0, s.mesh_le, s.hA]

lemma samples_all : (s.samples : ℝ) ≤ exp (3*s.g) := by
  rw [← mul_le_mul_iff_left₀ s.dust_pos]
  have h := (mul_le_mul_of_nonneg_left s.mesh_ge (Nat.cast_nonneg s.samples)).trans s.samples_count
  apply h.trans
  rw [dust, ← exp_add]
  linarith [add_one_le_exp (3*s.g + -2*s.g), s.hg, s.largeC, s.hA]

lemma samples_hard (h : s.soft = false) : (s.samples : ℝ) ≤ 3000*s.A := by
  have := s.samples_count
  rw [show s.mesh = 1/1000 by simp [mesh,h]] at this
  linarith

/-- Uniform frequency floor. -/
def floor := s.a / (4*s.A)

lemma floor_pos : 0 < s.floor := div_pos s.a0 (by linarith [s.A0])

lemma floor_ge : s.a / s.C ≤ s.floor :=
  div_le_div_of_nonneg_left s.a0.le (by linarith [s.A0]) (by linarith [s.largeC,s.A0])

namespace Spot

variable {s} (p : s.Spot) (b : Band)

lemma pos : 0 < p.r := s.dust_pos.trans_le p.ge
lemma tiny : p.r ≤ 1/1000 := p.le.trans s.mesh_le

def band : Band where
  a := exp (p.x - 2*p.r) * b.a
  b := exp (p.x + 2*p.r) * b.b
  pos := mul_pos (exp_pos _) b.pos
  lt := mul_lt_mul'' (exp_lt_exp.mpr (by linarith [p.pos])) b.lt (exp_pos _).le b.pos.le

lemma width : (p.band b).ell = b.ell + 4*p.r := by
  rw [Band.ell_eq, Band.ell_eq]
  simp only [band]
  rw [log_mul (exp_pos _).ne' b.pos'.ne', log_mul (exp_pos _).ne' b.pos.ne', log_exp, log_exp]
  ring

variable {b}

lemma lower (hb : Fit s.a b) : s.floor ≤ (p.band b).a := by
  have hl : exp (-(2*p.r)) ≥ 1/2 := by
    linarith [add_one_le_exp (-(2*p.r)), p.tiny]
  have hx : (s.A)⁻¹ ≤ exp p.x := by
    simpa [exp_neg, exp_log s.A0] using exp_le_exp.mpr p.lo
  have ha := s.a0
  have hA := s.A0
  calc
    s.floor = (s.A⁻¹ * (1/2)) * (s.a/2) := by unfold floor; field_simp; ring
    _ ≤ exp p.x * exp (-(2*p.r)) * b.a := by
      gcongr
      exact hb.lower
    _ = _ := by rw [← exp_add]; rfl

lemma upper (hb : Fit s.a b) : (p.band b).a ≤ s.C*s.a := by
  have hx : exp (p.x - 2*p.r) ≤ s.A :=
    (le_log_iff_exp_le s.A0).mp (by linarith [p.pos,p.hi])
  calc
    _ ≤ s.A * (2*s.a) :=
      mul_le_mul hx (b.lt.le.trans hb.upper) b.pos.le s.A0.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [s.largeC,s.A0]) s.a0.le

lemma expansion : exp (4*p.r) ≤ 1 + 8*p.r := by
  have h := add_one_le_exp (-(4*p.r))
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
  apply le_of_mul_le_mul_left _ (show 0 < -(4*p.r)+1 by linarith [p.tiny])
  nlinarith [p.tiny, p.pos]

lemma ratio (hb : Fit s.a b) : (p.band b).b ≤ 2 * (p.band b).a := by
  calc
    _ = exp (4*p.r) * (exp (p.x - 2*p.r) * b.b) := by
      rw [← mul_assoc, ← exp_add, show 4*p.r + (p.x - 2*p.r) = p.x + 2*p.r by ring]; rfl
    _ ≤ (20/17) * (exp (p.x - 2*p.r) * ((17/10)*b.a)) := by
      have := b.pos'
      gcongr
      · linarith [p.expansion,p.tiny]
      · exact hb.ratio
    _ = _ := by simp only [band]; ring

lemma gap (hb : Fit s.a b) : s.dust * s.floor ≤ (p.band b).b - (p.band b).a := by
  rw [le_sub_iff_add_le]
  calc
    _ ≤ exp (4*p.r) * (p.band b).a := by
      have h : s.dust ≤ exp (4*p.r) - 1 := by linarith [p.ge,p.pos, add_one_le_exp (4*p.r)]
      have := mul_le_mul h (p.lower hb) s.floor_pos.le (s.dust_pos.le.trans h)
      linarith
    _ ≤ _ := by
      simp only [band]
      rw [← mul_assoc, ← exp_add, show 4*p.r + (p.x - 2*p.r) = p.x + 2*p.r by ring]
      exact mul_le_mul_of_nonneg_left b.lt.le (exp_pos _).le

lemma mass (hb : Fit s.a b) (y : ℝ)
    (hl : p.x - 2*p.r < y) (hu : y < p.x + 2*p.r) :
    exp y * (s.a * (p.band b).mu) ≤ s.a * b.mu + 24*p.r := by
  let lo := s.a * b.a⁻¹
  let hi := s.a * b.b⁻¹
  have l0 : 0 < lo := mul_pos s.a0 (inv_pos.mpr b.pos)
  have h0 : 0 < hi := mul_pos s.a0 (inv_pos.mpr b.pos')
  have l2 : lo ≤ 2 := by
    rw [show lo = s.a / b.a from (div_eq_mul_inv ..).symm, div_le_iff₀ b.pos]
    linarith [hb.lower]
  have h2 : hi ≤ 2 := by
    rw [show hi = s.a / b.b from (div_eq_mul_inv ..).symm, div_le_iff₀ b.pos']
    linarith [hb.lower, b.lt]
  calc
    _ = exp (y-(p.x-2*p.r))*lo - exp (y-(p.x+2*p.r))*hi := by
      simp only [Band.mu, band, mul_inv_rev, lo, hi]
      rw [exp_sub y, exp_sub y]; ring
    _ ≤ (1 + 8*p.r)*lo - (1 - 4*p.r)*hi := by
      gcongr
      · exact le_trans (exp_le_exp.mpr (by linarith)) p.expansion
      · linarith [add_one_le_exp (y-(p.x+2*p.r))]
    _ ≤ _ := by
      rw [Band.mu, mul_sub s.a]
      change _ ≤ lo-hi+_
      linarith [mul_le_mul_of_nonneg_left l2 p.pos.le,
        mul_le_mul_of_nonneg_left h2 p.pos.le]

lemma supplies (hb : Fit s.a b) (u) (hu : |log u - p.x| ≤ p.r) :
    Supplies s.soft s.a s.g b u (p.band b) := by
  intro w hw he
  rw [abs_le] at hu he
  have h : exp (-4*s.g) < p.r :=
    lt_of_lt_of_le (exp_lt_exp.mpr (by linarith [s.g0])) p.ge
  have hl : p.x - 2*p.r < log w := by linarith
  have hr : log w < p.x + 2*p.r := by linarith
  constructor
  · rw [Band.Inside, b.a_scale hw, b.b_scale hw]
    rw [← exp_log hw]
    exact ⟨mul_lt_mul_of_pos_right (exp_lt_exp.mpr hl) b.pos,
      mul_lt_mul_of_pos_right (exp_lt_exp.mpr hr) b.pos'⟩
  intro hs
  rw [← exp_log hw]
  apply (p.mass hb _ hl hr).trans
  have hrd : p.r = s.dust :=
    le_antisymm (by simpa [mesh,hs] using p.le) p.ge
  rw [hrd]
  exact add_le_add le_rfl (soak (by linarith [s.huge]))

end Spot

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
