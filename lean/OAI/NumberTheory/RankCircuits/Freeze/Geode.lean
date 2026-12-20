module

public import OAI.NumberTheory.RankCircuits.Freeze.Mine
public import OAI.NumberTheory.RankCircuits.SPD.Chamber

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth
open Arena St

variable {g : Scale} {A : Arena g} {V : A.Obj}

variable {n : Type} [Fintype n] [DecidableEq n]

def Mirror (Y : Panel n → V.Pt) :=
  ∀ p q, HasSt ((Y p).d (Y q) ^ 2) (p.dsq q)

def BelowPrice (Y : Panel n → V.Pt) (x : n → ℝ) (J : Loss V) :=
  ∀ p, J (Y p) ≤ₐ[2] g.ofReal (p.price x)

/-- Model support. -/
def SupportLine (X Z : V.Pt) (P t : g.R) (J : Loss V) :=
  ∀ F : V.Pt, X.d F ≼ 1 →
    P * (1 + (X.d F ^ 2 + 3*t^2 - Z.d F ^ 2)/(2*t)) ≤ₐ[2] J F

structure Calibrated (Y : Panel n → V.Pt) (x : n → ℝ) (J : Loss V) : Prop where
  matches_price : ∀ p, HasSt (J (Y p)) (p.price x)
  supports (p) {t : ℝ} : 0 < t →
    SupportLine (Y p) (Y (p.flow x t)) (g.ofReal (p.price x)) (g.ofReal t) J

namespace Mine

variable [A.BoxCompact]

def Burst (X : V.Pt) (P : ℝ) (J : Loss V) :=
  5/2 ≤ₐ[2] (g.ofReal (Real.exp 3 / P) • J).envelope.D X

variable {Y : Panel n → V.Pt} {x : n → ℝ} {J : Loss V}

private theorem support_of_burst (m : Mirror Y) (hx : x ≠ 0)
    (u : BelowPrice Y x J) (h : ∀ p, Burst (Y p) (p.price x) J)
    (p) {t : ℝ} (ht : 0 < t) :
    SupportLine (Y p) (Y (p.flow x t)) (g.ofReal (p.price x)) (g.ofReal t) J := by
  have b := h (p.flow x 1)
  unfold Burst at b
  rw [p.price_flow, mul_one, ← div_div, div_self (Real.exp_pos _).ne', one_div,
    cast_inv] at b
  have hz := p.price_pos hx
  shadow_part g.R at hz
  have k := inv_pos.mpr hz
  have uu : ((g.ofReal (p.price x))⁻¹ • J) (Y p) ≤ₐ[2] 1 := by
    rw [Loss.smul_apply,max_eq_left k.le]
    apply ((u p).mul_left_nonneg k.le (by trop)).trans
    exact .of_le (inv_mul_cancel₀ hz.ne').le
  have d (s t) := m (p.flow x s) (p.flow x t)
  simp only [Panel.dsq_flow _ hx, mul_comm (3:ℝ)] at d
  intro F f
  have g' := gradient ht (by simpa using d 0 1) (by simpa using d 0 t) (d t 1) b uu F f
  rw [Loss.smul_apply,max_eq_left k.le] at g'
  shadow_part g.R at ht
  rw [div_eq_mul_inv,mul_comm 3,add_comm (_ ^ 2)]
  refine (((AlmostLE.refl 1).add (g'.mul_right_nonneg ?_ ?_)).mul_left_nonneg hz.le (by trop)).trans ?_
  · positivity
  · trop
  · exact .of_le (le_of_eq (by field_simp; ring))

theorem calibrated_of_burst (m : Mirror Y) (hx : x ≠ 0)
    (u : BelowPrice Y x J) (h : ∀ p, Burst (Y p) (p.price x) J) :
    Calibrated Y x J where
  supports p := support_of_burst m hx u h p
  matches_price p := by
    apply (u p).antisymm
    have d : HasSt ((Y (p.flow x 1)).d (Y p) ^ 2) 3 := by
      have e := m (p.flow x 1) (p.flow x 0)
      rw [p.dsq_flow hx] at e
      simpa using e
    have e := support_of_burst m hx u h p (t := 1) zero_lt_one (Y p) (by simp; trop)
    rw [Pt.d_self,cast_one] at e
    refine AlmostLE.trans ?_ e
    have b : 1 ≤ₐ[2] 1 + (0^2 + 3*1^2 - (Y (p.flow x 1)).d (Y p) ^ 2)/(2*1) := by
      norm_num; trop only [(d.eq (.ofNat _)).mp rfl]
    have hz := p.price_nonneg x
    shadow_part g.R at hz
    simpa using b.mul_left_nonneg hz (by trop)

omit [A.BoxCompact] in
theorem near_chord (m : Mirror Y) (p q) {t : ℝ} (i : 0 ≤ t) (j : t ≤ 1) :
    (Y (p.chord q t)).d ((Y p).seg (Y q) (g.ofReal t)) ≺ 1 := by
  apply near_seg i j (m p q)
  · simpa [Panel.dsq_chord_right] using m p (p.chord q t)
  · have h := m q (p.chord q t)
    rw [p.chord_comm, Panel.dsq_chord_right, Panel.dsq_comm, ← p.chord_comm] at h
    exact h

omit [A.BoxCompact] in
private theorem envelope_horo (m : Mirror Y) (L : Envelope V) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ p, L.D (Y p) ≤ₐ[2] g.ofReal a * g.ofReal (p.price x))
    {p q} (k : p.price x ≤ q.price x) :
    L.D (Y p) ≤ₐ[2] L.D (Y q) := by
  have b (p) : HasSt (L.D (Y p)) (sts (L.D (Y p))) := has_sts (by trop [h p])
  refine ((b p).le (b q)).mp (Panel.horo_le (f := fun p => sts (L.D (Y p))) ?_ ?_ k)
  · rintro p q t ⟨i,j⟩
    shadow_part g.R [b p,b q,b (p.chord q t)]
    refine (D_close L (near_chord m p q i j) (b _).bdd).le.trans ?_
    shadow_part g.R at i
    shadow_part g.R at j
    exact .of_le (L.D.convex _ _ i j)
  · intro R
    refine ⟨a*R, fun p hp => le_trans ?_ (mul_le_mul_of_nonneg_left hp ha)⟩
    shadow_part g.R [b p]
    exact h p

omit [DecidableEq n] in
theorem envelope_price (u : BelowPrice Y x J) {a : ℝ} (ha : 0 ≤ a) (p) :
    (g.ofReal a • J).envelope.D (Y p) ≤ₐ[2] g.ofReal a * g.ofReal (p.price x) := by
  refine (AlmostLE.of_le (Loss.envelope_le_self ..)).trans ?_
  shadow_part g.R at ha
  rw [Loss.smul_apply,max_eq_left ha]
  exact (u p).mul_left_nonneg ha (by trop)

theorem horo (m : Mirror Y) (u : BelowPrice Y x J)
    {a : ℝ} (ha : 0 ≤ a) {p q} (k : p.price x ≤ q.price x) :
    (g.ofReal a • J).envelope.D (Y p) ≤ₐ[2] (g.ofReal a • J).envelope.D (Y q) :=
  envelope_horo m _ ha (envelope_price u ha) k

end Mine
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
