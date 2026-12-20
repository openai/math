module
public import OAI.NumberTheory.RankCircuits.Cipher.Gears

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Bourse
open NSA Growth ScaleSeq Igneous Square Harp Leaf Hearth Ramp Tunnel Arena.Pt
open scoped Rack
open Cipher

variable {A : Arena topS} {V : A.Obj}

def risk (w : ℝˢ) (X Y Z : V.Pt) : topS.R :=
  Y.d X ^ 2 + topS.res w * Z.d X ^ 2 + Y.d Z ^ 2

@[legal] theorem legal_risk (w : ℝˢ) : Legal (risk (V:=V) w) := by unfold risk; legal

/-- Dual pairing slope for a ray R. -/
def edge (R X Y : V.Pt) (a : topS.R) :=
  2 * (X.pair R - Y.pair R) - a * R.norm ^ 2

private theorem one_edge (R X Y : V.Pt) {a b : topS.R} (pa : 0 ≤ a) (pb : 0 ≤ b) :
    (Y + a • R).d (X + b • R)^2 ≤ Y.d X ^ 2 - (a-b)*edge R X Y (a-b) := by
  apply (d_add_sq ..).trans
  rw [d_sq (a • R)]
  simp only [norm_smul,smul_pair,pair_smul,pair_self,max_eq_left pa,max_eq_left pb,edge]
  exact le_of_eq (by ring)

private theorem risk_down (R X Y Z : V.Pt) {w : ℝˢ} (pw : 0 ≤ topS.res w)
    {m n : topS.R} (pm : 0 ≤ m) (pn : 0 ≤ n) :
    risk w X (Y + m • R) (Z + n • R) ≤ risk w X Y Z -
      ((2*m-n) * edge R X Y m + ((topS.res w+1)*n - m) * edge R X Z n) := by
  have u := one_edge R X Y pm le_rfl
  have v := one_edge R X Z pn le_rfl
  simp at u v
  refine (add_le_add (add_le_add u (mul_le_mul_of_nonneg_left v pw))
    (one_edge R Z Y pm pn)).trans ?_
  unfold edge risk
  exact le_of_eq (by ring)

/-- Masked single row bound in normalized units. -/
def Low (R X Y : V.Pt) (a h : ℝˢ) : Prop :=
  0 < a → a*h ≤ₐ[Q 499] (X.pair R).val - (Y.pair R).val

private theorem recover {R X Y : V.Pt} {a h m d : ℝˢ}
    (norm : R.norm.val^2 =ₐ[Q 499] h) (low : Low R X Y a h)
    (mm : m ≼ₐ[Q 499] 1) (md : d ≼ₐ[Q 499] 1)
    (pd : 0 ≤ d) (opt : 0 < d → m = a ∧ 0 < a) :
    d * m * h ≤ₐ[Q 499] (topS.res d * edge R X Y (topS.res m)).val := by
  rcases pd.eq_or_lt with e|p
  · subst d; simp; rtrop
  obtain ⟨rfl,t⟩ := opt p
  rw [mul_assoc]
  xrtrop [low t] unfold [edge]

@[internal] def spike (a b : ℝˢ) := max a (b/2)

@[internal] def rise (a b : ℝˢ) := min (min a b) |a-b|

@[internal] def reward (w a b : ℝˢ) :=
  a^2 + w*b^2 + rise a b ^ 2

variable {a b w : ℝˢ}

private theorem growth (pa : 0 ≤ a) (pb : 0 ≤ b) (pw : 0 ≤ w) :
    reward w a b ≤
      (2*spike a b - spike b a) * spike a b +
      ((w+1)*spike b a - spike a b) * spike b a := by
  let m := spike a b
  let n := spike b a
  have r : |rise a b| ≤ |m-n| := by xtrop unfold [m,n,rise,spike]
  have i : a ≤ m := le_max_left ..
  have j : b ≤ n := le_max_left ..
  apply le_trans (b := m^2 + w*n^2 + (m-n)^2)
  · xtrop unfold [reward]
  · unfold m n; exact le_of_eq (by ring)

def bet (R : V.Pt) (a b : ℝˢ) := topS.res (spike a b) • R

theorem step {R X Y Z : V.Pt} {h : ℝˢ}
    (pos : 0 ≤ h) (norm : R.norm.val^2 =ₐ[Q 499] h)
    (y : Low R X Y a h) (z : Low R X Z b h)
    (ha : 0 ≤ a ∧ a ≤ gain) (hb : 0 ≤ b ∧ b ≤ gain)
    (weight : w = 1 ∨ w = 0 ∧ a ≤ b) :
    (risk w X (Y + bet R a b) (Z + bet R b a)).val ≤ₐ[Q 499]
      (risk w X Y Z).val - reward w a b * h := by
  let m := spike a b
  let n := spike b a
  let d := 2*m - n
  let e := (w+1)*n - m
  have u : 0 ≤ m ∧ m ≼ₐ[Q 499] 1 ∧ 0 ≤ n ∧ n ≼ₐ[Q 499] 1 := by
    xtrop only [ha,hb] unfold [m,n,spike]
  have c : reward w a b * h ≤ d * m * h + e * n * h := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (growth ha.1 hb.1 (by trop)) pos
  have k := risk_down R X Y Z (w:=w) (m:=topS.res m) (n:=topS.res n)
    (by rtrop only [weight]) (by rtrop only [u]) (by rtrop only [u])
  rw [show 2 * (topS.res m) - topS.res n = topS.res d
        by xrtrop only [u] unfold [d],
      show (topS.res w + 1) * topS.res n - topS.res m = topS.res e
        by xrtrop only [u,weight] unfold [e]] at k
  have dspec : d ≼ₐ[Q 499] 1 ∧ 0 ≤ d ∧ (0 < d → m = a ∧ 0 < a) := by
    xtrop only [ha,hb] unfold [d,m,n,spike]
  have espec : e ≼ₐ[Q 499] 1 ∧ 0 ≤ e ∧ (0 < e → n = b ∧ 0 < b) := by
    xtrop only [ha,hb,weight] unfold [e,m,n,spike]
  have y' := recover norm y u.2.1 dspec.1 dspec.2.1 dspec.2.2
  have z' := recover norm z u.2.2.2 espec.1 espec.2.1 espec.2.2
  change (risk w X (Y + bet R a b) (Z + bet R b a)) ≤ _ at k
  rtrop only [k,y',z',c]

end Bourse
end OAI.NumberTheory.RankCircuits
