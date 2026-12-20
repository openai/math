module
public import OAI.NumberTheory.RankCircuits.Hearth.Fuel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Igneous

namespace Raw.Fuel
variable {k : Rack}

def Swing (C T : ℝ) (f g : Raw.Fuel k) :=
  f.OK C ∧ g.OK C ∧
  match f,g with
  | .one r t,.one r' t' =>
      r = r' ∧ |t - t'| ≤ 4*T
  | .pair r t s u,.pair r' t' s' u' =>
      r = r' ∧ s = s' ∧ |t - t'| ≤ 4*T ∧ |u - u'| ≤ 4*T
  | _,_ => False

def sigma : Raw.Fuel k → Raw.Fuel k → ℝ
  | .one _ t,.one _ t' => |t-t'|
  | .pair _ t _ u,.pair _ t' _ u' => Real.sqrt ((t-t')^2 + (u-u')^2)
  | _,_ => 0

end Raw.Fuel

namespace Fuel

variable (f g : Fuel)

@[internal] def Swing : Prop :=
  ★[c:=clockCap,a:=T](f.Swing c a g)

@[internal] def sigma : ℝˢ := ★(f.sigma g)

theorem sigma_one (r t t') :
    (one r t).sigma (.one r t') = |t-t'| := by standardize; rfl

theorem sigma_pair (r t t' s u u') :
    (pair r t s u).sigma (.pair r t' s u') = hsqrt ((t-t')^2 + (u-u')^2) := by
  standardize; rfl

theorem sigma_symm : f.sigma g = g.sigma f := by
  standardize
  cases f <;> cases g <;> simp [Raw.Fuel.sigma, abs_sub_comm, sub_sq_comm]

@[simp] theorem sigma_self : f.sigma f = 0 := by standardize; cases f <;> simp [Raw.Fuel.sigma]

theorem sigma_nonneg : 0 ≤ f.sigma g := by
  standardize
  cases f <;> cases g <;> simp only [Raw.Fuel.sigma] <;> positivity

theorem swing_one (r t t') :
    (one r t).Swing (.one r t') ↔
      (one r t).OK ∧ (one r t').OK ∧ |t-t'| ≤ 4*T := by
  standardize; simp [Raw.Fuel.Swing]

theorem swing_pair (r t t' s u u') :
    (pair r t s u).Swing (.pair r t' s u') ↔
      (pair r t s u).OK ∧ (pair r t' s u').OK ∧ |t-t'| ≤ 4*T ∧ |u-u'| ≤ 4*T := by
  standardize; simp [Raw.Fuel.Swing]

variable {f g}

theorem Swing.left (h : f.Swing g) : f.OK := by standardize with h; exact h.1
theorem Swing.right (h : f.Swing g) : g.OK := by standardize with h; exact h.2.1

theorem swing_cases {motive : (f g : Fuel) → f.Swing g → Prop}
    (f g : Fuel) (h : f.Swing g)
    (one : ∀ r t t' h', motive (.one r t) (.one r t') h')
    (pair : ∀ r t t' s u u' h', motive (.pair r t s u) (.pair r t' s u') h') :
    motive f g h := by
  have : (∃ r t t', f = .one r t ∧ g = .one r t') ∨
         (∃ r t t' s u u', f = .pair r t s u ∧ g = .pair r t' s u') := by
    standardize with h
    cases f <;> cases g <;> simp [Raw.Fuel.Swing] at h
    · left; obtain ⟨_,_,rfl,_⟩ := h; exact ⟨_,_,_,rfl,rfl⟩
    right; obtain ⟨_,_,rfl,rfl,_⟩ := h; exact ⟨_,_,_,_,_,_,rfl,rfl⟩
  rcases this with ⟨_,_,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,rfl,rfl⟩
  · exact one ..
  exact pair ..

theorem Swing.symm (h : f.Swing g) : g.Swing f := by
  induction f,g,h using swing_cases with
  | one r t t' h =>
    rw [swing_one] at h ⊢
    rw [abs_sub_comm]
    exact ⟨h.2.1,h.1,h.2.2⟩
  | pair r t t' s u u' h =>
    rw [swing_pair] at h ⊢
    rw [abs_sub_comm t',abs_sub_comm u']
    exact ⟨h.2.1,h.1,h.2.2⟩

theorem Swing.uses (h : f.Swing g) (r) : f.Uses r ↔ g.Uses r := by
  induction f,g,h using swing_cases <;> simp

theorem OK.swing (h : f.OK) : f.Swing f := by
  cases f using Fuel.cases
  · exact (swing_one ..).mpr ⟨h,h,by trop⟩
  exact (swing_pair ..).mpr ⟨h,h,by trop,by trop⟩

theorem Swing.sigma_bound (h : f.Swing g) : f.sigma g ≤ 10*T := by
  induction f,g,h using swing_cases with
  | one r t t' h => rw [swing_one] at h; rw [sigma_one]; trop
  | pair r t t' s u u' h =>
    rw [swing_pair] at h; rw [sigma_pair]
    have a := h.2.2
    have p : 0 < T := by trop
    standardize with a p
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by
      norm_num at a ⊢
      nlinarith [sq_le_sq.mpr (a.1.trans (le_abs_self _)),
        sq_le_sq.mpr (a.2.trans (le_abs_self _))]⟩

end Fuel
end OAI.NumberTheory.RankCircuits.Hearth
