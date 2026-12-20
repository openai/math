module
public import OAI.NumberTheory.RankCircuits.Lens.Tiles

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

namespace Slot

/-- Normalized length in the lens, bracketed by local ranks.
Expected w is roughly local rank divided by frequency. -/
@[trop_unfold] def ShareBracket (s : Slot) (g : Scale)
    (minus plus q w : ℝˢ) : Prop :=
  0 ≤ q ∧
  (1-q)*minus ≤ₐ[g.v] s.b*w ∧
  s.a*w ≤ₐ[g.v] (1+q)*plus

/-- Conditions for a tight share estimate. Neither frequency nor its
inverse need be moderate at precision g. -/
structure TightShare (s : Slot) (g : Scale) (minus plus : ℝˢ) : Prop where
  ell : g.Mod s.ell⁻¹
  mu : g.Mod s.mu⁻¹
  close : minus =ₐ[g.v] plus
  size : plus ≼ s.mu

variable {s : Slot} {g : Scale} {m p q w : ℝˢ}

theorem TightShare.cost (t : s.TightShare g m p) (b : s.ShareBracket g m p q w) :
    w ≼ s.nu * (1+q) := by
  rcases t with ⟨_,_,_,_⟩
  trop [s.b_le,s.nu_bounds]


theorem TightShare.at_left (t : s.TightShare g m p) (b : s.ShareBracket g m p q w) :
    s.a*w - p ≼ s.mu * (s.ell+q) := by
  have := t.cost b
  rcases t with ⟨_,_,_,_⟩
  trop +ring [s.b_le,s.nu_bounds,s.rel_width,(s.b-s.a)*w,q*p,q*m]

theorem TightShare.compare (t : s.TightShare g m p) (b : s.ShareBracket g m p q w)
    {w' : ℝˢ} (b' : s.ShareBracket g m p 0 w') :
    w - w' ≼ s.nu * (s.ell+q) := by
  trop +ring [t.at_left b,t.at_left b',s.b_le,s.nu_bounds,s.a*(w-w')]

/-- Convert an ordinary length target into a horizontal share witness. -/
theorem ShareBracket.from_rank {r : ℝˢ} (nr : 0 ≤ r) (l : m ≤ r) (u : r ≤ p) :
    s.ShareBracket g m p 0 (s.nu * (r / s.mu)) := by
  have ratios : s.a*s.nu ≤ s.mu ∧ s.mu ≤ s.b*s.nu := by
    rw [← nuOn_full,← muOn_full]
    exact s.full.ratio
  have : m ≤ s.b * (s.nu * (r/s.mu)) ∧ s.a * (s.nu * (r/s.mu)) ≤ p := by
    constructor <;> cash [s.mu_pos]
  rw [ShareBracket,sub_zero,add_zero,one_mul,one_mul]
  trop


theorem TightShare.estimate (t : s.TightShare g m p) {K z D : ℝˢ}
    (b : s.ShareBracket g m p q (z/K))
    (hk : 0 < K) (defD : D = K*s.nu) {r : ℝˢ}
    (hr : s.ShareBracket g m p 0 (s.nu * r)) :
    z - D*r ≼ D * (s.ell+q) := by
  rw [defD,show z - K*s.nu*r = K*(z/K - s.nu*r) by cash]
  trop [t.compare b hr]

end Slot
end OAI.NumberTheory.RankCircuits.Square
