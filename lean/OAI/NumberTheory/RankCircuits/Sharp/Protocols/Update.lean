module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Tune

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

/-- Widths above w admit a deficit floor. -/
def Safe (P : Setup F S) (ι : K →+* F) (m : ℕ) (ε w : ℝ) :=
  ∀ w' ≥ w, ∀ t : Wing, t.m = m → ∀ h ∈ t.lot P ι w', -ε ≤ h.d

open Filter Analytic

theorem safe (P : Setup F S) [IsGalois ℚ K] [Destruction P]
    (ι : K →+* F) (m : ℕ) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ w in atTop, Safe P ι m ε w := by
  obtain ⟨w,h⟩ := eventually_atTop.mp (Wing.floor P ι m p)
  filter_upwards [eventually_ge_atTop w] with z b v c t e l s
  obtain ⟨x,f,rfl⟩ := s
  exact h _ (b.trans c) t e x f

namespace Plan

variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] {ι : K →+* F}
variable {p : Plan K} {u A extra w : ℝ} (t : p.Tune u A)
variable (floor : Safe P ι p.t.m p.eps w)
include t floor

theorem hard (r : p.Ready P ι extra) (hmode : p.soft = false)
    (v : p.v ∈ Set.Icc (w+p.g) (w+p.g+1))
    (h) (hh : h ∈ p.t.lot P ι w) :
    ∃ w', w ≤ w' ∧ ∃ h' ∈ p.t.lot P ι w', h'.d ≤ exp (-u) ∧
      h'.x ≤ h.x + (A*u^4) * (max 0 h.d + exp (-u) + (p.t.L:ℝ)⁻¹) + extra := by
  let w' := p.outer + p.t.L * p.eps
  have o : p.outer = p.v + p.t.L * p.eps := by rw [outer,ite_eq_right (by simp [hmode])]
  have fit : exp w + exp p.outer ≤ exp w' := by
    rw [add_comm]
    exact p.shift (by cash only [v.1,o])
  have le : w ≤ w' := by cash only [v.1,o]
  have d : (w'-p.v)/p.t.L = 2*p.eps := by
    have : w' - p.v = p.t.L * (2*p.eps) := by cash only [o]
    rw [this,mul_div_cancel_left₀ _ (by lcash only)]
  obtain ⟨Δ,nn,k,m,x,e,b,_⟩ := advance r fit h hh
  have i : (p.v-w)/p.t.L ≤ 3*u/p.t.L :=
    div_le_div_of_nonneg_right (by cash only [v.2,t.bounds]) (by positivity)
  have cap : Δ ≤ h.d + 3*p.eps + 3*u/p.t.L := by
    cash -zeta only [e,i,d,floor _ le _ rfl k m]
  exact ⟨w',le,k,m,by cash -zeta only [b,d,t.tiny],
    by cash only [x,t.hard_fee hmode nn cap]⟩

theorem soft_step (r : p.Ready P ι 0) (hmode : p.soft = true)
    (v : p.v ∈ Set.Icc (w - p.t.L * (8*p.C*u)) (w - p.t.L * (8*p.C*u) + 1))
    {W price : ℝ} (q : p.t.q ≤ 2*price)
    (width : W ≤ p.v - p.g)
    (big : 4 * HR.rad K / exp (p.v - p.g) ≤ p.eps)
    (h) (hh : h ∈ p.t.lot P ι w) :
    ∃ w', W ≤ w' ∧ ∃ h' ∈ p.t.lot P ι w',
    ∃ w'', W ≤ w'' ∧ ∃ h'' ∈ p.t.lot P ι w'',
    ∃ Δ : ℝ, 0 ≤ Δ ∧
      Δ ≤ h.d + exp (-u) ∧
      h'.d ≤ h.d - Δ + exp (-u) ∧
      h'.d ≤ A * u ∧
      h'.x ≤ h.x + exp (-u) * (1 + Δ) ∧
      h''.d ≤ Δ + exp (-u) ∧
      h''.x ≤ h.x + A * price * u := by
  let w' := w + p.t.L * p.eps
  have c : u ≤ p.C*u := by lcash only [t.bounds]
  have le : w ≤ w' := by cash only
  have o : p.outer = p.v + p.t.L * (2*p.C*u) := by
    rw [outer,ite_eq_left hmode,t.double]; ring
  have gap : p.outer ≤ w - p.g := by cash only [o,v.2,t.bounds,c]
  have lo : W ≤ w := by cash only [gap,width,o,t.bounds,c]
  have fit : exp w + exp p.outer ≤ exp w' := p.shift gap
  obtain ⟨Δ,n,k,m,x,e,b,hclip⟩ := advance r fit h hh
  have d : (w'-w)/p.t.L = p.eps := by
    unfold w'; rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (by lcash only)]
  have i : (w-p.v)/p.t.L ≤ 8*p.C*u :=
    (div_le_iff₀' (by lcash only)).mpr (by cash only [v.1])
  have j : p.g/p.t.L ≤ 2*u := by lcash only [t.bounds]
  rw [d] at e
  have cap : Δ ≤ h.d + 2*p.eps := by cash only [e,floor _ le _ rfl k m]
  obtain ⟨z,a,f,cost⟩ := hclip big
  refine ⟨_,lo.trans le,k,m,_,width,z,a,Δ,n,by cash only [cap,t.tiny],
    by cash only [e,t.tiny],?_,by cash only [x,t.soft_fee hmode n],
    by cash only [f,t.tiny],cost.trans (add_le_add le_rfl ?_)⟩
  · cash -zeta only [t.bounds,c,b,d,i]
  · have rent : (w - (p.v-p.g))/p.t.L + z.d - h.d ≤ 30*p.C*u := by
      cash only [t.bounds,c,i,j,f,cap]
    apply (mul_le_mul_of_nonneg_left rent (by lcash only)).trans
    lcash only [q,t.bounds]

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
