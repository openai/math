module
public import OAI.NumberTheory.RankCircuits.Echo.Smaller
public import OAI.NumberTheory.RankCircuits.Lens.LocalNat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth
set_option synthInstance.maxSize 4096


variable {G : Scale}

/-- Little-oh mean value estimate from cell widths in [ξ,2ξ]. -/
theorem sweep {L ξ : ℝˢ} {E : G.R} {F : ℝˢ → G.R}
    (scale : 0 < L ∧ 1 ≼ L ∧ L ≼ 1 ∧ 0 < ξ ∧ ξ ≺ 1 ∧ G.Mod ξ⁻¹)
    (cell : ∀ x y, 0 ≤ x → ξ ≤ y - x → y - x ≤ 2*ξ → y ≤ L →
      F x ⪯ₒ[G.res ξ * E] F y)
    (legal : Legal F := by legal) :
    F 0 ⪯ₒ[E] F L := by
  obtain ⟨n,lo,hi⟩ : ∃ n : ℕˢ, (n : ℝˢ) ≤ L/ξ ∧ L/ξ < n+1 := by
    have p : 0 ≤ L/ξ := by xtrop
    standardize with p
    exact ⟨_, Nat.floor_le p,Nat.lt_floor_add_one _⟩
  have nn : 0 < (n : ℝˢ) := by xtrop
  have np : 0 < n := by standardize with nn; exact_mod_cast nn
  have bounds : ξ ≤ L / (n : ℝˢ) ∧ L / (n : ℝˢ) ≤ 2 * ξ := by xtrop

  let d := L / (n : ℝˢ)
  have lg : Legal (fun i : ℕˢ => F (i * d)) := by legal
  obtain ⟨i,hi',low⟩ := lg.nat_step np (by xtrop)
  have endp : n * d = L := mul_div_cancel₀ _ nn.ne'
  rw [endp,hnatCast_zero,zero_mul] at low
  have inc : (↑(i+1) : ℝˢ) * d - (i : ℝˢ) * d = d := by
    rw [hnatCast_add,hnatCast_one,add_one_mul]; ring
  have bound : 0 ≤ (i : ℝˢ) ∧ ((i+1:ℕˢ) : ℝˢ) ≤ n := by
    standardize with hi'
    exact ⟨by positivity,by exact_mod_cast hi'⟩
  have v := cell (i*d) (((i+1:ℕˢ) : ℝˢ)*d) (by xtrop) (inc.ge.trans' bounds.1)
    (inc.le.trans bounds.2)
    ((mul_le_mul_of_nonneg_right bound.2 (by xtrop)).trans_eq endp)
  have size : 0 ≤ G.res n ∧ G.res n * G.res ξ ≼ 1 := by
    xrtrop only [lo,hi,nn,scale]
  xtrop only [low,v,size]

namespace Tuning

/-- Frequency at log-offset x from the left endpoint. -/
@[internal] def freq (s : Slot) (x : ℝˢ) : ℝˢ := s.a * hexp x

theorem freq_zero (s : Slot) : freq s 0 = s.a := by
  unfold freq
  rw [show hexp 0 = 1 by standardize; exact Real.exp_zero, mul_one]

theorem slot_ell (s : Slot) : s.ell = hlog (s.b/s.a) := by standardize; rfl

theorem freq_full (s : Slot) : freq s s.ell = s.b := by
  unfold freq
  rw [slot_ell]
  have p : 0 < s.b/s.a := by xtrop
  rw [show hexp (hlog (s.b/s.a)) = s.b/s.a by standardize with p; exact Real.exp_log p,
    mul_div_cancel₀ _ s.a_pos.ne']

theorem freq_strict (s : Slot) : StrictMono (freq s) := by
  intro x y h
  exact mul_lt_mul_of_pos_left (by standardize with h; exact Real.exp_lt_exp.mpr h) s.a_pos

theorem interval {s : Slot} {x y} (l : 0 ≤ x) (m : x < y) (r : y ≤ s.ell) :
    ∃ u : Slot, u.RadSub s ∧ u.a = freq s x ∧ u.b = freq s y ∧ u.ell = y - x := by
  have i : s.Cell (freq s x) (freq s y) :=
    ⟨(freq_zero s).ge.trans ((freq_strict s).monotone l), (freq_strict s m).le,
      ((freq_strict s).monotone r).trans (freq_full s).le⟩
  obtain ⟨a,b⟩ := i.trim (freq_strict s m)
  refine ⟨_,Slot.RadSub.trim ..,a,b,?_⟩
  rw [slot_ell,a,b,freq,freq,mul_div_mul_left _ _ s.a_pos.ne']
  standardize
  rw [←Real.exp_sub,Real.log_exp]

end Tuning
open Tuning

variable {l r : Slot} {ξ : ℝˢ} {E : G.R} {F : ℝˢ → ℝˢ → G.R}

theorem sweep_cell (d : Dilates l r (r.a/l.a))
    (scale : 1 ≼ l.ell ∧ 0 < ξ ∧ ξ ≺ 1 ∧ G.Mod ξ⁻¹)
    (cell : ∀ u v, Cell ξ l r u v →
      F u.a v.a ⪯ₒ[G.res ξ * E] F u.b v.b)
    (legal : Legal F := by legal) :
    F l.a r.a ⪯ₒ[E] F l.b r.b := by
  have ans := sweep (F := fun x => F (freq l x) (freq r x)) (E := E)
    (ξ := ξ) (L := l.ell) (by xtrop)
  rw [←freq_zero l,←freq_zero r,←freq_full l,←freq_full r,d.ell]
  apply ans
  intro x y lo a b hi
  have m : x < y := by xtrop
  obtain ⟨u,uₗ,ua,ub,e⟩ := interval lo m hi
  obtain ⟨v,vᵣ,va,vb,_⟩ := interval lo m (hi.trans_eq d.ell.symm)
  rw [←ua,←va,←ub,←vb]
  apply cell
  refine ⟨uₗ,vᵣ,by rwa [e],by rwa [e],?_,?_,?_⟩
  · rw [ua,va,freq,freq,←mul_assoc,←d.1]
  · rw [ub,vb,freq,freq,←mul_assoc,←d.1]
  · rw [uₗ.t,vᵣ.t,←d.2.2]

end OAI.NumberTheory.RankCircuits.Square.Prism
