module
public import OAI.NumberTheory.RankCircuits.Freeze.Candle
public import OAI.NumberTheory.RankCircuits.Spectral.Test

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job

open Spectral

variable {S : Type*} {E : Env}

def Wick (J : Job E) (x : S → Z) (d : ℤ) (z : Z) (u : S → J.K) : Prop :=
  ∃ t f g, E.T.Sec d (t+z) f ∧ E.T.Sec d t g ∧
    (∀ i, f (x i) ≠ 0) ∧ (∀ i, g (x i) ≠ 0) ∧
    ∀ i, J.incl (u i) = f (x i) / g (x i)

variable {J : Job E} {x : S → Z} {d e : ℤ} {z w : Z} {u v : S → J.K}

theorem Wick.mul (h : J.Wick x d z u) (k : J.Wick x e w v) :
    J.Wick x (d+e) (z+w) (u*v) := by
  obtain ⟨t,f,g,a,b,c,d₀,p⟩ := h
  obtain ⟨s,f',g',a',b',c',d₁,q⟩ := k
  have af := a.mul a'
  rw [add_add_add_comm t z s w] at af
  exact ⟨_,_,_,af,b.mul b',
    fun i => mul_ne_zero (c i) (c' i),
    fun i => mul_ne_zero (d₀ i) (d₁ i),
    fun i => by rw [Pi.mul_apply,map_mul,p,q,div_mul_div_comm]⟩

theorem Wick.inv (h : J.Wick x d z u) : J.Wick x d (-z) u⁻¹ := by
  obtain ⟨t,f,g,a,b,c,d₀,p⟩ := h
  exact ⟨_,g,_,by simpa,a,d₀,c,fun i => by rw [Pi.inv_apply,map_inv₀,p,inv_div]⟩

theorem Wick.div (h : J.Wick x d z u) (k : J.Wick x e w v) :
    J.Wick x (d+e) (z-w) (u/v) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]; exact h.mul k.inv

theorem Wick.below (h : J.Wick x d 0 u) :
    ∃ t, Below (cell (J.incl ∘ u)) (series E.T d t x) := by
  obtain ⟨t,f,g,a,b,_,n,p⟩ := h
  rw [add_zero] at a
  refine ⟨t, below_cell.mpr ⟨_,n,mem_series_of b x,mem_series.mpr
    ⟨_,a,funext fun i => ?_⟩⟩⟩
  simp only [Pi.mul_apply,Function.comp_apply,p]
  field_simp [n]

theorem wick_lamp {y : Z} (hy : pr y ∈ J.main) (hx : ∀ i, pr (x i) ∈ J.main) :
    J.Wick x 1 y (fun i => J.lamp y (pr (x i))) := by
  refine ⟨-J.b.up,E.T.psi (y-J.b.up),_,?_,E.T.sec_psi _,fun i => J.psi_guard hy (hx i),
    fun i => J.psi_guard_zero (hx i),?_⟩
  · rw [add_comm, ← sub_eq_add_neg]; exact E.T.sec_psi _
  · intro i
    dsimp only
    rw [J.lamp_pr,J.incl_candle (J.main_full hy) (J.main_full (hx i))]

theorem Wick.pull (n : ℕ) (h : J.Wick (fun i => n • x i) d z u) :
    J.Wick x ((n:ℤ)^2 * d) (n • z) u := by
  obtain ⟨t,f,g,a,b,c,d₀,p⟩ := h
  have af := a.pull_nat n
  rw [smul_add] at af
  exact ⟨_,_,_,af,b.pull_nat n,c,d₀,p⟩

theorem wick_gate {y : Z} (hy : pr y ∈ J.main) (c : ℕ) (p : S → Grid J.d)
    (e : ∀ i, pr (x i) = c • (p i).val) :
    J.Wick x 1 ((J.d/c) • y) (J.gate c y ∘ p) := by
  have h : pr ((J.d/c) • y) ∈ J.main := by
    rw [map_nsmul]; exact J.main.nsmul_mem hy _
  simpa only [e] using! wick_lamp h (x := x) (fun i => by
    rw [e]; exact J.main.nsmul_mem (J.grid_main _) _)

theorem wick_pair {y z : Z} (hy : pr y ∈ J.main) (hz : pr z ∈ J.main)
    (c : ℕ) (p : S → Grid J.d) (e : ∀ i, pr (x i) = c • (p i).val) :
    J.Wick x 3 0 ((J.gate c y ∘ p) * (J.gate c z ∘ p) / (J.gate c (y+z) ∘ p)) := by
  have h : pr (y+z) ∈ J.main := by rw [map_add]; exact J.main.add_mem hy hz
  have r := ((wick_gate hy c p e).mul (wick_gate hz c p e)).div (wick_gate h c p e)
  rw [smul_add,sub_self] at r
  exact r

theorem wick_step {y : Z} (hy : pr y ∈ J.main)
    {n c : ℕ} (hc : c*n ∣ J.d)
    (p : S → Grid J.d) (e : ∀ i, pr (x i) = c • (p i).val) :
    J.Wick x (1+(n:ℤ)^2) 0 ((J.gate c y ∘ p) / (J.gate (c*n) y ∘ p)) := by
  have e' : ∀ i, pr (n • x i) = (c*n) • (p i).val := by
    intro; rw [map_nsmul,e,mul_comm,mul_smul]
  have r := (wick_gate hy c p e).div (.pull n (wick_gate hy (c*n) p e'))
  have d : n ∣ J.d / c := by
    obtain ⟨k,hk⟩ := hc
    rw [hk,mul_assoc]
    by_cases h : c = 0
    · simp [h]
    · rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)]
      exact dvd_mul_right _ _
  rw [mul_one,← Nat.div_div_eq_div_mul,← mul_smul,Nat.mul_div_cancel' d,sub_self] at r
  exact r

end OAI.NumberTheory.RankCircuits.EC.Job
