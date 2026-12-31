module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Market
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Drive
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Pinned

/-!
# Cashing out the market inequalities
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Market

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {L' : Type*} [CompleteLattice L'] [Ranked L'] [CutOK L']
  {n : ℕ} (m : Market E L L' n)

private lemma cross_diag (q : Quad E) (x u) (a : ℝ) :
    q.cross x (u + a • x) = q.cross x u + 2*a*q x := by
  simp [Quad.cross,Quad.val]
  ring

variable [FiniteDimensional ℝ E]

lemma finite (hM : m.M = 0) (x : E) (i) : (m.hor x i).energy ≠ ⊤ := by
  let k := (|m.D x| + 1)⁻¹
  have hk : 0 < k := by unfold k; positivity
  let d : Drive m.game := ⟨x,k,k,hk,hk,0,0⟩
  have hc : d.coeff ≤ d.k*3 := by
    have h : k * m.D x ≤ 1 := by
      rw [show k = (|m.D x|+1)⁻¹ from rfl, inv_mul_le_iff₀ (by positivity)]
      linarith only [le_abs_self (m.D x)]
    change 2*k^2*m.D x + k ≤ k*3
    linarith only [mul_le_mul_of_nonneg_left h hk.le]
  apply Uncap.finite _ (d.target / k)
  intro R hR
  calc
    _ ≤ m.game.half x R := by
      change (m.game.H i x).half 0 R ≤ _
      exact Finset.single_le_sum (f := fun j => (m.game.H j x).half 0 R)
        (fun _ _ => Book.half_pos _ _ hR.le) (Finset.mem_univ i)
    _ ≤ _ := (le_div_iff₀' hk).mpr (m.game.plain hM d hc R hR.le)

lemma plain_full (hM : m.M = 0) (d : Drive m.game) (hc : d.coeff ≤ d.k*3) :
    m.e d.x ≤ ∑ i, (d.reward i (m.Y i d.x) ((m.Y i).cross d.x (d.v i)) -
      d.k * ((m.hor d.x i).energy.toReal / 2)) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, le_sub_comm]
  refine le_of_tendsto ((tendsto_finsetSum _ (fun i _ =>
    Uncap.lim_real _ (m.finite hM d.x i))).const_mul d.k) ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact m.game.plain hM d hc r hr

/-- Plain estimate with residual costs. Use slope-dependent velocity;
choose velocity intercept v_i and vertical strike intercept a_i reset
at the horizontal mean. This produces centered costs. -/
lemma plain (hM : m.M = 0) (x : E) (u : Fin n → E) (b : Price n)
    (av : ∀ i, (m.V i).total = m.K.mass i * b i)
    (k : ℝ) (hk : 0 < k) (hd : k * m.D x ≤ 1) :
    m.e x +
      (∑ i, m.C.mass i *
        ((m.m i).cross x (u i) - m.D (u i) - b i * m.m i x)) +
      (k/2) * residual m.C (m.H x) (m.hc x) (fun i => m.m i x)
    ≤ (∑ i, ((m.V i).energy.toReal - m.K.mass i * b i ^ 2)) / (2*k) := by
  let L := k*3 - 2*k^2*m.D x
  have hkL : k ≤ L := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_left hd hk.le]
  have hL := hk.trans_le hkL
  let v i := u i + (-k*m.m i x) • x
  let a i := b i - L*m.m i x
  let d : Drive m.game := ⟨x,k,L,hk,hL,v,a⟩
  have hc : d.coeff ≤ d.k*3 := by
    change 2*k^2*m.D x + (k*3 - 2*k^2*m.D x) ≤ k*3
    exact (add_sub_cancel ..).le
  refine le_trans (add_le_add (add_le_add (m.plain_full hM d hc) le_rfl) le_rfl) ?_
  rw [residual, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have eqcap : Uncap.cap (m.V i) (a i) / L =
      Uncap.cap (m.V i) (b i) / L + m.C.mass i * L * m.m i x ^ 2 / 2 := by
    simp only [Uncap.cap,a,m.K.rk_top_cell,m.mass,av]
    rw [← sub_eq_iff_eq_add', ← sub_div, div_eq_iff hL.ne']
    ring
  have nonneg := (Book.half_pos _ _ le_rfl).trans (Uncap.le_cap _ (m.fin i) (b i) 0)
  calc
    _ = Uncap.cap (m.V i) (b i) / L := by
      have r : d.reward i (m.Y i d.x) ((m.Y i).cross d.x (d.v i)) =
          (a i + k*m.D.cross x (v i))*(m.C.mass i*m.m i x) +
          m.D (v i)*m.C.mass i + Uncap.cap (m.V i) (a i) / L -
          m.C.mass i * (m.m i).cross x (v i) := by
        rw [m.D.symm,Y_val,Y_cross]
        rfl
      rw [r,eqcap]
      generalize Uncap.cap (m.V i) (b i) / L = R
      simp only [v,a,cross_diag,Quad.add,Quad.scale_right,Quad.scale,
        m.D.symm (u i) x,hor,d,L]
      ring
    _ ≤ Uncap.cap (m.V i) (b i) / k := div_le_div_of_nonneg_left nonneg hk hkL
    _ = _ := by rw [Uncap.cap,m.K.rk_top_cell,av]; ring

lemma charged (x : E) (u : Fin n → E) (g a : Price n) (A T k : ℝ)
    (hT : 0 < T) (hk : 0 < k)
    (avg : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x, (∀ i, (m.hor z i).energy ≠ ⊤) ∧
      cost m.C (m.H z) (m.hc z) g ≤ A + ε) :
    m.e x +
      (∑ i, (m.C.mass i *
        ((m.m i).cross x (u i) - m.D (u i) - a i * (m.m i x - g i)) - g i * m.y i)) +
      m.M * (∑ i, m.pin i x (g i) (2*T))
    ≤ k/2 * A + pieceCost m.K m.V a / (2*k) + T * pieceCoreCost m.K m.V a +
      m.M * A / (4*T) := by
  let p : Plan E n := ⟨g,a,u,0,k,hk,T,hT.le⟩
  let b i := m.game.allowance p i x (m.Y i x - m.C.mass i * g i) 0
  have h : m.e x + ∑ i, (m.Y i).cross x (u i) ≤
      (∑ i, b i) + k*(A/2) + m.M*((A/2)/(2*T)) := by
    apply m.game.pinned p hT rfl
    intro ε hε
    filter_upwards [avg ε hε] with z hz
    intro R _
    calc
      _ ≤ ∑ i, Uncap.cap (m.hor z i) (g i) :=
        Finset.sum_le_sum fun i _ => Uncap.le_cap _ (hz.1 i) _ R
      _ = cost m.C (m.H z) (m.hc z) g / 2 := by
        simp only [Uncap.cap, m.C.rk_top_cell, hor, cost, Finset.sum_div]
      _ ≤ _ := by linarith only [hz.2,hε]
  have term i : m.C.mass i *
      ((m.m i).cross x (u i) - m.D (u i) - a i * (m.m i x - g i)) - g i * m.y i =
    (m.Y i).cross x (u i) - b i +
    ((m.V i).energy.toReal - 2*a i*(m.V i).total + m.K.mass i * a i^2)/(2*k) +
    T * (2*(m.V i).profit (a i) - (m.V i).total + m.K.mass i * a i) -
    m.M * m.pin i x (g i) (2*T) := by
    have eq : b i = a i * (m.Y i x - m.C.mass i * g i) +
        m.D (u i)*m.C.mass i + g i*m.y i +
        (T * (Uncap.book (m.V i)).tail (a i) 0 + Uncap.cap (m.V i) (a i)/k) -
        m.M * (m.pin i x (g i) (2*T)-0) := rfl
    rw [eq,Y_cross,Y_val,Uncap.cap,Book.tail0]
    simp only [Uncap.book,m.K.rk_top_cell]
    ring
  simp only [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← add_sub_assoc, sub_add_cancel,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.sum_sub_distrib]
  have e : m.M * A / (4*T) = m.M*((A/2)/(2*T)) := by ring
  rw [pieceCost,pieceCoreCost,e]
  linarith only [h]
