module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Season.Vessel

/-!
# Finite-step secant bound
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
namespace Voice
open Arc Filter Topology
variable {R ε μ : ℝ}

variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
variable {p k} (s : D.Stack m p k) (v : V.Resident)
include s v

lemma one_step (hx : D.Legal m X) (ht : D.Formula T) {r : ℝ}
    (y : Year M J (1-ε) ε μ H)
    (hr : 0 ≤ r) (hp : 0 < δ) (cut : δ*r ≤ H) (F : M.Rect m.A.pos J.pos) :
    D.mass T (ModeShift X F (δ/(1-ε))) ≤
      D.mass T X - δ * V.taxes X F r r T / (1 + Fintype.card J.pos * (δ*r))
        + 3 * μ * len N E := by
  obtain ⟨n,hn,hH,p⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop ⌈H⌉₊).and (y.seasons s hx F V δ))).exists
  obtain ⟨c⟩ := v.toRegulated.coil J hp hn
  obtain ⟨q,⟨a⟩⟩ := (p c).exists
  obtain ⟨b⟩ := v.stamp q (1+H/n)
  have h := (c.acc b v.toRegulated a.roomy ht hr cut (Nat.ceil_le.mp hH)).2.1
  refine (a.pivot b ht).trans (add_le_add (le_sub_comm.mpr ?_) le_rfl)
  apply (div_le_iff₀ (by positivity)).mpr
  exact h.trans (le_of_eq (by ring))

lemma secant_shape (hx : D.Legal m X) (ht : D.Formula T)
    (F : M.Rect m.A.pos J.pos) (hp : 0 < δ) {r} (hr : 0 ≤ r) :
    D.mass T (ModeShift X F δ) ≤
      D.mass T X - δ * V.taxes X F r r T / (1 + Fintype.card J.pos * (δ*r)) := by
  let g (x : ℝ) := D.mass T X - x * V.taxes X F r r T / (1 + Fintype.card J.pos * (x*r))
  have cg : ContinuousAt g δ :=
    continuousAt_const.sub ((continuousAt_id.mul continuousAt_const).div (by fun_prop)
      (by dsimp; positivity))
  suffices ∀ μ : ℝ, 0 < μ → D.mass T (ModeShift X F δ) ≤ g δ + 3 * μ * len N E by
    have l : Tendsto (fun μ => g δ + 3 * μ * len N E) (𝓝[>] 0) (𝓝 (g δ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa [ContinuousAt] using (show Continuous (fun μ => g δ + 3 * μ * len N E)
        from by fun_prop).continuousAt (x := 0)
    exact ge_of_tendsto l (eventually_nhdsWithin_of_forall this)
  intro μ pm
  have l : Tendsto (fun z => δ*(1-z)) (𝓝[>] 0) (𝓝 δ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [ContinuousAt] using (show Continuous (fun z => δ*(1-z)) from by fun_prop).continuousAt (x := 0)
  apply ge_of_tendsto ((cg.tendsto.comp l).add_const (3 * μ * len N E))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    nhdsWithin_le_nhds (eventually_tight M J pm)]
    with z hz hz' hz''
  have pz : 0 < 1-z := sub_pos.mpr hz'
  let H := max (2*M.a) (δ*(1-z)*r)
  have y : Year M J (1-z) z μ H :=
    ⟨hz,pz,le_rfl,pm, by rw [sub_add_cancel,mul_one]; exact le_max_left .., hz''⟩
  have h := one_step s v hx ht y hr (mul_pos hp pz) (le_max_right ..) F
  rw [mul_div_cancel_right₀ _ pz.ne'] at h
  exact h

omit s v [SurfaceTheorem] [PriceTheorem] [GrowthTheorem] in
lemma taxes_equiv {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : M.Sq m.A.pos) (T : Rule m E) (F : M.Rect m.A.pos κ) (a b : ℝ) (e : ι ≃ κ) :
    V.taxes X (F.submatrix id e) a b T = V.taxes X F a b T :=
  e.sum_comp (fun j => V.tax X (M.point F j) a b T)

lemma Resident.secant (hx : D.Legal m X) (ht : D.Formula T) {ι : Type} [Fintype ι]
    (F : M.Rect m.A.pos ι) (hp : 0 < δ) {r} (hr : 0 ≤ r) :
    D.mass T (ModeShift X F δ) ≤
      D.mass T X - δ * V.taxes X F r r T / (1 + Fintype.card ι * (δ*r)) := by
  obtain ⟨J,_,⟨e⟩⟩ := exists_comb ι
  have h := secant_shape s v hx ht (F.submatrix id e) hp hr
  rw [taxes_equiv,Fintype.card_congr e,ModeShift,
    conjTranspose_submatrix,submatrix_mul_equiv] at h
  exact h

end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
