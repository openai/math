module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Spire

/-!
# Harvest: single-pivot growth uniform in covariance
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
open Voice Filter
namespace Arc

variable (D) in
def Harvest (J : Shape) (H z μ : ℝ) (n : ℕ) :=
  ∀ {m : Machine D.P} {X} (c : Loom D.P m.A) (e : c.pos ≃ J.pos × Fin n),
    D.Legal m X → D.L.Individual c → D.L.Covers c (1+H/n) →
    D.L.sheetOver c X = M.bed e z →
      D.Frugal m X c (M.steps e z) (μ * M.crop J.pos z) ∧
      M.crop J.pos z - μ * M.crop J.pos z ≤ D.L.fare c X ∧
      D.Factors c (fun _ => .inr (0,1+H/n)) (M.steps e z) ∧
      D.paylen c (M.steps e z) = M.crop J.pos z

lemma harvest (D : Arc M N) [GrowthTheorem] [SurfaceTheorem] (J : Shape) {H z μ : ℝ}
    (hz : 0 < z) (hμ : 0 < μ) (hH : 2*M.a*z ≤ H) :
    ∀ᶠ n in atTop, D.Harvest J H z μ n := by
  have g := (GrowthTheorem.result D.meter).2
  have he : 0 < μ * M.crop J.pos z := mul_pos hμ (Real.rpow_pos_of_pos hz _)
  filter_upwards [eventually_gt_atTop 0,g.step_bound hz,g.single J.pos hz he]
    with n hn kn claim
  intro m X c e hx hc covers eX
  have f (i : c.pos) : M.stepLen z n (e i).2.val ∈ Set.Icc 0 (1 + H/n) :=
    ⟨(g.step_pos hz (e i).2.isLt).le, (kn _ (e i).2.isLt).trans (by gcongr)⟩
  have r (i : c.pos) : D.L.InRange (c.lab i).stamp (M.steps e z i) :=
    ⟨(covers i).1, le_rfl, (f i).1, (f i).2.trans (covers i).2.2.2⟩
  have s {d} {i : m.Emb d} (hi : D.At i X) :
      D.L.sheetOver (shiftL i.a c) (D.L.cov d) = M.bed e z := by
    rw [D.sheetOver_shift,hi.cov,eX]
  refine ⟨?_, ?_, Meter.initial_nested D.meter covers _ f, g.crop hn hz hc r⟩
  · intro d i hi
    rw [mul_comm]
    exact (claim hi.green (c := shiftL i.a c) hc (s hi) r).2
  obtain ⟨d,i,hi⟩ := hx.exists_at
  have h := (abs_le.mp (claim hi.green (c := shiftL i.a c) hc (s hi) r).1).1
  rw [D.total_take _ _ hi.green,hi.cov] at h
  apply le_of_mul_le_mul_left _ hi.pos
  linarith only [h]

abbrev tip (R ε t : ℝ) := t^2*R*ε/(R+ε)

variable (D) in
def Thresh (J : Shape) (R ε t μ : ℝ) (n : ℕ) :=
  ∀ {m : Machine D.P} {X} (c : Loom D.P m.A) (d : J.pos → Plug D.P m.A)
    (e : c.pos ≃ J.pos × Fin n),
    let p : Loom D.P m.A := ⟨J,d⟩
    D.L.Individual c → D.L.AllSpread p → D.L.bonuses p = 1 →
    D.L.sheetOver (c.pair p) X = M.duplex e R ε t →
    D.L.fare p X = M.crop J.pos (t^2*R) →
      D.Slick m X c p (fun _ => .inl (tip R ε t • M.eye Unit)) (μ*M.crop J.pos ε)

lemma thresh (D : Arc M N) [GrowthTheorem] (J : Shape) {R ε t μ : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (ht : 0 < t) (hμ : 0 < μ) (htip : tip R ε t ≤ 1) :
    ∀ᶠ n in atTop, D.Thresh J R ε t μ n := by
  have he : 0 < M.crop J.pos (t^2*R) * (μ*M.crop J.pos ε) := by
    unfold ModeAlg.crop
    positivity
  filter_upwards [(GrowthTheorem.result D.meter).2.duplex J hR hε ht he htip] with n hn
  intro m X c d e p hc hp bonus s f k i hi
  have z : D.L.sheetOver ((shiftL i.a c).pair (shiftL i.a p)) (D.L.cov k) = M.duplex e R ε t :=
    calc
      _ = D.L.sheetOver (shiftL i.a (c.pair p)) (D.L.cov k) := by
        exact congrArg (β := M.Sq (c.pair p).pos) (a₁ := ((shiftL i.a c).pair (shiftL i.a p)).lab)
          (a₂ := (shiftL i.a (c.pair p)).lab)
          (fun u => D.L.sheetOver (Ctx.mk (c.pair p).shape u) (D.L.cov k)) (by
          funext j; cases j <;> rfl)
      _ = _ := by rw [D.sheetOver_shift, hi.cov,s]
  refine (hn (d := (shiftL i.a p).lab) (c := shiftL i.a c) hi.green hc hp z).trans ?_
  rw [D.total_take _ _ hi.green,hi.cov,f]
  erw [bonus,mul_one]
  exact le_of_eq (by ring)

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
