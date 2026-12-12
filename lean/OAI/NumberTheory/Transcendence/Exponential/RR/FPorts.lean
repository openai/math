module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FFormal
public import OAI.NumberTheory.Transcendence.Exponential.RR.FScene
public import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

/-!
# Ports

Ports for the engine, using the kernel for the sheets tensored
with a formal parallel system. We prove the analytic properties here
except growth.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker
open PowerSeries

variable {k : Type} [Field k] [Algebra k qbar] {l : Line k} {A : Cover l}
  {T : Tower A} {a : Point k A} {x y : k} {B : ℝ}
  {D I α H : Type} [Fintype α] [Fintype I] [DecidableEq I]
  (ω : α → Ω[A⁄k]) {M : α → Matrix I I k} {r : ℕ}
  (h : Stops M r) (e : D ≃ Sheet T.Y a) (w : K.Packet T.Z x y B)

/-- Expansions on the sheets. -/
def slots (f : H → T.Z) : Matrix D H qbar⟦X⟧ :=
  of fun d i => T.Z.taylor (e d).val (f i)

/-- Port for one system. -/
def port : S.Port (D × I) (w.I × I) qbar where
  a := slots e w.f ⊗ₖ h.back ω (a.extend (algebraMap k qbar))
  b := (slots e w.g)ᵀ ⊗ₖ h.fore ω (a.extend (algebraMap k qbar))
  d := K.scal (A.z a) w.D

section
variable {Ω : Type} [Field Ω] {σ : k →+* Ω} (v : Sol σ qbar)

lemma map_slots (f : H → T.Z) (d i) :
    (slots e f).map (PowerSeries.map v.toRingHom) d i =
      T.Z.taylor (frame e v d).val (f i) := by
  rw [map_apply, slots, of_apply, Cover.taylor_eq_map_τ, Cover.taylor_eq_map_τ]
  ext
  simp only [coeff_map]
  rfl

lemma map_port_a :
    ((port ω h e w).map v.toRingHom).a =
      (slots e w.f).map (PowerSeries.map v.toRingHom) ⊗ₖ h.back ω (a.extend σ) := by
  dsimp only [S.Port.map, port]
  rw [map_kronecker, h.map_back_eq _ _ (a.extend σ) _ (RingHom.ext v.commutes)
    (fun x => v.commutes (a x))]

lemma map_port_b :
    ((port ω h e w).map v.toRingHom).b =
      ((slots e w.g).map (PowerSeries.map v.toRingHom))ᵀ ⊗ₖ h.fore ω (a.extend σ) := by
  dsimp only [S.Port.map, port]
  rw [map_kronecker, h.map_fore_eq _ _ (a.extend σ) _ (RingHom.ext v.commutes)
    (fun x => v.commutes (a x))]
  rfl

lemma map_port_d :
    ((port ω h e w).map v.toRingHom).d = Polynomial.taylor (σ (A.z a)) (w.D.map σ) := by
  dsimp only [S.Port.map, port, K.scal]
  rw [← Polynomial.polynomial_map_coe, Polynomial.map_taylor, Polynomial.map_map,
    show v.toRingHom.comp (algebraMap k qbar) = σ from RingHom.ext v.commutes,
    show v.toRingHom (algebraMap k qbar (A.z a)) = σ (A.z a) from v.commutes _]

end

namespace Paths

variable {σ : k →+* ℂ} {g : Tests a} (p : Paths g σ) (v : Sol σ qbar)
  (f : H → T.Z) {z : U (l.poles σ)}

lemma analytic_slot (q : πpath (center a σ) z) (u d i) :
    AnalyticAt ℂ (fun t => p.slot e v f (q.trans (direct z (toU _ t))) u d i) z := by
  simp_rw [slot, of_apply, endpoint_trans]
  exact T.Z.analytic_directSection _ (by simp) _

lemma analytic_slot_direct (u d i) :
    AnalyticAt ℂ (fun t => p.slot e v f (direct (center a σ) (toU _ t)) u d i) (center a σ) := by
  simpa using p.analytic_slot e v f (.refl _) u d i

lemma taylor_slot (d i) :
    taylorSeries (center a σ)
      (fun t => p.slot e v f (direct (center a σ) (toU _ t)) (first a σ) d i) =
    (slots e f).map (PowerSeries.map v.toRingHom) d i := by
  rw [map_slots]
  simp_rw [slot, of_apply, endpoint_first]
  let x := T.overFiber (z := ((center a σ) : ℂ)) rfl (frame e v d)
  have ht := T.Z.taylorSeries_eq_taylor ((isOpen_U _).eventually_mem (center a σ).property |>.mono
    fun _ hz => T.Z.z_directSection x hz) (T.Z.analytic_directSection x (by simp)) (f i)
  simp only [Cover.directSection_coe, direct_refl, Cover.monodromy_refl, Equiv.refl_apply] at ht
  exact ht

include h in
lemma analytic_value (q : πpath (center a σ) z) (i j) :
    AnalyticAt ℂ (fun t => p.value ω M e v f (q.trans (direct z (toU _ t))) i j) z := by
  simp_rw [value, of_apply, kroneckerMap_apply]
  apply AnalyticAt.mul (p.analytic_slot ..)
  simp_rw [route_trans, ← πpath.cast_symm, parallel_cast, πpath.symm_of_trans,
    h.parallel_trans (σ := σ) ω]
  exact analyticAt_matrix_mul (fun _ => parallel ω M (p.route q i.2).symm) _ (fun _ _ => analyticAt_const)
    (h.analytic_back ω z _) _ _

include h in
lemma analytic_value_direct (i j) :
    AnalyticAt ℂ (fun t => p.value ω M e v f (direct (center a σ) (toU _ t)) i j) (center a σ) := by
  simpa using p.analytic_value ω h e v f (.refl _) i j

variable (M) in
/-- Exit matrix in the first block. -/
def answer (q : πpath (center a σ) z) : Matrix (H × I) (D × I) ℂ :=
  (p.slot e v f q (first a σ))ᵀ ⊗ₖ parallel ω M (A.lift q (first a σ))

include h in
lemma analytic_answer (i j) :
    AnalyticAt ℂ (fun t => p.answer ω M e v f (direct (center a σ) (toU _ t)) i j) (center a σ) :=
  (p.analytic_slot_direct e v f (first a σ) j.1 i.1).mul (h.analytic_fore ω _ _ i.2 j.2)

lemma taylor_answer (i j) :
    taylorSeries (center a σ)
      (fun t => p.answer ω M e v w.g (direct (center a σ) (toU _ t)) i j) =
    ((port ω h e w).map v.toRingHom).b i j := by
  simp only [answer, kroneckerMap_apply, transpose_apply]
  rw [taylorSeries_fun_mul (p.analytic_slot_direct ..) (h.analytic_fore ..),
    taylor_slot, h.taylor_fore, map_port_b]
  rfl

variable (M) in
/-- Jets of all blocks. -/
def jets : Matrix ((D × I) × p.scene.Block) (w.I × I) ℂ⟦X⟧ :=
  of fun i j => taylorSeries (center a σ)
    (fun t => p.value ω M e v w.f (direct (center a σ) (toU _ t)) i j)

lemma jets_top (i j) :
    p.jets ω M e w v (i, p.scene.first) j = ((port ω h e w).map v.toRingHom).a i j := by
  change p.jets ω M e w v (i, first a σ) j = _
  simp only [jets, of_apply, value, kroneckerMap_apply, route_first]
  erw [taylorSeries_fun_mul (p.analytic_slot_direct ..) (h.analytic_back ..),
    taylor_slot, h.taylor_back, map_port_a]
  rfl

variable [DecidableEq D]
open scoped Classical

lemma slot_product (q : πpath (center a σ) z) (u u' : Block a σ) (d d') :
    (p.slot e v w.f q u * (p.slot e v w.g q u')ᵀ) d d' =
      if u = u' ∧ d = d' then w.D.eval₂ σ z else 0 := by
  simpa only [p.endpoint_inj] using! w.diagonal σ z (p.endpoint e v q u d) (p.endpoint e v q u' d')

include h in
lemma answer_product (q : πpath (center a σ) z) (i j) :
    (p.value ω M e v w.f q * p.answer ω M e v w.g q) i j =
      if i = (j, first a σ) then w.D.eval₂ σ z else 0 := by
  rcases i with ⟨⟨d,i⟩,u⟩
  rcases j with ⟨d',j⟩
  change ((p.value ω M e v w.f q).submatrix (fun x => (x,u)) id *
    p.answer ω M e v w.g q) (d,i) (d',j) = _
  rw [value_rows, answer, ← mul_kronecker_mul, kroneckerMap_apply, slot_product]
  by_cases hu : u = first a σ
  · subst u
    rw [route_first]
    erw [← h.parallel_trans, Path.Homotopic.Quotient.trans_symm, h.parallel_refl]
    simp [one_apply, ← ite_and, and_comm]
  · simp [hu]

lemma jets_diagonal (i j) :
    (p.jets ω M e w v * ((port ω h e w).map v.toRingHom).b) i j =
      if i = (j, p.scene.first) then ((port ω h e w).map v.toRingHom).d else 0 := by
  rw [← Stops.taylorSeries_Mmul _ _ (p.analytic_value_direct ω h e v w.f)
    (p.analytic_answer ω h e v w.g) (F := p.jets ω M e w v) (fun _ _ => rfl)
    (p.taylor_answer ω h e w v)]
  simp_rw [p.answer_product ω h]
  split
  next =>
    rw [map_port_d, ← taylorSeries_polynomial]
    apply taylorSeries_congr
    filter_upwards [(isOpen_U _).eventually_mem (center a σ).property] with t ht
    simp [coe_toU ht, Polynomial.eval_map]
  next => simp

open Kernel

variable (M) in
/-- Remaining condition for extension. -/
def Growth (P : ℝ) : Prop :=
  ∀ {t : ℝ}, 0 ≤ t → ∀ {n : ℕ} {z} {q : πpath (center a σ) z}, Short (exp t) n q →
    MatSmall (P + Real.sqrt (√P) * (t + n)) (p.value ω M e v w.f q)

variable [Fintype D] {P : ℝ}

/-- Continuation for the engine. -/
def extend (hg : p.Growth ω M e w v P) :
    S.Extension P p.scene ((port ω h e w).map v.toRingHom) where
  A := p.jets ω M e w v
  top := p.jets_top ω h e w v
  diagonal := p.jets_diagonal ω h e w v
  val q := p.value ω M e v w.f q
  analytic q := p.analytic_value ω h e v w.f q
  jet _ _ := rfl
  growth ht _ _ _ hp := hg ht hp
  g := p.transitions ω M e v
  transition γ _ q := p.value_transition ω M e v w.f h γ q

lemma target (hg : p.Growth ω M e w v P) (γ : Loops a σ) :
    (p.extend ω h e w v hg).target (shadow γ) = monodromy ω M e v γ :=
  Matrix.ext (p.transitions_shadow ω M e v γ)

end Paths

section
variable (s : Set (Point k A))

lemma slots_mem (ha : a ∈ s) (f : H → T.Z) (d i n) :
    coeff n (slots e f d i) ∈ split T.Y s := by
  rw [slots, of_apply, Cover.taylor_eq_map_τ, coeff_map]
  exact sheet_mem T.Y s ha (e d) _

lemma port_field_mem (ha : a ∈ s) (i j m n) :
    (∑ l, coeff m ((port ω h e w).a i l) * coeff n ((port ω h e w).b l j)) ∈ split T.Y s := by
  simp only [port, kroneckerMap_apply, transpose_apply, coeff_mul]
  have he : a.extend (algebraMap k qbar) = a.map (algebraMap k qbar) := rfl
  simp only [he, ← Stops.map_fore, ← Stops.map_back, map_apply, coeff_map]
  exact sum_mem fun _ _ => mul_mem
    (sum_mem fun _ _ => mul_mem (slots_mem e s ha _ _ _ _) (base_mem T.Y s _))
    (sum_mem fun _ _ => mul_mem (slots_mem e s ha _ _ _ _) (base_mem T.Y s _))

lemma map_series_inv {K K' : Type*} [Field K] [Field K'] (σ : K →+* K') (f : K⟦X⟧) :
    PowerSeries.map σ f⁻¹ = (PowerSeries.map σ f)⁻¹ := by
  have hc : constantCoeff (PowerSeries.map σ f) = σ (constantCoeff f) :=
    by simpa [-coeff_map] using coeff_map σ 0 f
  by_cases h : constantCoeff f = 0
  · rw [PowerSeries.inv_eq_zero.mpr h, map_zero]
    exact (PowerSeries.inv_eq_zero.mpr (by simp [hc, h])).symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simpa [hc]), ← map_mul,
    PowerSeries.inv_mul_cancel f h, map_one]

lemma inv_port_mem (n) : coeff n ((port ω h e w).d)⁻¹ ∈ split T.Y s := by
  dsimp only [port]
  rw [K.scal, ← Polynomial.map_taylor, Polynomial.polynomial_map_coe,
    ← map_series_inv, coeff_map]
  exact base_mem T.Y s _

end

end OAI.NumberTheory.Transcendence.Exponential.RR.F
