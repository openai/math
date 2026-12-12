module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SCore
import OAI.NumberTheory.Transcendence.Exponential.RR.SSections
import OAI.NumberTheory.Transcendence.Curves.Continuation.Course
import OAI.NumberTheory.Transcendence.Curves.Continuation.Tracing
import OAI.NumberTheory.Transcendence.Curves.Continuation.Cut
import OAI.NumberTheory.Transcendence.Shared.DenseNF

/-!
# Making a scalar program for one loop

Chain continuation with surplus jets gives a scalar (Gaussian-rational)
operation to recover the continued low coefficients with high accuracy.
We apply to the sections, keeping track of initial data and the cost.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox PowerSeries Filter Curves Kernel
open Real (exp log)
open scoped Kronecker Topology

open Continuation Metric
open Path.Homotopic.Quotient

section Analytic

variable {A : Finset ℂ}

/-- Path-indexed scalar data. -/
abbrev Leaf (x : U A) := ∀ {y : U A}, πpath x y → ℂ

variable {x y : U A}

def branch (f : Leaf x) (p : πpath x y) (w : ℂ) :=
  f (p.trans (direct y (toU A w)))

def germ (f : Leaf x) (p : πpath x y) :=
  taylorSeries y (branch f p)

structure Eligible (H : ℝ) (f : Leaf x) : Prop where
  hol {y : U A} (p : πpath x y) : AnalyticAt ℂ (branch f p) (y : ℂ)
  growth {y : U A} {t : ℝ} {l : ℕ} (p : πpath x y) (ht : 0 ≤ t) (hp : Short (exp t) l p) :
    ‖f p‖ ≤ exp ((10+4*t+l)*H)

lemma Eligible.analytic {H : ℝ} {f : Leaf x} (h : Eligible H f) (p : πpath x y) {w : U A}
    (hw : segment ℝ (y:ℂ) w ⊆ U A) :
    AnalyticAt ℂ (branch f p) (w : ℂ) := by
  refine (h.hol (p.trans (direct y w))).congr ?_
  filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans hw)] with z hz
  rw [branch, branch, trans_assoc, hz]

variable {R k H : ℝ} {t : ℕ} {z : ℕ → U A}

def spanCost (R : ℝ) (t : ℕ) := 10 + 4 * (4*R) + (t+1:ℕ)

lemma Eligible.trail (c : Course R k t z) {f : Leaf (z 0)} (h : Eligible H f) :
    Trail k (spanCost R t * H) t (fun i => z i) (fun i => branch f (path i z)) := by
  refine ⟨fun i hi => ⟨?_, ?_⟩, c.journey.step, fun i hi => ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (Real.exp_pos _).ne']
    intro w hw
    obtain ⟨y,rfl,he,-⟩ := c.disk_edge hi hw
    exact (h.analytic _ he.segment_subset).differentiableAt.differentiableWithinAt
  · intro w hw
    obtain ⟨y,rfl,he,-⟩ := c.disk_edge hi (sphere_subset_closedBall hw)
    rw [branch, toU_coe]
    exact h.growth _ (by linarith [c.pos])
      ((((c.chain.short c.spacing hi).mono c.pos (by linarith [c.pos]) hi).step he).mono_radius
        (by linarith [c.pos]) (by linarith [Real.add_one_le_exp (4*R)]))
  · have hs := (c.chain.edge c.spacing hi).segment_subset
    filter_upwards [(tendsto_toU _).eventually (eventually_direct_trans hs)] with w hw
    rw [branch, path_step, branch, trans_assoc, hw]

lemma tau_good (c : Course R k t z) {p : πpath x y} (hp : Traces p t z)
    {f : Leaf x} (h : Eligible H f) (m : ℕ) (i : Fin m) :
    ‖coeff i.val (germ f p) - ∑ j, tau m t (fun l => (z l : ℂ)) i j *
      coeff j.val (germ f (.refl x))‖ ≤ exp (spanCost R t * H - 100*k*m) := by
  obtain ⟨hx, hy, he⟩ := hp
  subst x y
  simp only [cast_rfl_rfl] at he
  subst p
  simpa only [germ, coeff_taylorSeries, div_eq_inv_mul, tcoeff, smul_eq_mul, path] using
    (h.trail c).acc c.large' m i

end Analytic

section Arithmetic

open Arith IntermediateField

local notation "Q" => ℚ⟮Complex.I⟯

local instance nf : NumberField Q := by
  have : FiniteDimensional ℚ Q := adjoin.finiteDimensional (by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]; exact isIntegral_one.neg)
  exact NumberField.of_module_finite ℚ _

lemma pull {m n : ℕ} {T : Matrix (Fin m) (Fin n) Q} {b : ℝ}
    (h : SmallHeight b T) {K : Subfield qbar} {σ : qbar →+* ℂ} (hK : Complex.I ∈ K.map σ) :
    ∃ T' : Matrix (Fin m) (Fin n) qbar, Cash K (Module.finrank ℚ Q * b) T' ∧
      T'.map σ = T.map (Q).val := by
  have hs : Q ≤ (K.map σ).toIntermediateField (by intro x; simp) :=
    adjoin_simple_le_iff.mpr hK
  let y := fun p : Fin m × Fin n => T p.1 p.2
  choose x hx he using (fun p => show (y p : ℂ) ∈ K.map σ from hs (y p).prop)
  have heq : (fun p => σ (x p)) = (fun p => (Q).val (y p)) := funext he
  have hb : affineHeight x ≤ b := by
    rw [← affineHeight_map σ, heq, affineHeight_map]
    exact h.affineHeight_le
  have hd : jointDegree x ≤ Module.finrank ℚ Q := by
    rw [← jointDegree_map σ, heq, jointDegree_map]
    exact jointDegree_le _
  have hh : Sized x (Module.finrank ℚ Q * b) := by
    have hp : (1 : ℝ) ≤ Module.finrank ℚ Q := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := Q))
    exact ⟨hb.trans (le_mul_of_one_le_left ((affineHeight_nonneg _).trans hb) hp),
      fun v p => (v.abv_le_affineHeight (Set.finite_range x) p).trans
        (Real.exp_le_exp.mpr
          (mul_le_mul (Nat.cast_le.mpr hd) hb (affineHeight_nonneg _) (by positivity)))⟩
  obtain ⟨g,hg,hx'⟩ := Fee.of_sized hh (Set.finite_range _)
  exact ⟨.of (fun i j => x (i,j)),
    ⟨⟨g,hg,fun v i j => hx' v (i,j)⟩, fun i j => hx (i,j)⟩,
    Matrix.ext (fun i j => he (i,j))⟩

lemma recenter (m t : ℕ) {w v : ℕ → ℂ} (z : ℂ) (e : ∀ j, z + w j = v j) :
    tau m t w = tau m t v := by
  induction t generalizing w v with
  | zero => rfl
  | succ t ih =>
    rw [tau_succ, tau_succ, ih (fun j => e (j+1)), ← e 1, ← e 0, add_sub_add_left_eq_sub]

/-- Arithmetic continuation along a fixed path. -/
lemma transporter {A : Finset ℂ} {x : U A} (p : πpath x x) :
    ∃ b : ℝ, 2 ≤ b ∧
    ∀ {K : Subfield qbar} {σ : qbar →+* ℂ}, Complex.I ∈ K.map σ →
    ∀ (L : ℕ) (H : ℝ), 1 ≤ H → L ≤ H →
    ∃ (N : ℕ) (T : Matrix (Fin L) (Fin N) qbar), L ≤ N ∧ N ≤ b * H ∧ Cash K (b * H) T ∧
    ∀ (f : Leaf x), Eligible H f →
    ∀ i : Fin L, ‖coeff i.val (germ f p) -
      ∑ j, (T.map σ) i j * coeff j.val (germ f (.refl x))‖ ≤ exp (-20*H) := by
  have hd : DenseRange (fun v : Q => (x:ℂ) + v) :=
    (Homeomorph.addLeft (x:ℂ)).surjective.denseRange.comp
      (dense_of_I_mem (mem_adjoin_simple_self _ _)).denseRange_val
      (Homeomorph.addLeft _).continuous
  have h0 : (x:ℂ) + ((0 : Q) : ℂ) = x := add_zero _
  obtain ⟨R,hR,h⟩ := ((eventually_ge_atTop 1).and (eventually_tracing hd h0 h0 p)).exists
  let k := overhead (4*R)
  obtain ⟨t,w,-,-,z,hz,hchain,hp⟩ := (h _ (Real.exp_pos (-1000*k))).exists
  have c : Course R k t z := ⟨hR, le_rfl, hchain⟩
  obtain ⟨a,ha,ht⟩ := tau_height t w
  let d := Module.finrank ℚ Q
  let e := spanCost R t
  have he : 1 ≤ e := by unfold e spanCost; linarith
  let b := max 2 (max (2^t * (e+1)) (d*a*(e+1)))
  refine ⟨b, le_max_left .., ?_⟩
  intro K σ hK L H hH hL
  let m := ⌈e*H⌉₊
  have hpos : 0 < H := by linarith
  have hlow := Nat.le_ceil (e*H)
  have hu : m ≤ (e+1) * H := by
    apply (Nat.ceil_lt_add_one (mul_nonneg (by linarith) hpos.le)).le.trans
    linarith
  have hl : H ≤ m := (le_mul_of_one_le_left hpos.le he).trans hlow
  have hm : L ≤ m := Nat.cast_le.mp (hL.trans hl)
  obtain ⟨T,hT,hmap⟩ := pull (ht m) hK
  refine ⟨_, T.submatrix (Fin.castLE hm) id, hm.trans (le_len ..), ?_, ?_, fun f hf i => ?_⟩
  · rw [len_eq]; push_cast
    apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) hpos.le
  · apply (hT.mono _).restrict
    · exact fun i j => Or.inr ⟨_,_,rfl⟩
    · rw [← mul_assoc]
      apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) hpos.le
  · have hT' : T.map σ = tau m t (fun j => (z j : ℂ)) :=
      hmap.trans ((map_tau (Q).val.toRingHom m t w).trans (recenter m t x hz))
    change ‖_ - ∑ j, T.map σ (Fin.castLE hm i) j * _‖ ≤ _
    rw [hT']
    exact (tau_good c hp hf m (Fin.castLE hm i)).trans (Real.exp_le_exp.mpr (by
      linarith only [hlow, hl, hH, le_mul_of_one_le_left (Nat.cast_nonneg m) c.large']))

end Arithmetic

variable {s : Scene} {V H : Type} [Fintype V] [DecidableEq V] [Fintype H]
  {P R : ℝ} {c m L : ℕ}

section Recover

variable {F : Port V H ℂ} (e : Extension P s F)

def leaf (L) (i : V) (j : V × Fin L) : Leaf s.x :=
  fun p => e.wave L p (i,s.first) j

lemma eligible (hP : 1 ≤ P) (hR : 1 ≤ R^c) (hH : Charge H P)
    (hF : LightArch P R c F) (hL : P ≤ L) (i j) :
    Eligible (L * R^c) (leaf e L i j) := by
  refine ⟨fun p => e.wave_hol L p (i,s.first) j, ?_⟩
  intro y t l p ht hp
  have hd : dist (y:ℂ) s.x ≤ exp (t+1) :=
    (dist_le_norm_add_norm ..).trans ((add_le_add hp.target.norm_le hp.source.norm_le).trans
      (by rw [Real.exp_add]; nlinarith [Real.add_one_le_exp 1, Real.exp_pos t]))
  have hp' : √(√P) ≤ L := by
    apply le_trans _ hL
    rw [Real.sqrt_le_left (by linarith)]
    exact (show √P ≤ P by rw [Real.sqrt_le_left (by linarith)]; nlinarith).trans (by nlinarith)
  have hL' : (L : ℝ) ≤ L * R^c := le_mul_of_one_le_right (by positivity) hR
  exact (e.wave_small L hR hF hH ht hp (by linarith) hd (i,s.first) j).trans
    (Real.exp_le_exp.mpr (by nlinarith))

lemma leaf_initial (i : V) (j : V × Fin L) (k) :
    coeff k (germ (leaf e L i j) (.refl _)) =
      tc s.x k (e.start L) (i,s.first) j := by
  unfold germ branch leaf
  simp [tc_apply, Extension.start]

lemma leaf_initial_low (i : V) (j : V × Fin L) (k : Fin L) :
    coeff k.val (germ (leaf e L i j) (.refl _)) =
      dup V (toe L F.d) (i,k) j := by
  rw [leaf_initial, e.start_low]
  simp [dup, Extension.spray]

lemma leaf_initial_high (i : V) (j : V × Fin L) (k : Fin m) :
    coeff (L+k.val) (germ (leaf e L i j) (.refl _)) =
      F.rsp m L (i,k) j := by rw [leaf_initial, e.start_high]

lemma dup_mul_apply {K : Type} (A : Matrix (Fin L) (Fin m) ℂ)
    (B : Matrix (V × Fin m) K ℂ) (i r j) :
    (dup V A * B) (i,r) j = ∑ k, A r k * B (i,k) j := by
  simp [Matrix.mul_apply, dup, Fintype.sum_prod_type_right, one_apply]

open scoped Matrix.Norms.Frobenius

lemma recover {a : ℝ} (γ : πpath s.x s.x) (T : Matrix (Fin L) (Fin (L+m)) ℂ)
    (h : ∀ i j (r : Fin L), ‖coeff r.val (germ (leaf e L i j) γ) -
      ∑ k, T r k * coeff k.val (germ (leaf e L i j) (.refl _))‖ ≤ exp (-20*a))
    (hV : Charge V a) (hL : L ≤ a)
    (p : Program L m L ℂ)
    (hu : p.u = T.submatrix id (Fin.castAdd m))
    (hv : p.v = T.submatrix id (Fin.natAdd L))
    (hw : toe L F.d * p.w = 1) (hwt : MatSmall (2*a) p.w) :
    ‖p.run F - e.target γ ⊗ₖ 1‖ ≤ exp (-L) := by
  let D := toe L F.d
  let M := dup V p.u * dup V D + dup V p.v * F.rsp m L - e.target γ ⊗ₖ D
  have hm : MatSmall (-20*a) M := by
    rintro ⟨i,r⟩ j
    specialize h i j r
    rw [Fin.sum_univ_add] at h
    simp only [Fin.val_castAdd, leaf_initial_low, Fin.val_natAdd,
      leaf_initial_high] at h
    unfold M D
    rw [Matrix.sub_apply, norm_sub_rev, Matrix.add_apply, dup_mul_apply,
      dup_mul_apply, hu, hv, ← e.return_low]
    exact h
  have eqn : M * dup V p.w = p.run F - e.target γ ⊗ₖ 1 := by
    unfold M D
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
      ← dup_mul V (toe _ _), hw]
    unfold Program.run Program.exec dup
    rw [one_kronecker_one, Matrix.mul_one, ← mul_kronecker_mul, Matrix.mul_one, hw]
  have ch := hV.product (.fin hL)
  rw [← eqn]
  exact (ch.frobenius (ch.mul hm (dup_small V hwt))).trans
    (Real.exp_le_exp.mpr (by linarith))

end Recover

lemma inverse {d : PowerSeries qbar} {K : Subfield qbar}
    (h : Prepared K P R c d) (hR : 1 ≤ R^c) (hL : P ≤ L)
    (σ : qbar →+* ℂ) :
    ∃ w, Cash K (2 * (L * R^c)) w ∧ toe L (PowerSeries.map σ d) * w.map σ = 1 := by
  obtain ⟨f,he,hK,h⟩ := h
  refine ⟨toe L f, ?_, ?_⟩
  · obtain ⟨g,hg,hg',hb⟩ := h L
    constructor
    · apply Bill.mono _ (show (P+L)*R^c ≤ _ by nlinarith)
      refine ⟨g, ⟨hg,hg'⟩, fun v i j => ?_⟩
      rw [toe, of_apply, coeff_mul_X_pow']
      split
      · exact hb v () _ (by omega)
      · rw [map_zero]; positivity
    · intro i j
      rw [toe, of_apply, coeff_mul_X_pow']
      split
      · exact hK _
      · exact zero_mem _
  · rw [← toe_map, ← toe_mul, ← map_mul, he, map_one, toe_one]

public theorem AccuracyCore.assemblyStep : AccuracyCore := by
  intro s γ
  obtain ⟨b,hb,h⟩ := transporter γ
  refine ⟨b, by linarith, ?_⟩
  intro P R c hP hR V H _ _ _ hV hH K σ i hσ hi F hF hp e L hL
  have hl : (L:ℝ) ≤ L * R^c := le_mul_of_one_le_right (by positivity) hR
  obtain ⟨N,T,hN,hn,hT,ht⟩ := h (K := K) (σ := σ) ⟨i,hi,hσ⟩ L _ (by linarith) hl
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨w,hw,he⟩ := inverse hp hR hL σ
  let p : Program L m L qbar :=
    ⟨T.submatrix id (Fin.castAdd m), T.submatrix id (Fin.natAdd L), w⟩
  refine ⟨_, _, p, ?_, ?_⟩
  · push_cast at hn
    exact ⟨hT.restrict (fun _ _ => Or.inr ⟨_,_,rfl⟩),
      hT.restrict (fun _ _ => Or.inr ⟨_,_,rfl⟩),
      hw.mono (mul_le_mul_of_nonneg_right hb (by linarith)), by linarith, by linarith⟩
  · rw [← Program.run_map]
    exact recover e γ (T.map σ)
      (fun _ _ => ht _ (eligible e hP hR hH (hF.arch σ) hL _ _))
      (hV.mono (hL.trans hl)) hl _ rfl rfl he (hw.completed none σ)

end OAI.NumberTheory.Transcendence.Exponential.RR.S
