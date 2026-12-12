module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.Step
public import OAI.NumberTheory.Transcendence.Curves.RCost.LiftKit
public import OAI.NumberTheory.Transcendence.Curves.RCost.DetCost
public import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit
public import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap
import OAI.NumberTheory.Transcendence.Curves.Taylor.StepClip
import OAI.NumberTheory.Transcendence.Curves.Taylor.StepLens
import OAI.NumberTheory.Transcendence.Curves.Taylor.Change
import OAI.NumberTheory.Transcendence.Curves.RCost.Wjets
import OAI.NumberTheory.Transcendence.Curves.Paths.Monodromy
import OAI.NumberTheory.Transcendence.Curves.Taylor.Analytic
import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry
import OAI.NumberTheory.Transcendence.Curves.Continuation.Display
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
import OAI.NumberTheory.Transcendence.MatrixApprox.Coords
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Low-height sheet step: completion

A Lens gives a Display via ordinary monodromy. The scan jets are ordinary
section jets, so with sheet gauges the one-step full matrix solves exactly
the same section relation used for clipping. Therefore it recovers the
low-height step up to low rank.

At disk places, use small lifts as sections in the same relation,
with tail estimate by Cauchy.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Step

open Matrix MatrixApprox Filter Continuation Kernel
open scoped Classical Kronecker Topology

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
    {ρ : k →+* qbar} {x y : qbar}

section Labels

variable {K : Type} [Field K] {σ : qbar →+* K} {M : Line K} {B : Cover M}

def labels (A : Cover L) (ρ : k →+* qbar) (x : qbar) :
    A.Fiber ρ x ≃ (A.map ρ).Fiber (.id qbar) x :=
  ((A.change ρ).fiber (.id qbar) x).symm

def sheets (e : Change σ (A.map ρ) B) {z : K} (hx : σ x = z) :
    A.Fiber ρ x ≃ B.Fiber (.id K) z :=
  (A.mapFiberOf σ rfl hx).trans ((e.comp (A.change ρ)).fiber (.id K) z).symm

theorem D_eq {φ : k →+* K} (h : Line.Change φ L M) : D M = D L := by
  rw [D, D, h.d, Polynomial.natDegree_map]

variable (e : Change σ (A.map ρ) B) {z w : K} (hx : σ x = z) (hy : σ y = w)

lemma eval_sheets (p : A.Fiber ρ x) (a : A.map ρ) :
    (sheets e hx p).val (e a) = σ ((labels A ρ x p).val a) := by
  induction a using (A.change ρ).induction with
  | add => simp_all only [map_add]
  | smul =>
    rw [e.smul, Sol.map_smul, RingHom.id_apply, Sol.map_smul, RingHom.id_apply, map_mul,
        ← Change.comp_apply, sheets, Equiv.trans_apply, Change.fiber_symm_apply,
        Change.pt_symm_apply, mapFiberOf_apply, labels, Change.fiber_symm_apply,
        Change.pt_symm_apply]

lemma jets_sheets {n : ℕ} (a) (p) (i : Fin n) :
    B.jets z n (e a) (sheets e hx p, i) = σ ((A.map ρ).jets x n a (labels A ρ x p, i)) := by
  simp only [jets_apply, coeff_taylor, e.hasse_map, eval_sheets]

theorem Almost.baseChange {m : ℕ} {S : StepMat A ρ x y m} {r : ℝ}
    (h : Almost (labels A ρ x) (labels A ρ y) r S) :
    Almost (sheets e hx) (sheets e hy) r (S.map σ) := by
  obtain ⟨T,hT,h'⟩ := h
  refine ⟨T.map σ, fun i => ?_, ?_⟩
  · obtain ⟨a,ha,hx,hy⟩ := hT i
    refine ⟨e a, by rwa [e.W_iff, D_eq e.line], fun j => ?_, fun j => ?_⟩
    · rw [jets_sheets, hx, apply_ite σ, map_zero, map_one]
    · rw [jets_sheets, hy, Matrix.map_apply]
  · rw [← Matrix.map_sub σ (_root_.map_sub σ)]
    exact h'.map σ

end Labels

section Display
variable {P : Finset ℂ} {ι : U P → Type*} {S : Type*}
    [∀ z, Fintype (ι z)] [∀ z, DecidableEq (ι z)] [Fintype S]
    (d : Display ι S)

/-- A display is sound if, instead of propagating columns forward,
the rows propagated backward are analytic. -/
lemma display_sound_rev
    (hr : ∀ z, d.move (.refl z) = 1)
    (ht : ∀ {z w u} (p : πpath z w) (q : πpath w u), d.move (p.trans q) = d.move q * d.move p)
    (ha : ∀ z i j, AnalyticAt ℂ (fun t =>
      (d.move (direct (toU _ t) z) * d.read (toU _ t)) i j) (z : ℂ)) :
    d.Sound := by
  refine ⟨hr,@ht,fun z i j => ?_⟩
  have inv (u v) : d.paint (direct u v) * d.paint (direct v u) = 1 := by
    rw [Display.paint, Display.paint, ← Coord.change_mul, ← ht, ← direct_symm u,
      Path.Homotopic.Quotient.symm_trans, hr, Coord.change_one]
  let g (t : ℂ) : GL S ℂ :=
    ⟨d.paint (direct (toU _ t) z), d.paint (direct z (toU _ t)), inv .., inv ..⟩
  have ag (i j) : AnalyticAt ℂ (fun t => (g t).val i j) (z : ℂ) := by
    simp only [g, Display.paint, Coord.change, Matrix.mul_assoc]
    exact analyticAt_matrix_mul (fun _ => d.write z) _ (fun _ _ => analyticAt_const) (ha _) ..
  simp_rw [← Display.paint_write]
  exact analyticAt_matrix_mul _ (fun _ => d.write z) (analyticAt_GL_inv g ag)
    (fun _ _ => analyticAt_const) ..

lemma left [DecidableEq S] (s : System P S) (z : U P) :
    s.I z * s.H z = 1 := by
  refine Matrix.ext fun i j => ?_
  calc
    _ = taylorSeries z (fun t => (s.T (direct (toU _ t) z) *
            s.T (direct z (toU _ t))) i j) := by
      simp only [Matrix.mul_apply]
      rw [taylorSeries_fun_sum]
      · exact Finset.sum_congr rfl fun k _ =>
          (taylorSeries_fun_mul (s.analytic_rev ..) (s.analytic ..)).symm
      · exact fun _ _ => (s.analytic_rev ..).mul (s.analytic ..)
    _ = _ := by
      simp_rw [← s.trans, ← direct_symm z, Path.Homotopic.Quotient.trans_symm,
        s.refl, taylorSeries_const, Matrix.one_apply]
      split <;> simp

lemma scan_page {z : U P} (h : d.Sound) {I : Type*} [DecidableEq I]
    (u : I → ι z) (hu : Function.Injective u) :
    d.scan u * d.page u = 1 := by
  rw [← h.mul_I, ← h.H_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (h.system.I z),
    left, Matrix.one_mul, ← Matrix.map_mul]
  have hd : d.out u * d.ins u = 1 := by
    change (d.read z * d.write z).submatrix u u = _
    simp [Display.read, Display.write, submatrix_one _ hu]
  simp [hd]

end Display

section Reconstruction
open PowerSeries
variable {S I J : Type} [Fintype S] {m n : ℕ}
    (z : k) (a : S → A) (F : Matrix (S × Fin n) I k)

/-- Produce sections realizing the one-step relation, by forming a linear
combination of a fixed list of short sections with polynomial coefficients. -/
def cook (i : I) : A :=
  ∑ j, F j i • (a j.1 * (A.t - algebraMap k A z) ^ j.2.val)

lemma cook_mem (ha : ∀ j, a j ∈ A.W (D L)) (i : I) :
    cook z a F i ∈ A.W (D L + (n : ℤ)) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (mul_mem_W (ha j.1)
      (A.W_mono (Int.ofNat_le.mpr j.2.isLt.le) (A.shift_mem z j.2.val)))

variable {w : k}

lemma coef (p : A.Fiber (.id k) w) (i : Fin m) (j : Fin n) :
    coeff i (A.taylor p.val ((A.t - algebraMap k A z) ^ j.val)) =
      translateMat m n (w-z) i j := by
  rw [map_pow, map_sub, taylor_t, p.property, taylor_algebraMap, RingHom.id_apply,
    translateMat, of_apply, ← Polynomial.coeff_coe, Polynomial.taylor_X_pow]
  simp [add_comm, add_sub_assoc]

lemma cook_jets [DecidableEq S] (v : J ≃ A.Fiber (.id k) w)
    (H : Matrix J S (PowerSeries k))
    (h : ∀ i j, H i j = A.taylor (v i).val (a j))
    (i : I) (j : J × Fin m) :
    A.jets w m (cook z a F i) (v j.1, j.2) =
      (jetMat m H * ((1 : Matrix S S k) ⊗ₖ translateMat m n (w-z)) * F) j i := by
  rw [cook, map_sum, Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  rw [jets_apply, map_mul, coeff_mul_jet, Matrix.mul_apply, Fintype.sum_prod_type_right]
  simp_rw [coef]
  simp [jetMat_apply', kroneckerMap_apply, one_apply, h]

end Reconstruction

section Arch
variable {φ : k →+* ℂ} {M : Line ℂ} {B : Cover M}

section
variable {z w : U (L.poles φ)} (e : Change φ A B)

abbrev Fiber (B : Cover M) (t : ℂ) := B.Fiber (.id ℂ) t

lemma regular (z : U (L.poles φ)) (h : Line.Change φ L M) : M.d.eval z.val ≠ 0 := by
  rw [Polynomial.eval, h.eval₂_d]
  exact fun hw => z.property ((L.mem_poles φ z).mpr hw)

def spin (p : πpath z w) : Fiber B z ≃ Fiber B w :=
  (e.fiber (.id ℂ) z).trans <|
    (A.monodromy p).trans (e.fiber (.id ℂ) w).symm

lemma spin_symm (p : πpath z w) : spin e p.symm = (spin e p).symm := by
  rw [spin, monodromy_symm]
  rfl

/-- The moved sheet. -/
def leaf (u : Fiber B z) (t : ℂ) : B.Pt (.id ℂ) :=
  (spin e (direct z (toU _ t)) u).val

lemma leaf_z (u : Fiber B z) : ∀ᶠ t in 𝓝 (z : ℂ), B.z (leaf e u t) = t := by
  filter_upwards [(isOpen_U _).mem_nhds z.property] with t ht
  rw [leaf, toU_of_mem ht]
  exact (spin e (direct z ⟨t,ht⟩) u).property

lemma leaf_self (u : Fiber B z) : leaf e u z = u.val := by
  rw [leaf, toU_coe]
  simp [spin]

lemma leaf_analytic (u : Fiber B z) (a : B) :
    AnalyticAt ℂ (fun t => leaf e u t a) (z : ℂ) := by
  induction a using e.induction with
  | add _ _ h h' =>
    simp_rw [map_add]
    exact h.add h'
  | smul =>
    conv => arg 2; ext; rw [Sol.map_smul, leaf, spin, Equiv.trans_apply, Equiv.trans_apply,
      Change.fiber_symm_apply, Change.pt_symm_apply]
    exact analyticAt_const.mul (monodromy_analytic ..)

variable (f : Lens B)

abbrev Slot (f : Lens B) (z : ℂ) := Fiber B z ⊕ Fin f.m

def perm (p : πpath z w) : Slot f z ≃ Slot f w :=
  (spin e p).sumCongr (Equiv.refl _)

def disp : Display (fun z : U (L.poles φ) => Slot f z) (Fin f.n) where
  chart z := f.chart z (regular z e.line)
  move p := basisMap ℂ (perm e f p)

lemma line (z w : U (L.poles φ)) (i j) :
    ((disp e f).move (direct w z) * (disp e f).read w) i j =
      (f.chart w (regular w e.line)).inv (perm e f (direct z w) i) j := by
  rw [disp, ← direct_symm z]
  simp [Display.read, basisMap_mul, perm, spin_symm]

variable {f} {c : ℝ} (h : f.Sound c)

include h in
lemma sound : (disp e f).Sound := by
  apply display_sound_rev
  · intro z
    simp only [disp, ← basisMap_id]
    congr 1
    funext i
    cases i <;> simp [perm,spin]
  · intro z w v p q
    simp only [disp, ← basisMap_comp]
    congr 1
    funext i
    cases i <;> simp [perm,spin]
  · intro z i j
    cases i with
    | inl u =>
      simp_rw [line, perm, Equiv.sumCongr_apply, Sum.map_inl, h.sheet]
      exact leaf_analytic ..
    | inr u =>
      refine (h.analytic u j z).congr ?_
      filter_upwards [(isOpen_U _).mem_nhds z.property] with t ht
      rw [line, perm, Equiv.sumCongr_apply, Sum.map_inr, h.aux, toU_of_mem ht]
      rfl

variable {I J : Type}

include h in
lemma scan (u : I ≃ Fiber B z) (i j) :
    (disp e f).scan (x := z) (Sum.inl ∘ u) i j =
      B.taylor (u i).val (f.sectionAt j) := by
  rw [Display.scan, of_apply]
  simp_rw [line, Function.comp_apply, perm, Equiv.sumCongr_apply, Sum.map_inl, h.sheet]
  simpa only [leaf_self] using!
    taylorSeries_eq_taylor B (leaf_z e (u i)) (leaf_analytic e (u i)) (f.sectionAt j)

lemma rel (z : ℕ → U (L.poles φ)) (u : I ≃ Fiber B (z 0)) (v : J ≃ Fiber B (z 1)) (m : ℕ) :
    Rel u v ((sound e h).system.fullG m 1 z
      ((disp e f).ins (x := z 0) (Sum.inl ∘ u))
      ((disp e f).out (x := z 1) (Sum.inl ∘ v))) := by
  rw [(sound e h).fullG _ _ _ _ _ rfl rfl]
  intro i
  let F := jetMat (len m 1) ((disp e f).page (x := z 0) (Sum.inl ∘ u))
  refine ⟨cook (z 0).val f.sectionAt F i,
    cook_mem _ _ _ (by simpa [D] using h.mem) i, fun j => ?_, fun j => ?_⟩
  · rw [cook_jets _ _ _ u _ (scan e h u), sub_self, translateMat_zero, one_kronecker_one,
      Matrix.mul_one, ← jetMat_mul, scan_page _ (sound e h) _ (Sum.inl_injective.comp u.injective),
      jetMat_one, Matrix.one_apply]
  · rw [cook_jets _ _ _ v _ (scan e h v)]
    rw [tau, tau]; erw [Matrix.one_mul]
    rfl

open Real (exp log)

include h in
lemma small {R : ℝ} (hR : 0 ≤ R) (hz : InCore (exp R) z) :
    ((disp e f).chart z).Small (c * (log (B.deg + 2) + R)) := by
  apply h.small _ _ R hR hz.norm_le
  intro w hw
  have : w ∈ U (L.poles φ) :=
    hz.ball_subset (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  exact regular ⟨w,this⟩ e.line

lemma log_nn (n : ℕ) : 0 ≤ log (n+2) := Real.log_nonneg (by linarith)

include e h in
lemma log_slots (z : U (L.poles φ)) :
    log (Fintype.card (Slot f z)) ≤ ((D M:ℝ) + 1) * log (B.deg + 2) := by
  have card : Fintype.card (Slot f z) = f.n :=
    ((disp e f).chart z).card.symm.trans (Fintype.card_fin _)
  have hn : f.n ≤ (B.deg + 2) ^ (1 + D M) := by
    rw [pow_add, pow_one]
    exact h.small_n.trans (Nat.mul_le_mul (by omega)
      ((show D M + 1 ≤ 2 ^ D M from Nat.lt_two_pow_self).trans
       (Nat.pow_le_pow_left (by omega) _)))
  rw [card]
  rcases f.n.eq_zero_or_pos with h0|hp
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (log_nn _)
  · apply (Real.log_le_log (by positivity)
      (show (f.n:ℝ) ≤ (B.deg + 2) ^ (1 + D M) by exact_mod_cast hn)).trans
    rw [Real.log_pow]
    push_cast
    rw [add_comm 1]

lemma transport {C R : ℝ} (hC : 2*c + (D M + 1 : ℝ) ≤ C) (hR : 0 ≤ R)
    (hz : InCore (exp R) z) (hw : InCore (exp R) w) (p : πpath z w) :
    MatSmall (C * (log (B.deg + 2) + R)) ((sound e h).system.T p) := by
  change MatSmall _ ((disp e f).write w * basisMap ℂ (perm e f p) * (disp e f).read z)
  rw [Matrix.mul_assoc, basisMap_mul]
  refine ((small e h hR hw).1.mul ((small e h hR hz).2.submatrix _ _)).mono ?_
  calc
    _ ≤ (2*c + (D M + 1 : ℝ)) * (log (B.deg + 2) + R) := by
      nlinarith only [log_slots e h w, mul_nonneg (show 0 ≤ (D M + 1 : ℝ) by positivity) hR]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (add_nonneg (log_nn _) hR)

end

open Real (exp log)
def buffered (P : Finset ℂ) (t : ℂ) (R : ℝ) : Prop :=
  ∀ z : U P, t = z → InCore (exp R) z

lemma eventually_buffered (P : Finset ℂ) (t : ℂ) :
    ∀ᶠ R in atTop, buffered P t R := by
  by_cases ht : t ∈ U P
  · filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_inCore (A := P) ⟨t,ht⟩)]
      with R hR z hz
    subst t
    exact hR
  · exact Eventually.of_forall fun R z hz => (ht (hz ▸ z.property)).elim

def viable (M : Line ℂ) (t u : ℂ) (C : ℝ) : Prop :=
  ∃ c R, 0 ≤ R ∧ buffered (M.poles (.id ℂ)) t R ∧ buffered (M.poles (.id ℂ)) u R ∧
    2*c + (D M + 1 : ℝ) ≤ C ∧ D M + (1:ℝ) ≤ C ∧
    (∀ n : ℕ, c * (log (n + 2) + R) ≤ C * log (n + 2)) ∧
    ∀ B : Cover M, ∃ f : Lens B, f.Sound c

lemma eventually_viable [SpectralKit] [LiftKit] (M : Line ℂ) (t u : ℂ) :
    ∀ᶠ C in atTop, viable M t u C := by
  obtain ⟨c,hc,hb⟩ := Lens.supply M
  let P := M.poles (.id ℂ)
  obtain ⟨R,⟨hR,ht⟩,hu⟩ :=
    (((eventually_ge_atTop 0).and (eventually_buffered P t)).and (eventually_buffered P u)).exists
  filter_upwards [eventually_ge_atTop (2*c + (D M + 1:ℝ)),
    eventually_ge_atTop (c + c*R/log 2)] with C h₁ h₂
  refine ⟨c,R,hR,ht,hu,h₁,by linarith only [hc,h₁], fun n => ?_,hb⟩
  rw [mul_add, ← le_sub_iff_add_le', ← sub_mul]
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  rw [← le_sub_iff_add_le', div_le_iff₀ hp] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) (by linarith))
    (by linarith))

lemma spin_sheets {σ : qbar →+* ℂ} (e : Change σ (A.map ρ) B)
    (hc : IsCoveringMap (A.proj (σ.comp ρ))) {z w : U (L.poles (σ.comp ρ))}
    (hx : σ x = z) (hy : σ y = w) (p : πpath z w) (j : A.Fiber ρ x) :
    spin (e.comp (A.change ρ)) p (sheets e hx j) =
      sheets e hy (stepPerm hc rfl hx hy p j) := by
  simp only [spin, sheets, stepPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

lemma model {m : ℕ} {S : StepMat A ρ x y m} {C r : ℝ}
    (h : Almost (labels A ρ x) (labels A ρ y) (A.deg * r) S)
    (σ : qbar →+* ℂ) (hc : IsCoveringMap (A.proj φ)) (hσ : σ.comp ρ = φ)
    (z : ℕ → U (L.poles φ)) (hx : σ x = z 0) (hy : σ y = z 1)
    (e : Change σ (A.map ρ) B) (hv : viable M (σ x) (σ y) C) :
    StepModel S (A.deg * (C + r)) C σ hc hσ z hx hy := by
  subst φ
  obtain ⟨c,R,hR,h₀,h₁,hc',hD,hlog,hb⟩ := hv
  let v := e.comp (A.change ρ)
  rw [v.line.poles, RingHom.id_comp] at h₀ h₁
  obtain ⟨f,hf⟩ := hb B
  refine ⟨f.n, (sound v hf).system,
    (disp v f).ins (x := z 0) (Sum.inl ∘ sheets e hx),
    (disp v f).out (x := z 1) (Sum.inl ∘ sheets e hy), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← v.deg, mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity))
    exact_mod_cast hf.small_n
  · intro p i j
    change ((disp v f).out _ * (disp v f).paint p * (disp v f).ins _) _ _ = _
    rw [Display.out_paint_ins]
    simp only [disp, submatrix_apply, Function.comp_apply, basisMap_apply, perm,
      Equiv.sumCongr_apply, Sum.map_inl, v, spin_sheets e hc hx hy, Sum.inl.injEq,
      Equiv.apply_eq_iff_eq]
    simp [eq_comm]
  · rw [← v.deg]
    exact ((small v hf hR (h₀ _ hx)).1.mono (hlog _)).submatrix _ _
  · rw [← v.deg]
    exact ((small v hf hR (h₁ _ hy)).2.mono (hlog _)).submatrix _ _
  · rw [← v.deg]
    exact fun _ => transport v hf hc'
  · refine ((h.baseChange e hx hy).rank (rel v hf z _ _ m) (regular _ v.line)).mono ?_
    rw [v.deg, add_comm, ← mul_add]
    gcongr

open Arith

lemma finite_images {ι : Type} (t : ι → qbar) (ht : (Set.range t).Finite) :
    (Set.range fun σ : qbar →+* ℂ => fun i => σ (t i)).Finite := by
  have := numberField_jointField ht
  refine (Set.finite_range fun τ : jointField t →+* ℂ => fun i =>
    τ ⟨t i, mem_jointField t i⟩).subset ?_
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ.comp (jointField t).val.toRingHom,rfl⟩

lemma finite_conj (x : qbar) :
    (Set.range fun σ : qbar →+* ℂ => σ x).Finite := by
  refine ((finite_images (fun _ : Unit => x) (Set.finite_range _)).image (· ())).subset ?_
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,⟨σ,rfl⟩,rfl⟩

lemma finite_lines (P : Line qbar) :
    (Set.range fun σ : qbar →+* ℂ => P.map σ).Finite := by
  refine Set.Finite.of_finite_image (f := fun L n => L.d.coeff n) ?_
    (fun _ _ _ _ h => Line.ext (Polynomial.ext (congrFun h)))
  refine (finite_images P.d.coeff P.d.finite_range_coeff).subset ?_
  rintro _ ⟨_,⟨σ,rfl⟩,rfl⟩
  exact ⟨σ,funext fun n => (Polynomial.coeff_map ..).symm⟩

theorem arch [SpectralKit] [LiftKit] (L : Line k) (ρ : k →+* qbar) (x y : qbar) :
    ∀ᶠ C in atTop, ∀ {A : Cover L} {m : ℕ} {S : StepMat A ρ x y m} {r : ℝ},
      Almost (labels A ρ x) (labels A ρ y) (A.deg * r) S →
      ∀ (σ : qbar →+* ℂ) {φ : k →+* ℂ} (hc : IsCoveringMap (A.proj φ)) (hσ : σ.comp ρ = φ)
        (z : ℕ → U (L.poles φ)) (hx : σ x = z 0) (hy : σ y = z 1),
        StepModel S (A.deg * (C + r)) C σ hc hσ z hx hy := by
  have h : ∀ᶠ C in atTop,
      ∀ M ∈ Set.range (fun σ : qbar →+* ℂ => (L.map ρ).map σ),
      ∀ t ∈ Set.range (fun σ : qbar →+* ℂ => σ x),
      ∀ u ∈ Set.range (fun σ : qbar →+* ℂ => σ y),
      viable M t u C :=
    (finite_lines _).eventually_all.mpr fun _ _ =>
      (finite_conj _).eventually_all.mpr fun _ _ =>
        (finite_conj _).eventually_all.mpr fun _ _ => eventually_viable ..
  filter_upwards [h] with C hC A m S r h σ φ hc hσ z hx hy
  exact model h σ hc hσ z hx hy ((A.map ρ).change σ)
    (hC _ ⟨σ,rfl⟩ _ ⟨σ,rfl⟩ _ ⟨σ,rfl⟩)

end Arch

section FinitePlace
open Real (exp)
variable {Ω : Type} [NontriviallyNormedField Ω]
    {M : Line Ω} {B : Cover M}

lemma match_up {φ : k →+* Ω} (e : Change φ A B) {z w : Ω}
    {p : A.Fiber φ z} {q : A.Fiber φ w} (h : A.DiskMatch p q) :
    B.DiskMatch ((e.fiber (.id Ω) z).symm p) ((e.fiber (.id Ω) w).symm q) := by
  intro a
  simp only [coeff_taylor]
  induction a using e.induction with
  | add _ _ h₁ h₂ =>
    simp only [map_add, add_mul]
    exact h₁.add h₂
  | smul c a =>
    simp only [map_smul, Sol.map_smul, e.hasse_map,
      e.fiber_symm_apply, e.pt_symm_apply, mul_assoc]
    simpa only [coeff_taylor] using (h a).mul_left _

lemma match_sheets {σ : qbar →+* Ω} (e : Change σ (A.map ρ) B)
    {g : A.Fiber ρ x ≃ A.Fiber ρ y} (h : A.IsDiskEquiv σ g) (p : A.Fiber ρ x) :
    B.DiskMatch (sheets e rfl p) (sheets e rfl (g p)) :=
  match_up (e.comp (A.change ρ)) (h p)

open PowerSeries
variable [IsUltrametricDist Ω] [CharZero Ω]
    {z w : Ω} {t : ℝ} {m : ℕ}

/-- The same technique as in TateJet.error; here coefficients need not tend to 0. -/
lemma tail (ht : 0 < t) (hw : ‖w - z‖ ≤ exp (-t))
    {p : B.Fiber (.id Ω) z} {q : B.Fiber (.id Ω) w} (hp : B.DiskMatch p q)
    (a : B) (ha : ∀ i, ‖coeff i (B.taylor p.val a)‖ ≤ 1) (i : Fin m) :
    ‖B.jets w m a (q,i) -
      ∑ j, translateMat m (len m 1) (w-z) i j * B.jets z (len m 1) a (p,j)‖ ≤ exp (-t * m) := by
  simp only [translateMat_apply, jets_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (j.choose i.val : Ω) * (w-z)^(j-i.val) * coeff j (B.taylor p.val a)),
    ← ((hasSum_nat_add_iff' _).mpr (hp.coeff_shift a i)).tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro j
  rw [norm_mul, norm_mul, norm_pow]
  apply (mul_le_of_le_one_right (by positivity) (ha _)).trans
  apply (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)).trans
  apply (pow_le_pow_left₀ (by positivity) hw _).trans
  rw [mul_comm (-t), Real.exp_nat_mul]
  apply pow_le_pow_of_le_one (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  simp only [len]
  omega

variable [IsAlgClosed Ω] [LiftKit] [SpectralKit]
    {I J : Type}

lemma column {g : ℕ} (hg : B.SplittingBudget g) (hu : ‖(g : Ω)‖ = 1)
    (hz : ‖z‖ ≤ 1) (hd : ∀ z', ‖z' - z‖ < 1 → M.d.eval z' ≠ 0)
    (u : I ≃ B.Fiber (.id Ω) z) {n : ℕ} (i : I × Fin n) :
    ∃ a ∈ B.W (D M + (n : ℤ)),
      (∀ j : I × Fin n, B.jets z n a (u j.1, j.2) = if j = i then 1 else 0) ∧
      (∀ j : I, ∀ k, ‖coeff k (B.taylor (u j).val a)‖ ≤ 1) := by
  obtain ⟨a,ha,hj,h⟩ := LiftKit.finite B (.id Ω) hg hu (c := z) hz hd n
    (fun j => if (u.symm j.1, j.2) = i then 1 else 0)
    (fun _ => by split <;> simp)
  refine ⟨a, B.W_mono ?_ ha, ?_, fun j k => ?_⟩
  · unfold D; omega
  · simp [hj]
  have h' : ∀ p : B.Pt (.id Ω), ‖B.z p - z‖ < 1 → ‖p a‖ ≤ 1 := by
    intro p hp
    refine (le_spectral ha.1 p ?_).trans h
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.le hz)
  simpa [hu] using
    (SpectralKit.diskFinite B (.id Ω) hg zero_lt_one hd).cauchy zero_le_one h' (u j) k

lemma disk_solution [DecidableEq J]
    {g : ℕ} (hg : B.SplittingBudget g) (hu : ‖(g : Ω)‖ = 1)
    (hz : ‖z‖ ≤ 1) (hd : ∀ z', ‖z' - z‖ < 1 → M.d.eval z' ≠ 0)
    (ht : 0 < t) (hw : ‖w - z‖ ≤ exp (-t))
    {u : I ≃ B.Fiber (.id Ω) z} {v : J ≃ B.Fiber (.id Ω) w} (f : I ≃ J)
    (h : ∀ p, B.DiskMatch (u p) (v (f p))) :
    ∃ S, Rel u v S ∧ MatSmall (-t * m)
      (S - (Matrix.of fun i j => if f j = i then 1 else 0) ⊗ₖ
        translateMat m (len m 1) (w-z)) := by
  choose a ha hj hc using column hg hu hz hd u (n := len m 1)
  refine ⟨.of fun i j => B.jets w m (a j) (v i.1, i.2),
    fun j => ⟨a j, ha j, hj j, fun _ => rfl⟩, ?_⟩
  rintro ⟨i,r⟩ ⟨j,s⟩
  obtain ⟨p,rfl⟩ := f.surjective i
  simp only [Matrix.sub_apply, of_apply, kroneckerMap_apply, Equiv.apply_eq_iff_eq]
  have ht' := tail ht hw (h p) _ (hc (j,s) p) r
  simp_rw [show ∀ l, _ from fun l => hj (j,s) (p,l)] at ht'
  by_cases hp : p = j
  · subst p; simpa using ht'
  simpa [hp,Ne.symm hp] using ht'

lemma disk {T : Cover (L.map ρ)} (hs : (A.map ρ).SplitBy T) (hT : T.Regular)
    {S : StepMat A ρ x y m} {r C : ℝ} (hC : D L + (1:ℝ) ≤ C)
    (h : Almost (labels A ρ x) (labels A ρ y) (A.deg * r) S)
    {σ : qbar →+* Ω} {f : A.Fiber ρ x ≃ A.Fiber ρ y} (hf : A.IsDiskEquiv σ f)
    (hg : ‖(T.deg : Ω)‖ = 1) (hx : ‖σ x‖ ≤ 1)
    (hd : ∀ z, ‖z - σ x‖ < 1 → L.d.eval₂ (σ.comp ρ) z ≠ 0)
    (ht : 0 < t) (hy : ‖σ y - σ x‖ ≤ exp (-t)) :
    Near (A.deg * (C + r)) (-t * m) (S.map σ)
      ((Matrix.of fun i j => if f j = i then 1 else 0) ⊗ₖ
        translateMat m (len m 1) (σ y - σ x)) := by
  let e := (A.map ρ).change σ
  let v := e.comp (A.change ρ)
  rw [← RingHom.id_comp (σ.comp ρ)] at hd
  simp_rw [← v.line.eval₂_d] at hd
  rw [← deg_map T σ] at hg
  obtain ⟨R,hr,hm⟩ := disk_solution (m := m) ((hs.map σ).budget (hT.map σ)) hg hx hd ht hy f
    (match_sheets e hf)
  refine ⟨_, ((h.baseChange e rfl rfl).rank hr (hd _ (by simp))).mono ?_, ?_⟩
  · rw [v.deg, D_eq v.line, add_comm, ← mul_add]; gcongr
  · rwa [sub_sub_sub_cancel_left]

end FinitePlace

def ready (L : Line k) (ρ : k →+* qbar) (x y : qbar) (C : ℝ) : Prop :=
  L.d.eval₂ ρ x ≠ 0 → L.d.eval₂ ρ y ≠ 0 →
  ∀ {A : Cover L} {T : Cover (L.map ρ)},
    0 < A.deg → (A.map ρ).SplitBy T → T.Regular →
    ∀ (m : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ S : StepMat A ρ x y m, GoodStep S T.deg (A.deg * (C + ε * m))
      (C * m * Real.log (A.deg + T.deg + 2) / ε) C

theorem eventual [WindowKit] [SpectralKit] [LiftKit] [RCost.DetCost]
    [Arith.Gauge.AbsoluteClip.{0,0,0}]
    (L : Line k) (ρ : k →+* qbar) (x y : qbar) :
    ∀ᶠ C in atTop, ready L ρ x y C := by
  unfold ready
  rw [eventually_all]
  intro hx
  rw [eventually_all]
  intro hy
  rw [← Polynomial.eval_map] at hx hy
  obtain ⟨B,h⟩ := cheap (L.map ρ) x y hx hy
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (D L + (1:ℝ)),
    arch L ρ x y] with C hc hd ha A T hA hs hT m hm ε hε hε'
  obtain ⟨S,hr,hb⟩ := h (by rwa [deg_map]) hs hT (labels ..) (labels ..) m hm ε hε hε'
  rw [deg_map] at hr hb
  refine ⟨S,hb.trans ?_, ha hr, fun hf hg hz hw _ ht => disk hs hT hd hr hf hg hz hw ht⟩
  gcongr
  exact Real.log_nonneg (by linarith)

public theorem assemblyStep [WindowKit] [SpectralKit] [LiftKit] [RCost.DetCost]
    [Arith.Gauge.AbsoluteClip.{0,0,0}] : StepKit where
  steps L ρ Z := by
    have e : ∀ᶠ C in atTop, ∀ x ∈ Z, ∀ y ∈ Z, ready L ρ x y C :=
      Z.finite_toSet.eventually_all.mpr fun _ _ =>
        Z.finite_toSet.eventually_all.mpr fun _ _ => eventual ..
    obtain ⟨C,hC,h⟩ := ((eventually_ge_atTop 1).and e).exists
    exact ⟨C,hC, fun hA hs hT x hx h₀ y hy h₁ => h x hx y hy h₀ h₁ hA hs hT⟩

end OAI.NumberTheory.Transcendence.Curves.Cover.Step
