module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint.Scent
import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-!
# Tilt substitution on the annulus passes the motion test
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint

open Spindle Store Studio

variable {p : ℕ} [Fact p.Prime]

open Study

lemma Sample.eventually_dom {a : Gauge p} (s : Sample a) {x} (h : x ∈ s.dom) :
    ∀ᶠ z in x.cn, BLine.pt z ∈ s.dom :=
  mem_comap.mpr ⟨_, s.within.1.mem_nhds h, subset_rfl⟩

lemma Sample.regPoly {a : Gauge p} (s : Sample a) (Q : Polynomial (Fiber p)) :
    s.study.RegOn s.dom (fun z => Q.eval z) := by
  induction Q using Polynomial.induction_on' with
  | add _ _ h k => simp only [Polynomial.eval_add]; exact h.add k
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact (regOn_const c).mul (s.within.2.2.2.pow n)

lemma Sample.regInv {a : Gauge p} (s : Sample a) {f}
    (h : s.study.RegOn s.dom f) {r : ℝ} (hr : 0 < r)
    (k : ∀ z, BLine.pt z ∈ s.dom → r ≤ ‖f z‖) :
    s.study.RegOn s.dom (fun z => (f z)⁻¹) :=
  fun _ g => s.study.germ_inv (s.within.2.2.1 g) (h _ g) _ hr ((s.eventually_dom g).mono k)

lemma gate {δ : ℝ} (g : 0 < δ) (x : unitBall (Fiber p)) :
    ∀ᶠ a : Gauge p in atTop, x ∈ a.samples ∧ pRad p a.accuracy < δ := by
  classical
  obtain ⟨u, rfl⟩ := exists_pRad_eq p g
  filter_upwards [eventually_ge_atTop (⟨{x}, u + 1⟩ : Gauge p)] with a h
  exact ⟨h.1 (Finset.mem_singleton_self x), pRad_lt_pRad.mpr
    (lt_of_lt_of_le (lt_add_one u) h.2)⟩

private def tight (δ : ℝ) (x y : Fiber p) : Prop :=
  ‖y‖ = ‖x‖ ∧ dist y x ≤ δ * ‖x‖

private lemma tight_start {δ : ℝ} (g : δ < 1) {x y : Fiber p}
    (h : ‖x - y‖ < δ*‖x‖) : tight δ x y := by
  rw [norm_sub_rev] at h
  refine ⟨?_, by simpa [dist_eq_norm] using h.le⟩
  have e := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x:=y) (y:= -x) (by
    rw [norm_neg, ←sub_eq_add_neg]
    exact h.trans_le (le_max_of_le_right (mul_le_of_le_one_left (norm_nonneg _) g.le)))
  simpa using e

private lemma tight.inv {δ} {x y : Fiber p} (h : tight δ x y) (k : x ≠ 0) :
    tight δ x⁻¹ y⁻¹ := by
  have r := norm_pos_iff.mpr k
  have u : y ≠ 0 := norm_pos_iff.mp (h.1.symm ▸ r)
  refine ⟨by rw [norm_inv, norm_inv, h.1], ?_⟩
  rw [dist_inv_inv₀ u k, norm_inv, h.1]

  rw [div_le_iff₀ (mul_pos r r), mul_assoc, ← mul_assoc ‖x‖⁻¹,
    inv_mul_cancel₀ r.ne', one_mul]
  exact h.2

lemma Sample.any {a : Gauge p} (s : Sample a) {z} (h : BLine.pt z ∈ s.dom) :
    ∃ j, s.Hit z j :=
  ⟨⟨_, (s.good.moves z (s.within.2.1 h)).norm⟩, h, rfl⟩

private def tracks (δ : ℝ) (x : Fiber p) (a : Gauge p) : Prop :=
  (∀ i j : Stroke p, a.Near i.sub j.sub → tight δ (i.sub x) (j.sub x)) ∧
  ∀ s : Sample a, ∃ f, s.study.RegOn s.dom f ∧
    ∀ z j, s.Hit z j → tight δ (j.sub x) (f z)

private lemma tracks_int {δ : ℝ} (k : 0 < δ) (l : δ < 1) {x : Fiber p}
    (e : x ≠ 0) (h : ‖x‖ ≤ 1) : ∀ᶠ a in atTop, tracks δ x a := by
  filter_upwards [gate (mul_pos k (norm_pos_iff.mpr e)) (⟨x, h⟩ : unitBall (Fiber p))]
    with a g
  constructor
  · intro i j r
    apply tight_start l
    rw [i.iso]
    exact lt_of_le_of_lt (r _ g.1) g.2
  · intro s
    obtain ⟨Q, w⟩ := s.good.poly _ g.1
    refine ⟨_, s.regPoly Q, fun z j b => tight_start l ?_⟩
    rw [j.iso, ←b.2]
    exact lt_of_le_of_lt (w z (s.within.2.1 b.1)) g.2

private lemma tracks_all {δ : ℝ} (k : 0 < δ) (l : δ < 1) {x : Fiber p}
    (e : x ≠ 0) : ∀ᶠ a in atTop, tracks δ x a := by
  rcases le_total ‖x‖ 1 with h | h
  · exact tracks_int k l e h
  have u : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h
  filter_upwards [tracks_int k l (inv_ne_zero e) u] with a r
  have ne (j : Stroke p) : j.sub x⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero e)
  constructor
  · intro i j g
    simpa using (r.1 _ _ g).inv (ne _)
  · intro s
    obtain ⟨f, t, b⟩ := r.2 s
    refine ⟨fun z => (f z)⁻¹, s.regInv t (norm_pos_iff.mpr (inv_ne_zero e)) ?_, ?_⟩
    · intro z hz
      obtain ⟨j, g⟩ := s.any hz
      rw [(b z j g).1, j.iso]
    · intro z j g
      simpa using (b z j g).inv (ne _)

lemma regTeich {a : Gauge p} (s : Sample a) {x : Fiber p} (e : x ≠ 0) {f}
    (h : s.study.RegOn s.dom f) (b : ∀ z, BLine.pt z ∈ s.dom → ‖f z‖ ≤ ‖x‖) :
    s.study.MRegOn s.dom (fun z => Bounded.teich p (f z)) := by
  let g (z) : unitBall (Fiber p) :=
    if k : ‖f z / x‖ ≤ 1 then ⟨_, k⟩ else 0
  have eq (z) (hz : BLine.pt z ∈ s.dom) : (g z).val = f z / x := by
    rw [show g z = ⟨f z / x, by
      rw [mem_unitBall, norm_div]; exact div_le_one_of_le₀ (b _ hz) (norm_nonneg _)⟩ from
      dite_eq_left (show ‖f z / x‖ ≤ 1 from by
        rw [norm_div]; exact div_le_one_of_le₀ (b _ hz) (norm_nonneg _))]
  have k : s.study.RegOn s.dom (fun z => (g z).val) :=
    (h.mul (regOn_const x⁻¹)).congr s.within.2.2.1
      fun _ r => (s.eventually_dom r).mono fun _ hz => (eq _ hz).symm
  refine (MRegOn.atom k.teichmuller (Bounded.teich p x)).congr fun _ r =>
    (s.eventually_dom r).mono fun z hz => ?_
  change (WittVector.teichmuller p (g z)) • _ = _
  rw [Algebra.smul_def]
  change Bounded.of (Laurent.teich p (g z)) * _ = Bounded.teich p (f z)
  rw [Bounded.of_teich, eq _ hz, ←map_mul, div_mul_cancel₀ _ e]

variable [Theory] {d : Deck}

def brush (j : Stroke p) : Bath p d →ₐ[ℚ_[p]] Bath p d :=
  B.map p d.region j.sub fun x => (j.iso x).le

lemma norm_brush (j : Stroke p) (x : Bath p d) : ‖brush j x‖ = ‖x‖ := by
  apply le_antisymm_iff.mpr
  constructor <;> rw [B.norm_le_iff] <;> intro s h
  · rw [brush, B.gauss_map j.iso h]; exact B.gauss_le_norm _ h
  · exact (show B.gauss s x = B.gauss s (brush j x) from (B.gauss_map j.iso h x).symm).le.trans
      (B.gauss_le_norm _ h)

lemma brush_teich (j : Stroke p) (x) : brush j (B.teich p d.region x) =
    B.teich p d.region (j.sub x) := B.map_teich _ (fun h => (d.free h).elim)

private lemma step_teich (d : Deck) {x : Fiber p} (e : x ≠ 0) {ε} (g : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ (j : Stroke p) y, tight δ (j.sub x) y →
      dist (B.teich p d.region y) (brush j (B.teich p d.region x)) ≤ ε := by
  let C := max 1 ‖B.teich p d.region x‖
  have c : 0 < C := lt_of_lt_of_le one_pos (le_max_left ..)
  have t : ContinuousAt (B.teich p d.region : Fiber p → _) 1 :=
    B.continuous_teich.continuousAt
  obtain ⟨r, h, k⟩ := Metric.continuousAt_iff.mp t _ (div_pos g c)
  obtain ⟨δ, a, b⟩ := exists_between (lt_min h one_pos)
  refine ⟨δ, a, (lt_min_iff.mp b).2, fun j y v => ?_⟩
  have ne := (map_ne_zero j.sub).mpr e
  have l : dist (y / j.sub x) 1 ≤ δ := by
    rw [dist_eq_norm, div_sub_one ne, norm_div, div_le_iff₀ (norm_pos_iff.mpr ne)]
    simpa [dist_eq_norm] using v.2
  have u := (k (l.trans_lt (lt_min_iff.mp b).1)).le
  rw [dist_eq_norm, B.teich_one] at u
  have eq : (B.teich p d.region (y / j.sub x) - 1) * brush j (B.teich p d.region x)
      = B.teich p d.region y - brush j (B.teich p d.region x) := by
    rw [brush_teich, sub_mul, one_mul, ←B.teich_mul _ _ (fun h => (d.free h).elim)
      (fun h => (d.free h).elim), div_mul_cancel₀ _ ne]
  rw [dist_eq_norm, ←eq]
  apply (norm_mul_le ..).trans
  rw [norm_brush]
  exact (mul_le_mul_of_nonneg_left (show ‖B.teich p d.region x‖ ≤ C from le_max_right ..)
    (norm_nonneg _)).trans ((le_div_iff₀ c).mp u)

variable [WittData] {U : Set (Stroke p)}

lemma scent_teich (x : Fiber p) :
    Scent U (fun j => brush j (B.teich p d.region x)) := by
  by_cases e : x = 0
  · simp [e]; exact Scent.const _
  refine ⟨⟨_, fun _ _ => (norm_brush ..).le⟩, ?_, ?_⟩
  · intro ε g
    obtain ⟨δ, a, b, k⟩ := step_teich d e g
    filter_upwards [tracks_all a b e] with _ r i _ j _ h
    rw [dist_comm, brush_teich]
    exact k i _ (r.1 i j h)
  · intro ε g
    obtain ⟨δ, a, b, k⟩ := step_teich d e g
    filter_upwards [tracks_all a b e] with _ r s
    obtain ⟨f, h, t⟩ := r.2 s
    refine ⟨_, regTeich s e h ?_, ?_⟩
    · intro z hz
      obtain ⟨j, u⟩ := s.any hz
      rw [(t z j u).1, j.iso]
    · intro z j _ u
      simpa only [load_eq, B.ofBounded_teich] using k j _ (t z j u)

theorem scent_brush (x : Bath p d) : Scent U (fun j => brush j x) := by
  apply Scent.limit
  intro ε g
  obtain ⟨y, r, h⟩ := mem_closure_iff.mp (B.dense_teich x)
    _ Metric.isOpen_ball (Metric.mem_ball_self g)
  refine ⟨fun j => brush j y, ?_, fun j _ => ?_⟩
  · clear r
    rw [SetLike.mem_coe] at h
    induction h using Submodule.span_induction with
    | mem _ k =>
      obtain ⟨_, _, rfl⟩ := k
      exact scent_teich _
    | zero => simp; exact Scent.const _
    | add _ _ _ _ a b => simp only [map_add]; exact a.add b
    | smul c _ _ a =>
      simp only [Algebra.smul_def, map_mul, AlgHom.commutes]
      exact (Scent.const _).mul a
  · simpa [dist_eq_norm, ←map_sub, norm_brush] using (Metric.mem_ball.mp r).le

omit [WittData] in
@[simp] lemma brush_one (x : Bath p d) : brush 1 x = x :=
  B.map_eq_id (fun _ => rfl) x

lemma brush_pour (j : Stroke p) {e} (l : e ≤ d) (x : Bath p d) :
    brush j (pour l x) = pour l (brush j x) :=
  B.map_res _

lemma brush_tendsto (x : Bath p d) : Tendsto (fun j => brush j x) (germ p) (𝓝 x) := by
  simpa using (scent_brush x).tendsto (U:=Set.univ) univ_mem

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint
