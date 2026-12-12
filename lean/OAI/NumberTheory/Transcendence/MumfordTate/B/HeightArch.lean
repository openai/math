module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightShort
import OAI.NumberTheory.Transcendence.MumfordTate.L.ChartsAPI
import OAI.NumberTheory.Transcendence.MumfordTate.L.CuspDisk
import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Archimedean packet estimate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves RCost L Deep
open scoped Matrix Kronecker Polynomial PowerSeries

variable {T F U Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh]
  {C : Core T F} {p m l : ℕ} [Fact p.Prime] {s t : Shape}

namespace ArchProbe

open Metric

lemma coeff_bound {r B : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    (h : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → ∃ v, HasSum (fun n => a n * z^n) v ∧ ‖v‖ ≤ B)
    (i : ℕ) : ‖a i‖ ≤ B / (r/2)^i := by
  let f := fun z : ℂ => ∑' n, a n * z^n
  have hf (z) (hz : z ∈ ball (0 : ℂ) r) : HasSum (fun n => a n * (z-0)^n) (f z) := by
    rw [sub_zero]
    rcases eq_or_ne z 0 with rfl|h0
    · exact (Base.hasSum_at_zero a).summable.hasSum
    · exact (h z h0 (mem_ball_zero_iff.mp hz).le).choose_spec.1.summable.hasSum
  rw [← coeff_taylorSeries_of_eventually_hasSum
    (Filter.eventually_of_mem (ball_mem_nhds 0 hr) hf) i]
  refine norm_coeff_taylorSeries_le (half_pos hr)
    ((analyticOnNhd_ball_of_hasSum hf).differentiableOn.mono
      (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball (half_lt_self hr)))).diffContOnCl ?_ i
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  obtain ⟨v,hv,le⟩ := h z (norm_pos_iff.mp (hz.symm ▸ half_pos hr))
    (hz.le.trans (half_lt_self hr).le)
  exact (show f z = v from hv.tsum_eq).symm ▸ le

def conv (s : ℚ⟦X⟧) (z : ℂ) : ℕ → ℂ :=
  fun i => ↑(PowerSeries.coeff i s) * z^i

def mass (s : ℚ⟦X⟧) (a : ℂ) := ∑' i, ‖conv s a i‖

lemma le_mass {s : ℚ⟦X⟧} {a z v : ℂ} (ha : Summable (conv s a))
    (hv : HasSum (conv s z) v) (hz : ‖z‖ ≤ ‖a‖) :
    ‖v‖ ≤ mass s a := by
  rw [← hv.tsum_eq]
  apply tsum_of_norm_bounded ha.norm.hasSum
  intro i
  simp only [conv, norm_mul, norm_pow]
  gcongr

lemma anchor_sums (C : Core T F) :
    (∀ i, Summable (conv (C.rd i) C.a)) ∧ (∀ i, Summable (conv (C.wd i) C.a)) := by
  obtain ⟨q,hq⟩ := Base.exists_inCusp (x := C.anchor) (by
    change ‖(C.a : ℂ)‖ < 2*(C.a : ℝ)
    rw [C.norm_a]
    linarith [C.pos_real])
  obtain ⟨hr,hw⟩ := C.matches_cusp_all q hq
  exact ⟨fun i => (hr i).summable, fun i => (hw i).summable⟩

section
open MvPolynomial

omit [Fintype T] [DecidableEq T] [DecidableEq F] [DecidableEq U] in
lemma continuous_run (M : Panel T F s t) (r l n : ℕ) (j : t.pack F U l) (i) :
    Continuous (fun d : Deck F U ℂ => M.runPiece r l l d n j i) := by
  let P := M.runPiece r l l (X (σ := Option (Knob F U)) (R := ℂ)) n
  have e (d) : P.map (eval d) = M.runPiece r l l d n := by
    simp [P, Panel.map_runPiece, Function.comp_def]
  simp_rw [← e]
  exact (P j i).continuous_eval

end

def rangeDeck (C : Core T F) (W : Warp T U) (G : ℝ) : Option (Knob F U) → ℝ
  | none => ∑ i, mass (C.rd (.inr i)) C.a * G
  | some (.inl none) => 1
  | some (.inl (some (.inl i))) => mass (C.rd (.inl i)) C.a
  | some (.inl (some (.inr j))) => ∑ i, mass (C.rd (.inr i)) C.a * ‖(W.slopes i j : ℂ)‖
  | some (.inr i) => mass (C.wd i) C.a

def disk (C : Core T F) (W : Warp T U) (G : ℝ) : Set (Deck F U ℂ) :=
  Set.univ.pi fun k => closedBall 0 (rangeDeck C W G k)

omit [Fintype U] [DecidableEq U] in
lemma compact_disk (C : Core T F) (W : Warp T U) (G : ℝ) :
    IsCompact (disk C W G) :=
  isCompact_univ_pi fun _ => isCompact_closedBall ..

lemma mul_bound {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x*y‖ ≤ a*b :=
  (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

omit [Fintype U] [DecidableEq U] in
lemma deck_mem {tag : Tag C p m} {G : ℝ} (fair : tag.Fair G) (W : Warp T U)
    {rd : F ⊕ T → ℂ} {wd : F → ℂ} {z : ℂ} (hz : ‖z‖ ≤ C.a)
    (hr : ∀ i, HasSum (conv (C.rd i) z) (rd i))
    (hw : ∀ i, HasSum (conv (C.wd i) z) (wd i)) (r : ZMod (p^m)) :
    W.deck tag.b (algebraMap ℚ ℂ) rd wd (algebraMap ℚ ℂ (lvl r)) ∈ disk C W G := by
  rw [← C.norm_a] at hz
  have h i := le_mass ((anchor_sums C).1 i) (hr i) hz
  intro k _
  apply mem_closedBall_zero_iff.mpr
  rcases k with (_|((_|(_|_))|i))
  · exact norm_sum_le_of_le _ fun i _ => mul_bound (h _)
      ((by simp [← Rat.norm_cast_real] : ‖algebraMap ℚ ℂ (tag.b i)‖ = ‖tag.b i‖).le.trans
        ((norm_le_pi_norm tag.b i).trans fair.bound))
  · change ‖(lvl r : ℂ)‖ ≤ 1
    simpa [lvl, ← Rat.norm_cast_real] using (norm_pick_lt_one 0 (QZ.ofZMod _ r)).le
  · exact h _
  · exact norm_sum_le_of_le _ fun i _ => mul_bound (h _) le_rfl
  · exact le_mass ((anchor_sums C).2 i) (hw i) hz

private def graph {z : ℂ} (hz : z ≠ 0) : AlgRel ℚ ℚ⟦X⟧ ℂ where
  rel a := (Charts.seriesEval hz).rel (PowerSeries.map (algebraMap ℚ ℂ) a)
  add := fun f g => by rw [map_add]; exact (Charts.seriesEval hz).add f g
  mul := fun f g => by rw [map_mul]; exact (Charts.seriesEval hz).mul f g
  algebraMap r := by
    rw [PowerSeries.algebraMap_eq, PowerSeries.map_C]
    exact (Charts.seriesEval hz).algebraMap _

private lemma graph_conv {z : ℂ} (hz : z ≠ 0) (a v) :
    (graph hz).rel a v ↔ HasSum (conv a z) v := by
  simp [graph, Charts.seriesEval]
  rfl

abbrev poly (z : ℂ) := Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z

private lemma graph_poly {z : ℂ} (hz : z ≠ 0) (a : ℚ[X]) :
    (graph hz).rel a (poly z a) := by
  have hx : (graph hz).rel PowerSeries.X z := by
    rw [graph_conv]
    have h (i) : conv PowerSeries.X z i = if i = 1 then z else 0 := by
      simp [conv, PowerSeries.coeff_X, ite_mul, apply_ite]
      split <;> simp_all
    rw [funext h]
    exact hasSum_ite_eq 1 z
  induction a using Polynomial.induction_on with
  | C r => simpa [poly] using (graph hz).algebraMap r
  | add _ _ h g => rw [Polynomial.coe_add, map_add]; exact (graph hz).add h g
  | monomial _ _ h =>
    rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, Polynomial.coe_X, map_mul]
    exact (graph hz).mul h (by simpa [poly] using hx)

def RunBound (C : Core T F) (W : Warp T U) (G : ℝ) (M : Panel T F s t)
    (l n : ℕ) (B : ℝ) : Prop :=
  ∀ j i, ∀ d ∈ disk C W G, ‖M.runPiece W.r l l d n j i‖ ≤ B

omit [DecidableEq U] in
lemma exists_runBound (C : Core T F) (W : Warp T U) (G : ℝ)
    (M : Panel T F s t) (l n : ℕ) :
    ∃ B, RunBound C W G M l n B := by
  choose f hf using fun ji : t.pack F U l × s.pack F U l =>
    (compact_disk C W G).exists_bound_of_continuousOn
      (continuous_run M W.r l n ji.1 ji.2).continuousOn
  obtain ⟨B,hB⟩ := Finite.exists_le f
  exact ⟨B,fun j i d hd => (hf (j,i) d hd).trans (hB _)⟩

lemma sum_bound {I : Type} [Fintype I] {a : ℝ} {f : I → ℂ} (h : ∀ i, ‖f i‖ ≤ a) :
    ‖∑ i, f i‖ ≤ Fintype.card I * a := by
  simpa using norm_sum_le_of_le Finset.univ (fun i _ => h i)

omit [DecidableEq U] in
lemma response_bound
    (W : Warp T U) (M : Panel T F s t) (n : ℕ)
    (tag : Tag C p m) (fr : tag.A.Frame Sh) {e : Sh ≃ C.Sheet tag.A} {X}
    (whole : Whole tag.mark fr e X)
    {v : t.pack F U l → tag.A} {u : s.pack F U l → tag.A} (r : ZMod (p^m))
    {G H B : ℝ} (fair : tag.Fair G)
    (cost : RunBound C W G M l n B)
    (hv : Short p H v) (hu : Short p H u) (i : ℕ) :
    ‖((PowerSeries.coeff i (response W M n tag fr v u r) : ℚ) : ℂ)‖ ≤
      tag.A.deg *
      (Fintype.card (t.pack F U l) * (Real.exp H *
        (Fintype.card (s.pack F U l) * (B * Real.exp H)))) /
      ((C.a:ℝ)/2)^i := by
  have ha := C.pos_real
  apply coeff_bound ha (a := fun j => ((PowerSeries.coeff j (response W M n tag fr v u r) : ℚ) : ℂ)) _ i
  intro z hz hle
  let x : C.plane := ⟨z, C.mem_plane hz (by linarith)⟩
  obtain ⟨q,hq⟩ := Base.exists_inCusp (x := x)
    (show ‖z‖ < 2*(C.a:ℝ) by linarith)
  let c := Path.Homotopic.Quotient.mk q
  let y := X.here 0 c
  have hr : ∀ i, HasSum (conv (C.rd i) z) (y.rd i) := (C.matches_cusp_all q hq).1
  have hw : ∀ i, HasSum (conv (C.wd i) z) (y.wd i) := (C.matches_cusp_all q hq).2
  have hD (a b) : (graph hz).rel (tag.mark.D fr r a b) (X.along c r a b) := by
    change (Charts.seriesEval hz).rel (((tag.mark.D fr r).map
      (PowerSeries.map (algebraMap ℚ ℂ))) a b) _
    rw [whole.arch]
    exact whole.valid.cusp_all r q hq a b
  have h := response_rel W M n tag fr v u r (graph hz) (graph_poly hz) hD
    (fun i => (graph_conv hz _ _).mpr (hr i)) (fun i => (graph_conv hz _ _).mpr (hw i))
  refine ⟨_, (graph_conv hz _ _).mp h, ?_⟩
  obtain ⟨e',_,chart⟩ := whole.track q
  have hx : tag.A.IsSplitting (⇑e') :=
    (tag.A.isSplitting (fun h => x.property ((C.line.mem_poles ..).mpr h))).reindex e'
  let diag := fun k => if X.residue k = r then (1 : ℂ) else 0
  have hd (k b) : ∑ a, (e' k).val (fr a) * X.along c r a b = diag k * (e' k).val (fr b) := by
    simp_rw [← chart]
    change ((X.chart c).val * X.along c r) k b = _
    rw [Charts.along, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul, Charts.projector, Matrix.diagonal_mul]
  rw [poly, probe_split _ _ _ _ _ hx hv.regular hu.regular diag hd, ← hx.card]
  refine sum_bound fun k => ?_
  have hs : ‖tag.A.z (e' k).val‖ ≤ 1 := by
    rw [(e' k).property]
    exact hle.trans (by exact_mod_cast (show C.a ≤ 1 by linarith [C.small]))
  refine sum_bound fun j => mul_bound (hv.arch j _ hs)
    (sum_bound fun a => mul_bound ?_ (hu.arch a _ hs))
  rw [← one_mul B]
  exact mul_bound (by unfold diag; split <;> simp)
    (cost j a _ (deck_mem fair W hle hr hw r))

end ArchProbe

end OAI.NumberTheory.Transcendence.MumfordTate.B
