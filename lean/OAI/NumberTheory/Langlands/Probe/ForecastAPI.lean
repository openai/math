module

public import OAI.NumberTheory.Langlands.Probe.MeshSub
public import OAI.NumberTheory.Langlands.Probe.Slippage
public import OAI.NumberTheory.Langlands.Probe.Reframe
public import OAI.NumberTheory.Langlands.Probe.Reach
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.DG.Post
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Sends.Supports
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Probe.Fine
import OAI.NumberTheory.Langlands.Probe.Funding
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Reading forecasts on a coarser mesh
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory

variable {ι : Type}

namespace Zoom

variable (u v : Zoom ι)

/-- u's addresses in v's coordinates. -/
def rel : Zoom ι := u.trans v.symm

lemma rel_level (x) : (u.rel v).level x = v.symm.level (u.level x) :=
  trans_level ..

lemma rel_param (z) : (u.rel v).param z = u.param (v.symm.param z) :=
  trans_param ..

lemma symm_rel_param (z) : (u.rel v).symm.param z = v.param (u.symm.param z) := by
  suffices e : z = (u.rel v).param (v.param (u.symm.param z)) by
    exact (congrArg _ e).trans ((u.rel v).symm_param _)
  rw [rel_param,symm_param,param_symm]

lemma Sub.cast_level {u v : Zoom ι} (h : u.Sub v) (x : ι → ℤ) :
    (fun i => (h.affine.level x i : ℚ)) = (u.rel v).index x := by
  have e := congrArg v.symm.level (h.index x)
  rw [Zoom.index, Zoom.index, symm_level] at e
  rwa [Zoom.index, rel_level]

lemma motion_param [Fintype ι] (d : ι → ℕ) (z w : ι → ℂ) :
    motion d (u.param z) (u.param w) = motion d z w := by
  unfold motion
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have p := u.step_pos i
  rw [param_im, param_im, param_apply, param_apply,
    ← sub_div, add_sub_add_right_eq_sub, norm_div,
    ← Complex.ofReal_ratCast, Complex.norm_of_nonneg p.le]
  rw [min_div_div_right p.le, ← mul_div_assoc, div_div_div_cancel_right₀ p.ne']

end Zoom

variable [Fintype ι]

lemma left_slide (d : ι → ℕ) (z s x) :
    left d (slide z s) x = left d z (x+s) := by
  unfold left
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [slide, add_comm (z i), angle_translate, Pi.add_apply]

lemma right_slide (d : ι → ℕ) (z s x) :
    right d (slide z s) x = right d z (x+s) := by
  unfold right
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [slide, add_comm (z i), angle_translate, Pi.add_apply]

variable {d : ι → ℕ} {C A : TriCat.{0}} {P : Price A}
  {V : (ι → ℂ) → Price C}

/-- The shifted survey losses, from the simpler estimates. -/
lemma Issue.simple {z : ι → ℂ} {Γ : (ι → ℤ) → C ⥤ A}
    {W : Price C} (hz : z ∈ upper)
    (ge : ∀ {p X} (x), W.Ge p X →
      P.Ge (p - right d z (realInt x)) ((Γ x).obj X))
    (low : ∀ {p X} (x), W.Low p X →
      P.Low (p + left d z (realInt x)) ((Γ x).obj X)) :
    Issue d Γ P W (slide z (-drift d)) (slide z (drift d)) where
  ge {_ _} x {j} hj e := Thread.ge_mono _ (ge _ e)
    ((sub_le_self _ (toll_nonneg hj)).trans (sub_le_sub_left (by
      rw [right_slide]
      refine right_anti d hz (fun i => ?_)
      have t : (j i : ℝ) ≤ d i := by exact_mod_cast (box_zero.mp hj i).2
      simp [realInt, drift]
      linarith) _))

  low {_ _} x {j} hj e := P.low_mono (low _ e) (le_add_of_le_of_nonneg
    (add_le_add le_rfl (by
      rw [left_slide]
      refine left_mono d hz (fun i => ?_)
      have t : (j i : ℝ) ≤ d i := by exact_mod_cast (box_zero.mp hj i).2
      simp [realInt, drift]
      linarith))
    (toll_nonneg hj))

omit [Fintype ι] in
lemma real_cast (x : ι → ℤ) : real (fun i => (x i : ℚ)) = realInt x := by
  ext; simp [real,realInt]

lemma View.integer {Γ : (ι → ℚ) → C ⥤ A}
    (v : View d Γ P V) :
    Survey d (fun x => Γ (fun i => x i)) P V (drift d) where
  exact _ := v.exact _
  complete := v.complete
  continuousOn := v.continuousOn
  charge X := by
    obtain ⟨f,deg,a,b⟩ := v.charge X
    refine ⟨f,deg,fun x => ?_,b⟩
    dsimp only
    rw [a]
    simp [Function.comp_def]
  issue hz := .simple hz (fun x e => by
    simpa only [real_cast] using v.eval_ge hz (fun i => x i) e)
    (fun x e => by
      simpa only [real_cast] using v.eval_low hz (fun i => x i) e)
  eval_mass hz _ := v.eval_mass hz _

lemma View.coarsen {Γ : (ι → ℚ) → C ⥤ A}
    (v : View d Γ P V) (u : Zoom ι) :
    Survey d (Γ ∘ u.index) P (V ∘ u.symm.param) (drift d) :=
  (v.reframe (u.reframe d)).integer


lemma Forecast.coarsen {Γ : (ι → ℤ) → C ⥤ A} {r}
    (f : Forecast d Γ P V r)
    {u v : Zoom ι} (h : u.Sub v) :
    Survey d (Γ ∘ h.affine.level) P (V ∘ v.param ∘ u.symm.param) (drift d) := by
  let a := u.rel v
  have e : a.symm.param = v.param ∘ u.symm.param := funext (Zoom.symm_rel_param u v)
  rw [← e]
  have lv (x) := h.cast_level x
  refine {
    complete := fun _ => f.complete _
    continuousOn := f.continuousOn.comp a.symm.continuous_param.continuousOn
      (fun _ h => a.symm.param_mem h)
    exact := fun _ => f.exact _
    charge := fun X => (f.charge X).change (Relabel.refl d)
      (fun z i => a.step i * z i + a.origin i)
      (fun i => ⟨_,_,fun _ => rfl⟩) ?_ ?_ (fun _ h => a.symm.param_mem h)
    issue := fun {z} hz => ?_
    eval_mass := fun hz _ => f.eval_mass (a.symm.param_mem hz) _
  }
  · intro x
    funext i
    change _ = ((h.affine.level x i : ℤ) : ℂ)
    rw [← Rat.cast_intCast]
    have t : ((h.affine.level x i : ℤ) : ℚ) = a.index x i := congrFun (lv x) i
    rw [t, Zoom.index_apply]
    push_cast; rfl
  · intro z
    funext
    rw [Pi.neg_apply, Pi.neg_apply, Zoom.symm_param_apply]; ring

  · have bwd (x) : a.symm.level (fun i => h.affine.level x i) = (fun i => (x i : ℚ)) := by
      rw [lv x, Zoom.index]
      exact a.symm_level _
    apply Issue.simple hz
    · intro p X x e
      have t := f.simple_ge (a.symm.param_mem hz) (h.affine.level x) e
      rwa [← real_cast, Zoom.param_right, bwd, real_cast] at t
    · intro p X x e
      have t := f.simple_low (a.symm.param_mem hz) (h.affine.level x) e
      rwa [← real_cast, Zoom.param_left, bwd, real_cast] at t

end OAI.NumberTheory.Langlands.Probe

/-!
# Using forecast comparison
-/


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG
open scoped Real

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {s : ι → ℝ}
  {r : TollRate} {z : ι → ℂ}
  {A B : TriCat.{0}} {P : Price A} {Q : Price B}

lemma MeshMatch.of_sends {F : A ⥤ B} {δ ε : ℝ}
    (s : P.Sends Q F δ) (e : TriCat.Exact F)
    (charge : ∀ X, Q.Z (F.obj X) = P.Z X)
    (pos : 0 ≤ δ) (sm : δ ≤ 1/4) (le : δ ≤ ε) :
    MeshMatch P Q F ε where
  exact := e
  charge := charge
  sends := s.mono le
  cost X := by
    have t := s.mass_upper e pos (by linarith)
      (K := 1) (by simpa [charge] using P.norm_Z_le_mass) X
    have c : 1/2 ≤ Real.cos (π*δ) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    nlinarith [mul_le_mul_of_nonneg_right c (Q.mass_nonneg (F.obj X))]
  recover X := by
    linarith [s.mass_le (by linarith) e charge X, Q.mass_nonneg (F.obj X)]


section
variable {C D : TriCat.{0}} {Γ : (ι → ℤ) → C ⥤ A} {Δ : (ι → ℤ) → D ⥤ B}
  {V : (ι → ℂ) → Price C} {W : (ι → ℂ) → Price D}
  {F : C ⥤ D}

lemma Banner.palette (v : Banner d Γ P V) (hz : z ∈ upper) (X) :
    (V z).Z X = Probe.palette d z (fun j => P.Z ((Γ (fun i => (j i : ℕ))).obj X)) :=
  (v.charge X).formula (by simp) hz

lemma Banner.scaled (v : Banner d Γ P V) (w : Banner d Δ Q W)
    (hz : z ∈ upper) {c : ℂ} {X Y}
    (eq : ∀ x, Q.Z ((Δ x).obj Y) = c * P.Z ((Γ x).obj X)) :
    (W z).Z Y = c * (V z).Z X := by
  rw [w.palette hz, v.palette hz, ← smul_eq_mul, ← map_smul]
  congr 1
  exact funext fun j => eq _

/-- Tuned on corners. -/
def Stitch (Γ : (ι → ℤ) → C ⥤ A) (Δ : (ι → ℤ) → D ⥤ B)
    (P : Price A) (Q : Price B) (F : C ⥤ D) : Prop :=
  ∀ x X, Tuned P ((Γ x).obj X) Q ((Δ x).obj (F.obj X))

omit [Fintype ι] in
lemma Stitch.thread (h : Stitch Γ Δ P Q F) : Thread Γ Δ P Q F 0 0 where
  ge x := by rw [sub_zero]; exact (h ..).ge.mp x
  low x := by rw [add_zero]; exact (h ..).low.mp x
  mass x := ⟨1, one_pos, fun X => by rw [one_mul,(h x X).mass]⟩


lemma Stitch.charge (h : Stitch Γ Δ P Q F)
    (v : Banner d Γ P V) (w : Banner d Δ Q W)
    (hz : z ∈ upper) (X) :
    (W z).Z (F.obj X) = (V z).Z X := by
  simpa only [one_mul] using v.scaled w hz (X := X) (Y := F.obj X) (c := 1)
    (fun x => by rw [one_mul,(h x X).charge])

omit [Fintype ι] in
lemma Thread.of_square {a b : ℝ} (G : A ⥤ B)
    (e : ∀ x X, Nonempty ((Δ x).obj (F.obj X) ≅ G.obj ((Γ x).obj X)))
    (ge : ∀ ⦃p X⦄, P.Ge p X → Q.Ge (p-a) (G.obj X))
    (low : ∀ ⦃p X⦄, P.Low p X → Q.Low (p+b) (G.obj X))
    (mass : ∃ K : ℝ, ∀ X, Q.mass (G.obj X) ≤ K * P.mass X) :
    Thread Γ Δ P Q F a b where
  ge h := (Tuned.of_iso (e ..)).ge.mpr (ge h)
  low h := (Tuned.of_iso (e ..)).low.mpr (low h)
  mass x := by
    obtain ⟨K,k⟩ := mass
    refine ⟨max 1 K, by positivity, fun X => ?_⟩
    rw [Q.mass_iso (e x X).some]
    exact (k _).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (P.mass_nonneg _))

end

variable [Price.RelationAPI] {C D : DGCat.{0}} [Stable C] [Stable D]
  {Γ : (ι → ℤ) → C.triCat ⥤ A} {Δ : (ι → ℤ) → D.triCat ⥤ B}
  {V : (ι → ℂ) → Price C.triCat} {W : (ι → ℂ) → Price D.triCat}

lemma Stitch.display {F : Enh C D} (h : Stitch Γ Δ P Q F.h)
    (v : Survey d Γ P V 0) (g : Forecast d Δ Q W r)
    (hz : z ∈ upper) : (V z).Display (W z) F.h :=
  (h.thread.reached v g hz).strict.display F.exact (h.charge v.toBanner g.toBanner hz)

lemma Stitch.matching [Price.Brody] {F : Enh C D} (h : Stitch Γ Δ P Q F.h)
    (v : Survey d Γ P V (drift d)) (g : Forecast d Δ Q W r)
    (hz : z ∈ upper) {ε} (loss : slippage d z ≤ min ε (1/4)) :
    MeshMatch (V z) (W z) F.h ε := by
  have reached := h.thread.compare v g hz
  rw [zero_add] at reached
  exact .of_sends reached.strict.sends F.exact (h.charge v.toBanner g.toBanner hz)
    (slippage_nonneg _ hz) (le_min_iff.mp loss).2 (le_min_iff.mp loss).1

lemma Stitch.display_strict {F : Strict C D} (h : Stitch Γ Δ P Q F.h)
    (v : Survey d Γ P V 0) (g : Forecast d Δ Q W r)
    (hz : z ∈ upper) : (V z).Display (W z) F.h := by
  rw [← F.enh_h] at h ⊢
  exact h.display v g hz


lemma Stitch.matching_strict [Price.Brody] {F : Strict C D} (h : Stitch Γ Δ P Q F.h)
    (v : Survey d Γ P V (drift d)) (g : Forecast d Δ Q W r)
    (hz : z ∈ upper) {ε} (loss : slippage d z ≤ min ε (1/4)) :
    MeshMatch (V z) (W z) F.h ε := by
  rw [← F.enh_h] at h ⊢
  exact h.matching v g hz loss

lemma Survey.eq {W} (v : Survey d Γ P V 0) (g : Forecast d Γ P W r)
    (hz : z ∈ upper) : V z = W z := by
  have h : Stitch Γ Γ P P C.eta.h := by
    rw [C.eta_h]
    intro _ _
    exact .refl ..
  have dsp := h.display v g hz
  rw [C.eta_h] at dsp
  exact dsp.unique (.refl _)

end OAI.NumberTheory.Langlands.Probe

/-!
# Existence of mesh pricing, and its consequences
-/


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable {ι : Type} [Fintype ι]

/-- The finite-price theorem (seam).

This is meant as a *replacement* for the manuscript's finite construction
(windows:finite); the Euler charge rather than the pure-power charge.
In particular the axiswise rule pursued here on an O(k) line of a
single d-dimensional integer probe is a coefficient charge times
`∏ j in 1..d, (k + j - z)` divided by `d!`.

At the seam we only record the abstract forecasts, not a line rule.
They lead to the same ultimate rational-price charge.
-/
class ForecastAPI : Prop where
  availability {ι : Type} [Fintype ι] (d : ι → ℕ) :
    ∃ r : TollRate, ∀ (A : DGCat.{0}) [Stable A], Forecasted d (tests ℤ d A) r

section
variable [ForecastAPI] (d : ι → ℕ) {A : DGCat.{0}} [Stable A]
  (P : {p : Price A.triCat // p.Complete})

/-- Uniform fee schedule. -/
def rate := (ForecastAPI.availability d).choose

lemma forecasted (A : DGCat.{0}) [Stable A] :
    Forecasted d (tests ℤ d A) (rate d) :=
  (ForecastAPI.availability d).choose_spec A

/-- A choice of mesh prices over a complete coefficient price. -/
abbrev meshPrice := (forecasted d A).price P

lemma meshForecast : Forecast d (tests ℤ d A) P.val (meshPrice d P) (rate d) :=
  (forecasted d A).forecast P

end


variable {A B : DGCat.{0}} [Stable A] [Stable B]
  {d : ι → ℕ} {P : Price A.triCat} {z : ι → ℂ} {r : TollRate}

section
variable {C D : TriCat.{0}}

/-- Transfer between two mesh prices or from a View to mesh price. -/
structure Link (V : Price C) (W : Price D) (F : C ⥤ D) (δ : ℝ) : Prop where
  exact : TriCat.Exact F
  charge (X) : W.Z (F.obj X) = V.Z X
  strict : V.Strict W F δ
  bounded : V.MapBounded W F

lemma Link.matching {V : Price C} {W : Price D} {F : C ⥤ D} {δ ε}
    (k : Link V W F δ) (pos : 0 ≤ δ) (small : δ ≤ min ε (1/4)) :
    MeshMatch V W F ε :=
  .of_sends k.strict.sends k.exact k.charge pos (le_min_iff.mp small).2 (le_min_iff.mp small).1

end

section

variable [Price.RelationAPI] [Price.Brody]

lemma Stitch.link {C D : DGCat.{0}} [Stable C] [Stable D]
    {Γ : (ι → ℤ) → C.triCat ⥤ A.triCat}
    {Δ : (ι → ℤ) → D.triCat ⥤ A.triCat}
    {V : (ι → ℂ) → Price C.triCat} {W : (ι → ℂ) → Price D.triCat}
    (v : Survey d Γ P V (drift d))
    (g : Forecast d Δ P W r)
    {F : Strict C D} (s : Stitch Γ Δ P P F.h)
    (hz : z ∈ upper) :
    Link (V z) (W z) F.h (slippage d z) := by
  rw [← F.enh_h] at s ⊢
  have k := s.thread.compare v g hz
  rw [zero_add] at k
  exact ⟨F.enh.exact, s.charge v.toBanner g.toBanner hz, k.strict, k.mapBounded⟩

lemma Forecast.from_view {V W}
    (f : Forecast d (tests ℤ d A) P W r)
    (v : View d (tests ℚ d A) P V)
    (u : Zoom ι) (hz : z ∈ upper) :
    Link (V z) (W (u.param z)) (u.mesh d A).h (slippage d (u.param z)) := by
  have s : Stitch (tests ℚ d A ∘ u.index) (tests ℤ d A) P P (u.mesh d A).h := by
    intro x X
    change Tuned P ((eval ℚ d A (u.index x)).obj X) _ _
    rw [← u.eval_mesh d A x]
    exact .refl ..
  have k := Stitch.link (v.coarsen u) f s (u.param_mem hz)
  rwa [Function.comp_apply, Zoom.symm_param] at k

lemma Forecast.link {V}
    (f : Forecast d (tests ℤ d A) P V r)
    {u v : Zoom ι} (h : u.Sub v) (hz : z ∈ upper) :
    Link (V (v.param z)) (V (u.param z)) (h.res d A).h (slippage d (u.param z)) := by
  have s : Stitch (tests ℤ d A ∘ h.affine.level) (tests ℤ d A) P P (h.res d A).h := by
    intro x X
    change Tuned P ((eval ℤ d A (h.affine.level x)).obj X) _ _
    rw [← h.eval_res d A x]
    exact .refl ..
  have k := Stitch.link (f.coarsen h) f s (u.param_mem hz)
  rwa [Function.comp_apply, Function.comp_apply, Zoom.symm_param] at k


lemma Forecast.from_view_ints {V W}
    (f : Forecast d (tests ℤ d A) P W r)
    (v : View d (tests ℚ d A) P V) (hz : z ∈ upper) :
    Link (V z) (W z) ((Affine.ints ι).res d A).h (slippage d z) := by
  have k := f.from_view v (Zoom.refl ι) hz
  rwa [Zoom.refl_param, Zoom.mesh_eq, Zoom.res_refl, Strict.comp_id] at k

omit [Price.RelationAPI] in
lemma exists_slippage_table (d : ι → ℕ) (r : TollRate) :
    ∃ B : MeshTable, (∀ ε R, B.cost ε R = r.cost (max R 1)) ∧ (∀ ε, 1 ≤ B.height ε) ∧
      ∀ ε, 0 < ε → ∀ z : ι → ℂ, (∀ i, B.height ε ≤ (z i).im) →
        slippage d z ≤ min ε (1/4) := by
  let e (ε : ℝ) := if 0 < ε then min ε (1/4) else 1
  have p (ε) : 0 < e ε := by unfold e; split <;> positivity
  choose H one bound using fun ε => slippage_small d (p ε)
  refine ⟨⟨H, fun _ R => r.cost (max R 1), fun ε => one_pos.trans_le (one ε), fun _ _ => r.pos _⟩,
    fun _ _ => rfl, one, ?_⟩
  intro ε ep z hz
  simpa [e, ep] using bound ε z hz

theorem meshAPI_of_forecast [ForecastAPI] : MeshAPI where
  availability d := by
    obtain ⟨B,c,p,h⟩ := exists_slippage_table d (rate d)
    refine ⟨B, fun {A} _ {P V} m pc ε ep z ht => ?_⟩

    have high i := (p ε).trans (ht i)
    have hz : z ∈ upper := fun i => one_pos.trans_le (high i)
    have f := meshForecast d (A := A) ⟨P,pc⟩
    have k := h ε ep z ht
    rw [funext (c ε)]
    exact ⟨_, f.accuracy high (le_min_iff.mp k).1,
      (f.from_view_ints m.toView hz).matching (slippage_nonneg d hz) k⟩

end

section
variable [Price.RelationAPI] {r' : TollRate} {Q : Price B.triCat}

lemma Forecast.reach_post {V W}
    (f : Forecast d (tests ℤ d A) P V r)
    (g : Forecast d (tests ℤ d B) Q W r')
    {F : Enh A B} {a b : ℝ}
    (ge : ∀ ⦃p X⦄, P.Ge p X → Q.Ge (p-a) (F.ob X))
    (low : ∀ ⦃p X⦄, P.Low p X → Q.Low (p+b) (F.ob X))
    (mass : ∃ K : ℝ, ∀ X, Q.mass (F.ob X) ≤ K * P.mass X)
    (hz : z ∈ upper) :
    Reached (V z) (W z) (F.post (shape ℤ d)).h a b := by
  refine Thread.reached ?_ f.survey g hz
  exact .of_square F.h (fun _ _ => ⟨Iso.refl _⟩) ge low mass

lemma Forecast.display_post {V W}
    (f : Forecast d (tests ℤ d A) P V r)
    (g : Forecast d (tests ℤ d B) Q W r')
    {F : Enh A B} (t : P.Display Q F.h) (hz : z ∈ upper) :
    (V z).Display (W z) (F.post (shape ℤ d)).h :=
  Stitch.display (fun _ _ => Tuned.display t _) f.survey g hz


omit [Price.RelationAPI] in
lemma Forecast.post_Z {V W}
    (f : Forecast d (tests ℤ d A) P V r)
    (g : Forecast d (tests ℤ d B) Q W r')
    {F : Enh A B} {c : ℂ} (t : ∀ X, Q.Z (F.ob X) = c * P.Z X)
    (hz : z ∈ upper) (X : (cat ℤ d A).Obj) :
    (W z).Z ((F.post (shape ℤ d)).ob X) = c * (V z).Z X :=
  f.scaled g.toBanner hz (fun _ => t _)

end

section
variable [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI]

/-- Uniform even for mere views. -/
theorem exists_funding_for_view (d : ι → ℕ) :
    ∃ B, ∀ {A : DGCat.{0}} [Stable A] {P : Price A.triCat} {V},
      View d (tests ℚ d A) P V → P.Complete →
        ∀ z ∈ upper, Funded d B (tests ℚ d A) P (V z) z := by
  obtain ⟨B,c,p,h⟩ := exists_slippage_table d (rate d)
  refine ⟨B.gauge d, fun {A} _ {P V} v pc z hz => Fine.funded ?_ hz⟩
  intro ε ep u ht
  have high i := (p ε).trans (ht i)
  have f := meshForecast d (A := A) ⟨P,pc⟩
  have k := h ε ep _ ht
  rw [funext (c ε)]
  exact ⟨_,_,_,_, BoxedAPI.boxed d A, f.accuracy high (le_min_iff.mp k).1,
    (f.from_view v u hz).matching (slippage_nonneg d (u.param_mem hz)) k,
    fun x X => ⟨(eqToIso (u.eval_mesh d A x)).app X⟩⟩

theorem fundingAPI_of_forecast : FundingAPI where
  availability d := by
    obtain ⟨B,b⟩ := exists_funding_for_view d
    exact ⟨B, fun m => b m.toView⟩


lemma View.model {V} (v : View d (tests ℚ d A) P V) (pc : P.Complete) :
    Model d (tests ℚ d A) P V := by
  obtain ⟨B,b⟩ := exists_funding_for_view d
  exact {
    toView := v
    recover_ge := fun hz => (b v pc _ hz).recover_ge
    recover_low := fun hz => (b v pc _ hz).recover_low
    recover_mass := fun hz => (b v pc _ hz).recover_mass
  }

end
end OAI.NumberTheory.Langlands.Probe
