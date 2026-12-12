module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.NegativeSection
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ShoreProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Vanishing

/-!
# The negative section — proof

Credits as for GeometricPeriods etc. (including Aer).
Pole estimates via Portage.World on tiles directly
(cf. Jet.Club, SchwarzBounds); using elementary order-min sum lower bound
as in OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Solution.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open Matrix SurfaceMetric Filter Topology TopologicalSpace
open scoped Matrix.Norms.L2Operator

section Order

def Holds (z : ℂ) (p : Prop) (b : WithTop ℤ) (f : ℂ → ℂ) :=
  MeromorphicAt f z ∧ (p → b ≤ meromorphicOrderAt f z)

variable {z : ℂ} {p : Prop} {b : WithTop ℤ} {f g : ℂ → ℂ}

lemma hconst (c : ℂ) : Holds z p 0 (fun _ => c) :=
  ⟨analyticAt_const.meromorphicAt, fun _ => analyticAt_const.meromorphicOrderAt_nonneg⟩

lemma Holds.mul (h : Holds z p b f) (k : Holds z p 0 g) :
    Holds z p b (fun w => f w * g w) :=
  ⟨h.1.mul k.1, fun hp => ((h.2 hp).trans (le_add_of_nonneg_right (k.2 hp))).trans
    (meromorphicOrderAt_mul h.1 k.1).ge⟩

lemma Holds.pow (h : Holds z p 0 f) (n : ℕ) : Holds z p 0 (fun w => f w ^ n) := by
  induction n with
  | zero => simpa using hconst 1
  | succ n ih => simp_rw [pow_succ]; exact ih.mul h

-- cf. Adelic.Solution.ord_sum; also Club.Stamp.mix for usage
lemma hsum {ι : Type} {F : ι → ℂ → ℂ} (s : Finset ι) (h : ∀ i, Holds z p b (F i)) :
    Holds z p b (fun w => ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact ⟨analyticAt_const.meromorphicAt, fun _ => by rw [meromorphicOrderAt_const]; simp⟩
  | insert i _ w ih =>
    simp_rw [Finset.sum_insert w]
    exact ⟨(h i).1.add ih.1, fun hp =>
      (le_min ((h i).2 hp) (ih.2 hp)).trans (meromorphicOrderAt_add (h i).1 ih.1)⟩

end Order

def inverted (V : Type) [DecidableEq V] (d : ℕ) (z : ℂ) : Matrix V (V × Fin d) ℂ :=
  (z^d)⁻¹ • hor V d z

lemma inverted_apply {V : Type} [DecidableEq V] {d : ℕ} (z : ℂ) (i : V) (j : V × Fin d) :
    inverted V d z i j = z⁻¹ ^ (d-j.2.val) * (1 : Matrix V V ℂ) i j.1 := by
  simp only [inverted, hor, Matrix.smul_apply, smul_eq_mul, of_apply, ← mul_assoc]
  congr 1
  have hj := j.2.isLt
  by_cases h : z = 0
  · simp [h, zero_pow (show d ≠ 0 by omega), zero_pow (show d-j.2.val ≠ 0 by omega)]
  · rw [inv_pow, pow_sub₀ z h hj.le, mul_inv, inv_inv]

-- Coordinates at infinity as in Fee.WindowProof.land_meromorphic.
open SurfaceMetric.Sail in
public theorem vanishing_thm : Vanishing := by
  intro V J _ _ a s d B i j
  rw [← sea_zero, sea.holAt_source (by simp), holAt_iff_analyticAt]
  let f (w : ℂ) := (w / (1 - a * w)) * s
  have af : AnalyticAt ℂ f 0 :=
    (analyticAt_id.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      (by simp)).mul analyticAt_const
  have af' : AnalyticAt ℂ (fun w =>
      ∑ k : V × Fin d, f w ^ (d-k.2.val) * (1 : Matrix V V ℂ) i k.1 * B k j) 0 :=
    by fun_prop
  refine af'.congr (Filter.Eventually.of_forall fun w => ?_)
  rw [Function.comp_apply]
  by_cases h : w = 0
  · subst w
    rw [sea_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [f, zero_pow (by omega : d-k.2.val ≠ 0)]
  rw [sea_apply, invert_coe h]
  let z := (w⁻¹ - a) / s
  have e : z⁻¹ = f w := by
    unfold z f
    rw [← one_div w, div_sub' h, div_eq_mul_inv (1 - _), div_eq_mul_inv]
    field_simp
  change _ = (z^d)⁻¹ * (hor V d z * B) i j
  rw [← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.smul_mul]
  change _ = (inverted V d z * B) i j
  simp only [mul_apply, inverted_apply, e]

lemma inverted_lim {V J : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (B : Matrix (V × Fin d) J ℂ) :
    Tendsto (fun z => inverted V d z * B) (cocompact ℂ) (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [← coclosedCompact_eq_cocompact]
  simpa [Function.comp_def, inverted] using
    (vanishing_thm 0 1 d B i j).continuousAt.tendsto.comp OnePoint.tendsto_coe_infty

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
  {r : Roof p}
  {U V J : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {ρ : deck r.b → Matrix U U ℂ} {P : ℕ}
  {F : r.T → Matrix U V ℂ} {G : r.T → Matrix V U ℂ}

lemma tile_order (world : r.World) (rig : Rig r ρ P F G)
    (x : r.T) (s : ℂ) (d : ℕ) (A : Matrix (U × Fin d) J ℂ)
    (c : Tile r.cap.X) {z} (hz : z ∈ c.source) (i j) (b : WithTop ℤ) :
    Holds z
      ((∀ γ : deck r.b, c z ≠ r.cap.ι (γ.val x)) ∧
        ∀ k, b ≤ meromorphicOrderAt (onTile r c F i k) z)
      b (onTile r c (fun w => umbra r x s d F G w * A) i j) := by
  let Z w := (r.coord (c w) - (r.b x).val)/s
  let B := jetMat d (ink r x s G) * A
  have eq : onTile r c (fun w => umbra r x s d F G w * A) i j =
      fun w => ∑ k, onTile r c F i k w * (inverted V d (Z w) * B) k j := by
    funext w
    simp only [onTile, Function.comp_apply, Z]
    by_cases h : ∃ y, r.cap.ι y = c w
    · obtain ⟨y, hy⟩ := h
      simp only [← hy, r.cap.embed.injective.extend_apply, world.coord]
      rw [umbra, canvas, dye, ← Matrix.mul_smul, ← Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.mul_assoc, mul_apply]
      rfl
    · simp [Function.extend_apply' _ _ _ h]
  rw [eq]
  refine hsum _ fun k => Holds.mul
    ⟨(rig.mastF.poles i k c hz).1, fun h => h.2 k⟩ ?_
  simp_rw [mul_apply, inverted_apply, Z, inv_div, div_eq_mul_inv]
  refine hsum _ fun l => Holds.mul (Holds.mul (Holds.pow ?_ _) (hconst _)) (hconst _)
  exact (hconst s).mul
    ⟨((world.mero c hz).sub (MeromorphicAt.const ..)).inv, fun h => world.order c hz x h.1⟩

lemma shadow_deck (rig : Rig r ρ P F G) (x : r.T) (s : ℂ) (d : ℕ)
    (γ : deck r.b) (w : r.T) :
    umbra r x s d F G (γ.val w) = ρ γ * umbra r x s d F G w := by
  simp [umbra, canvas, slip, deck_act, rig.equivF, Matrix.mul_assoc]

variable [Portage]

omit [Fintype U] [DecidableEq U] in
public lemma spool_umbra (x : r.T) (s : ℂ) (d : ℕ) (y : r.T) (t : ℂ)
    (F : r.T → Matrix U V ℂ) (G : r.T → Matrix V U ℂ)
    : spool r y t (umbra r x s d F G) =ᶠ[𝓝 0] fun z =>
        (((slip r x y + t*z)/s)^d)⁻¹ • spool r y t (canvas r x s d F G) z := by
  filter_upwards [spool_mem r y t] with z hz
  rw [spool, umbra, slip_window _ _ _ hz]
  rfl

public lemma Rig.shadow_analytic (rig : Rig r ρ P F G) (x : r.T) {s : ℂ} (hs : s ≠ 0) (d : ℕ)
    {y : r.T} (hy : slip r x y ≠ 0) (t : ℂ) :
    AnalyticAt ℂ (spool r y t (umbra r x s d F G)) 0 := by
  refine AnalyticAt.congr ?_ (spool_umbra ..).symm
  have an : AnalyticAt ℂ (fun z => (((slip r x y + t*z)/s)^d)⁻¹) 0 := by
    refine AnalyticAt.inv ?_ ?_
    · fun_prop
    · simp [hy, hs]
  exact an.smul (rig.onShore.positive ..)

variable [Fintype J] [DecidableEq J]

omit [DecidableEq U] [Portage] in
lemma peel_div {f : ℂ → Matrix U J ℂ} (hf : AnalyticAt ℂ f 0) {d : ℕ} (h : peel d f = 0)
    (i j) :
    ∃ g, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 0, f z i j = (z-0)^d • g z := by
  have ha := OAI.NumberTheory.Transcendence.Schanuel.Leakage.analyticAt_l2.mp hf i j
  refine (natCast_le_analyticOrderAt ha).mp
    ((natCast_le_analyticOrderAt_iff_coeff_taylorSeries ha d).mpr fun n hn => ?_)
  change peel d f (i,⟨n,hn⟩) j = 0
  rw [h, Matrix.zero_apply]

lemma shadow_principal (rig : Rig r ρ P F G) (x : r.T) {s : ℂ} (hs : s ≠ 0) (d : ℕ)
    (A : Matrix (U × Fin d) J ℂ) (γ : deck r.b) (i : U) (j : J) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (spool r (γ.val x) s (umbra r x s d F G) z * A) i j =
        (z^d)⁻¹ * (ρ γ * hor U d z * A) i j + g z := by
  let f := spool r x s (canvas r x s d F G)
  let e z := ρ γ * (f z - hor U d z)
  have af : AnalyticAt ℂ f 0 := rig.onShore.positive ..
  have ad : AnalyticAt ℂ (fun z => f z - hor U d z) 0 := af.sub (analytic_hor _)
  have ae : AnalyticAt ℂ e 0 := analytic_mul analyticAt_const ad
  have zero : peel d (fun z => e z * A) = 0 := by
    rw [peel_right ae]
    unfold e
    rw [peel_mul analyticAt_const ad, peel_sub af (analytic_hor _), peel_hor,
      show peel d f = 1 from rig.onShore.start x hs d, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨g, hg, he⟩ := peel_div (analytic_mul ae analyticAt_const) zero i j
  refine ⟨g, hg, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (he.and (spool_mem r x s)).filter_mono nhdsWithin_le_nhds]
    with z hz ⟨hz', mem⟩
  simp only [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sub_zero, smul_eq_mul] at hz'
  rw [spool, (isClear r).deck_eq γ x mem, shadow_deck rig, umbra,
    slip_window _ _ _ mem, slip, sub_self, zero_add, mul_div_cancel_left₀ _ hs,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    ← sub_eq_iff_eq_add', ← mul_sub]
  change (z^d)⁻¹ * ((ρ γ * f z * A) i j - _) = _
  rw [hz', inv_mul_cancel_left₀ (pow_ne_zero _ hz)]

lemma shadow (cof : (Ω : Set ℂ)ᶜ.Finite) (rig : Rig r ρ P F G)
    (x : r.T) {s : ℂ} (hs : s ≠ 0) (d : ℕ)
    (A : Matrix (U × Fin d) J ℂ) :
    Shadow r x s d ρ F G A (fun w => umbra r x s d F G w * A) where
  deck_eq γ w := by rw [shadow_deck rig, Matrix.mul_assoc]
  meromorphic c _ hz i j := (tile_order (Portage.world r cof) rig x s d A c hz i j 0).1
  order c _ hz away i j b hF := (tile_order (Portage.world r cof) rig x s d A c hz i j b).2
    ⟨away,hF⟩
  vanishes := by
    simp_rw [dye, Matrix.mul_assoc, ← Matrix.smul_mul]
    exact inverted_lim _
  principal := shadow_principal rig x hs d A
  identity := by
    calc
      ρ 1 = ρ 1 * (F x * G x) := by rw [rig.rightInv, Matrix.mul_one]
      _ = F x * G x := by rw [← Matrix.mul_assoc, ← rig.equivF]; rfl
      _ = 1 := rig.rightInv x
  analytic hy t := analytic_mul (rig.shadow_analytic x hs d hy t) analyticAt_const
  reads hy t m := by
    rw [tunnel, strip_eq]
    exact peel_right (rig.shadow_analytic x hs d hy t) A

public theorem Penumbra.of_prerequisites : Penumbra where
  sectionLaw cof _ _ _ _ rig := shadow cof rig

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
