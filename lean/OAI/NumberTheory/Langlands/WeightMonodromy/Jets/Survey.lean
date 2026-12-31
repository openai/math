module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Launch
public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Entries

/-!
# Ghost data for moving polynomial probes

On a Jensen tower trial, use active marker locations (and
the center also as dummy for inactive samples). Each projected
parameter has an analytic lift where active, with finite image
modulo p over **all** samples. Therefore polynomial probes
evaluated at these parameters fit common finite stacks.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open ArithmeticGeometry.Langlands

open EN MT WChip NumberField Adic Filter

variable {p : ℕ} [Fact p.Prime] {d : Drift p} {q : d.Trial}
variable {K : GField} {σ : K →+* Cp p} (w : Wing q σ)

local notation "T" => unitBall (Tilt p (Cp p))

private lemma readRoot (j : ℕ) :
    ∃ f : d.T.X → Whole p, (fun z => (f z : Cp p)) ∈ d.T.R ∧
      ∀ s : q.Ω, root p j (w.move s) = f (Wing.spot s) := by
  let F := (AG.pfrobEquiv T p ^ j)
  let x := F.symm w.tilt
  have h : x.val ^ p ^ j = w.tilt.val :=
    congrArg Subtype.val
      (show x ^ p ^ j = w.tilt by rw [← Witt.pfrobEquiv_pow_apply]; exact F.apply_symm_apply _)
  let y z : T := ⟨d.y z x, d.int _ _ x.prop⟩
  refine ⟨fun z => Tilt.sharpInt (y z), d.analytic _ x.prop, fun s => ?_⟩
  rw [root,zpow_neg,zpow_natCast]
  refine congrArg Tilt.sharpInt (Eq.symm (F.eq_symm_apply.mpr ?_))
  unfold F
  rw [Witt.pfrobEquiv_pow_apply]
  exact Subtype.ext ((map_pow _ _ _).symm.trans (congrArg _ h))

def tint (j : ℕ) (s : q.Ω) :=
  Ball.proj p 1 (root p j (w.move s))

lemma tint_reads (j : ℕ) :
    ∃ f : q.Ω → Whole p, (fun s => (f s : Cp p)) ∈ q.R ∧
    ∀ s, 0 < q.τ s → Ball.proj p 1 (f s) = tint w j s := by
  obtain ⟨g,h,e⟩ := readRoot w j
  refine ⟨fun s => g (q.pt s), q.mem h, fun s hs => ?_⟩
  rw [tint,e]
  rcases s with _ | (_ | _)
  · rfl
  · rfl
  exact (lt_irrefl _ hs).elim

lemma tint_finite (j : ℕ) : (Set.range (tint w j)).Finite := by
  obtain ⟨g,h,e⟩ := readRoot w j
  let : TopologicalSpace (Ball p 1) := ⊥
  have : DiscreteTopology (Ball p 1) := ⟨rfl⟩
  have r : Continuous (Ball.proj p 1) := continuous_def.mpr fun s _ =>
    Metric.isOpen_iff.mpr fun x hx => ⟨_, pRad_pos p (1:ℕ), fun y hy => by
      change _ ∈ s
      have l := (show dist _ _ < _ from hy).le
      rw [Subtype.dist_eq,dist_eq_norm_sub] at l
      rw [(Ball.eq_iff (by decide)).mpr l]
      exact hx⟩
  have c := r.comp (f := g) ((d.T.uc h).continuous.subtype_mk _)
  refine ((q.compact.insert q.c).image c).finite_of_discrete.subset ?_
  rintro _ ⟨s,rfl⟩
  rw [tint,e]
  refine ⟨_,?_,rfl⟩
  rcases s with _ | (x | _)
  · exact Or.inl rfl
  · exact Or.inr x.prop
  · exact Or.inl rfl

open Polynomial

lemma tint_eval (j n : ℕ) (f : Polynomial (AinfC p)) (s : q.Ω) :
    proj p n j (f.eval (w.z s)) =
      (f.map (proj p n j)).eval (Stack.teich p n (tint w j s)) := by
  rw [← eval_map_apply]
  simp [Wing.z,proj_teich,tint]

lemma tint_subring (j n : ℕ) (R : Subring (q.Ω → Stack p n (Ball p 1)))
    (z : (fun s => Stack.teich p n (tint w j s)) ∈ R)
    (c : ∀ x, (fun _ => x) ∈ R)
    (f : Polynomial (AinfC p)) :
    (fun s => proj p n j (f.eval (w.z s))) ∈ R := by
  simp only [tint_eval]
  induction f.map (proj p n j) using Polynomial.induction_on' with
  | add _ _ h h' => simp only [eval_add]; exact R.add_mem h h'
  | monomial _ _ => simp only [eval_monomial]; exact R.mul_mem (c _) (R.pow_mem z _)

lemma tint_eval_finite (j n : ℕ) (f : Polynomial (AinfC p)) :
    (Set.range fun s => proj p n j (f.eval (w.z s))).Finite := by
  simp only [tint_eval]
  simpa only [← Set.range_comp, Function.comp_def] using (tint_finite w j).image
    (fun x => (f.map (proj p n j)).eval (Stack.teich p n x))

private lemma capture (j n : ℕ) (f : Polynomial (AinfC p)) :
    ∀ᶠ A : Sample p 1 in atTop, ∀ s, ∃ x,
      WChip.Entry (l := n) (f.eval (w.z s)) j A x := by
  let D := Set.range fun s => proj p n j (f.eval (w.z s))
  have := (show D.Finite from tint_eval_finite ..).fintype
  suffices h : ∀ᶠ A : Sample p 1 in atTop, ∀ x : D,
      ∃ y, Stack.map p n A.embed y = x.val from
    h.mono fun _ e s => e ⟨_,s,rfl⟩
  refine eventually_all.mpr ?_
  rintro ⟨_,s,rfl⟩
  exact entry_eventually ..

lemma survey (j n : ℕ) (i : q.Ω → 𝓞 K →+ AinfC p)
    (hi : ∀ x, ∃ f : Polynomial (AinfC p), ∀ s, i s x = f.eval (w.z s)) :
    ∀ᶠ A : Sample p 1 in atTop, ∃ r : q.Ω → 𝓞 K →+ Stack p n A,
      ∀ s x, WChip.Entry (i s x) j A (r s x) := by
  obtain ⟨c,h⟩ := AddGroup.FG.out (H := 𝓞 K)
  have g (x) : ∀ᶠ A : Sample p 1 in atTop, ∀ s, ∃ y,
      WChip.Entry (l := n) (i s x) j A y := by
    obtain ⟨f,e⟩ := hi x
    simpa only [e] using capture w j n f
  filter_upwards [(eventually_all_finset c).mpr (fun x _ => g x)] with A k
  let m := (Stack.map p n A.embed).toAddMonoidHom
  have l := show Function.Injective m from Stack.map_injective _ _ A.injective
  let f s := (proj p n j).toAddMonoidHom.comp (i s)
  have a (s x) : ∃ y, m y = f s x :=
    have b : ⊤ ≤ m.range.comap (f s) := by
      rw [← h]
      exact (AddSubgroup.closure_le _).mpr (fun z hz => k z hz s)
    b (show x ∈ (⊤ : AddSubgroup _) from trivial)
  choose u e using a
  refine ⟨fun s =>
    { toFun := u s
      map_zero' := l (by rw [e,map_zero,map_zero])
      map_add' := fun _ _ => l (by rw [e,map_add,map_add,e,e]) }, e⟩

open Mesh Analysis.Langlands.Square Sight
variable {B : Bank} {O : Optic B p .base}

structure Aero (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Sample p 1) where
  s : ℝ
  h : ℝ
  g : Image
  width : (n+2 : ℝ) * Real.log p ≤ A.width
  nonneg : 0 ≤ h
  energy : h * Real.exp (-s) * (p:ℝ)^n ≤ Real.log p / 2
  mask : Mask g (Set.Ico s (s + Real.log p))
  cap : TopLE g h
  fit {u : ℝ} : 0 ≤ u → u ≤ 1 → WFit .base A n (u • g)

variable {n : ℕ} {A : Sample p 1}

lemma Aero.even [Control B.geo] [Split B.geo] [EmErrorTheorem] [O.OK] (q : d.Trial) (a : Aero p n A) :
    EvenLight q.J.h (fun s => O.stack A n (q.τ s • a.g)) := by
  have v s := a.fit (q.scale.nonneg s) (q.scale.le_one s)
  have H := O.laws.glass_stack A n
  refine ⟨fun s => (Em.c_zero ..).ge.trans (H.nonneg (v s)), ?_, ?_⟩
  · obtain ⟨_,u,_,_,b⟩ := (O.stack A n ((1 : ℝ) • a.g)).bounded
    refine ⟨max u 0, le_max_right .., fun s =>
      le_trans (H.mono (v s) (a.fit zero_le_one le_rfl) ?_)
        (b.trans (Em.c_le_c _ _ (le_max_left ..)))⟩
    filter_upwards [a.mask.nonneg] with x hx
    exact mul_le_mul_of_nonneg_right (q.scale.le_one s) hx
  · convert q.J.h.smul_mem (n * ∫ x, a.g x ∂rays) q.scale.mem using 1
    ext s
    rw [Em.rk_eq,H.lon_eq (v s)]
    simp only [Pi.smul_apply, smul_eq_mul, MeasureTheory.integral_const_mul]
    ring

lemma vane_smul (m : Marker K.G) {t u : ℝ} (hu : 0 ≤ u) :
    u • vane m t = vane m (u*t) := by
  ext z
  simp only [Pi.smul_apply, smul_eq_mul,vane, Slots.plate, Set.indicator]
  split
  · rw [mul_max_of_nonneg _ _ hu,mul_zero]
  · exact mul_zero _

lemma vane_aero (m : Marker K.G) {t : ℝ} (ht : 0 ≤ t)
    (le : t * Real.exp (-m.left) * (p:ℝ)^n ≤ Real.log p / 2)
    (w : (n+2 : ℝ) * Real.log p ≤ A.width) :
    ∃ a : Aero p n A, a.g = vane m t := by
  have L0 := log_prime_pos p
  have r := sub_le_iff_le_add'.mp (length_ok p m)
  refine ⟨⟨_,_,_,w,ht,le, ⟨(vane_strip p m t).toFrame, ?_⟩, ?_, ?_⟩,rfl⟩
  · refine .of_forall fun _ e => ?_
    unfold vane Slots.plate at e
    have z := (Set.mem_of_indicator_ne_zero e).2
    exact ⟨z.1,z.2.trans_le r⟩
  · exact .of_forall fun z => (vane_cap m t z).trans_eq (max_eq_left ht)
  intro u hu hu'
  rw [vane_smul m hu]
  have s := vane_strip p m (u*t)
  obtain ⟨_,nm,b⟩ := s.band
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ww : Real.log p ≤ A.width :=
    (le_mul_of_one_le_left L0.le (by linarith : (1:ℝ) ≤ n+2)).trans w
  refine ⟨s.toFrame, ⟨_, nm.mono ww,b⟩, fun _ =>
    Slots.energyLE_plate (stackBudget_pos ..).le (fun _ l => l.1)
      ((mul_le_of_le_one_left ht hu').trans ?_)⟩
  rw [← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg,
    stackBudget, le_div_iff₀ (by positivity)]
  exact le.trans ((half_le_self L0.le).trans (le_mul_of_one_le_left L0.le p1))

private lemma pick_offset (p : ℕ) [Fact p.Prime] (n : ℕ) (l t : ℝ) :
    ∃ j : ℕ, t * Real.exp (-(l + j * Real.log p)) * (p:ℝ)^n ≤ Real.log p / 2 := by
  have h : Tendsto (fun j : ℕ => l + j * Real.log p) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (log_prime_pos p))
  have v := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul t).mul_const ((p:ℝ)^n)
  rw [mul_zero,zero_mul] at v
  exact (v.eventually (ge_mem_nhds (half_pos (log_prime_pos p)))).exists

private lemma width (p : ℕ) [Fact p.Prime] (u : ℝ) :
    ∀ᶠ A : Sample p 1 in atTop, u ≤ A.width := by
  obtain ⟨A,h,_⟩ := Sample.large (p := p) (n := 1) u Set.finite_empty
  exact (eventually_ge_atTop A).mono fun _ e => h.trans (Sample.width_mono e)

/-- Evaluate the moving pilot by finite tests. -/
theorem pilot (R : Reed O) (m : Marker K.G) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (i : q.Ω → 𝓞 K →+ AinfC p)
    (hi : ∀ x, ∃ f : Polynomial (AinfC p), ∀ s, i s x = f.eval (w.z s)) :
    ∃ (j : ℕ) (A : Sample p 1) (a : Aero p n A)
      (r : q.Ω → 𝓞 K →+ Stack p n A),
      (∀ s x, WChip.Entry (i s x) j A (r s x)) ∧
      ∀ s, (R.tone n (vane m (q.τ s * t))).run (i s) =
        Echo.test (r s) (O.stack A n (q.τ s • a.g)) := by
  obtain ⟨j,e⟩ := pick_offset p n m.left t
  obtain ⟨A,wA,r,k⟩ := ((width p ((n+2) * Real.log p)).and (survey w j n i hi)).exists
  let m' := m.shift (-(j * Real.log p)) 1
  have e' : t * Real.exp (-m'.left) * (p:ℝ)^n ≤ Real.log p / 2 := by
    simpa [m',Marker.left_shift] using e
  obtain ⟨a,b⟩ := vane_aero m' ht e' wA
  refine ⟨j,A,a,r,k,fun s => ?_⟩
  have fs := a.fit (q.scale.nonneg s) (q.scale.le_one s)
  dsimp only [m'] at b
  rw [b,vane_smul _ (q.scale.nonneg s),vane_slide,neg_neg, ← Int.cast_natCast (R := ℝ) j] at fs ⊢
  refine R.pilot n (vane_strip p ..).toFrame A j fs _ _ (fun x l => ?_)
  rw [← Stack.coeff_map, k s x, coeff_proj]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets
open EN ALab
open Lab (Gate)

variable {Ω : Type} {G : Geo finiteKit} {H : Submodule ℝ (Ω → ℝ)}
    [EmErrorTheorem] [Control G] [Split G]
    {D X : Type} [AddCommGroup D] [Finite D] [AddCommGroup X] [Finite X]

/-- The graph criterion in the opposite order of factors. -/
lemma by_shear (j : JAction G H) (x : Ω → Em G (ofFinite X))
    (g : Ω → D →+ X)
    (h : ∀ e : Ω → Gate ((ofFinite X).lab.prod (ofFinite D).lab) ((ofFinite X).lab.prod (ofFinite D).lab),
      (∀ s y d, e s (y,d) = (y + g s d,d)) →
      j.good (fun s => push (e s).symm ((x s).state ⊗ₑ 0))) :
    BeamGood j (fun s => graph (g s) (x s)) := by
  let P := Gate.swap (ofFinite X).lab (ofFinite D).lab
  let Q s := (approxShear (.exact (Feed.errors G) (Echo.labHom (g s)))).gate
  have v := j.push P (h (fun s => P.trans ((Q s).trans P.symm)) (fun _ _ _ => rfl))
  refine j.congr v (fun s => ?_)
  unfold graph Feed.graph
  erw [Em.state_act, Em.state_pair, Em.state_c, anchor_zero]
  change push P (push ((P.trans (Q s).symm).trans P.symm) _) = _
  rw [push_trans,push_push_symm,push_trans]
  congr 1
  exact push_swap ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
