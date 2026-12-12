module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.EdgeIsotopy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.BoundaryParameters
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.BoundaryRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Kinetic proof

*Arithmetic estimates* L7204.

Use edges in turn (`DialCore`, `Lower`: here enhance with smooth
dependence on time).
Get a family of diffeomorphisms, then take velocity — the field extends
the edge fields and comes pre-integrated.

Compact inversion: IFT with Mathlib injectivity thickening
(cf. BlueTheorem, OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian, OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.Topo.Shift).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

local notation "I" => Icc (0:ℝ) 1

section Inversion
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma windBack {K : Set E} (compact : IsCompact K)
    {F : E → E} (smooth : ∀ x ∈ K, ContDiffAt ℝ ∞ F x)
    (inj : InjOn F K)
    (regular : ∀ x ∈ K, Function.Injective (fderiv ℝ F x)) :
    ∃ G : E → E, LeftInvOn G F K ∧ ∀ x ∈ K, ContDiffAt ℝ ∞ G (F x) := by
  have := FiniteDimensional.complete ℝ E
  have strict x (hx : x ∈ K) : ∃ L : E ≃L[ℝ] E, HasStrictFDerivAt F (L : E →L[ℝ] E) x :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ F x).toLinearMap
      (regular x hx)).toContinuousLinearEquiv, (smooth x hx).hasStrictFDerivAt (by simp)⟩
  obtain ⟨U,op,sub,j⟩ := inj.exists_isOpen_superset compact
    (fun _ h => (smooth _ h).continuousAt) (fun x hx => by
      obtain ⟨L,d⟩ := strict x hx
      exact ⟨_, d.eventually_left_inverse, LeftInvOn.injOn (fun _ h => h)⟩)
  refine ⟨_, fun _ hx => j.leftInvOn_invFunOn (sub hx), fun x hx => ?_⟩
  obtain ⟨L,d⟩ := strict x hx
  exact ((smooth x hx).to_localInverse d.hasFDerivAt (by simp)).congr_of_eventuallyEq
    (d.localInverse_unique (mem_of_superset (op.mem_nhds (sub hx)) j.leftInvOn_invFunOn))

lemma addVelocity {A : Set E} (compact : IsCompact A) (r : ℝ → E → E)
    (smooth : ∀ t ∈ I, ∀ x ∈ A, ContDiffAt ℝ ∞ (Function.uncurry r) (t,x))
    (bij : ∀ t ∈ I, BijOn (r t) A A)
    (regular : ∀ t ∈ I, ∀ x ∈ A, Function.Injective (fderiv ℝ (r t) x))
    (start : EqOn (r 0) id A) :
    ∃ m : Motion A, m.run = r := by
  let p := Function.uncurry r
  let F (z : ℝ × E) := (z.1, p z)
  obtain ⟨G,left,rev⟩ : ∃ G, LeftInvOn G F (I ×ˢ A) ∧
      ∀ z ∈ I ×ˢ A, ContDiffAt ℝ ∞ G (F z) := by
    refine windBack (isCompact_Icc.prod compact)
      (fun _ h => contDiffAt_fst.prodMk (smooth _ h.1 _ h.2)) ?_ ?_
    · rintro ⟨t,x⟩ ⟨ht,hx⟩ ⟨s,y⟩ ⟨_,hy⟩ e
      obtain rfl : t = s := congrArg Prod.fst e
      exact Prod.ext rfl ((bij _ ht).injOn hx hy (congrArg Prod.snd e))
    · rintro ⟨t,x⟩ ⟨ht,hx⟩
      let L := fderiv ℝ p (t,x)
      have d : HasFDerivAt p L (t,x) := ((smooth _ ht _ hx).differentiableAt (by simp)).hasFDerivAt
      have j : Function.Injective (fun v => L (0,v)) := by
        have e := d.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
        have h := regular _ ht _ hx
        change HasFDerivAt (r t) _ x at e
        rw [e.fderiv] at h
        exact h
      rw [(hasFDerivAt_fst.prodMk d).fderiv]
      rintro ⟨s,v⟩ ⟨s',w⟩ e
      obtain rfl : s = s' := congrArg Prod.fst e
      refine Prod.ext rfl (j ?_)
      change L (0,v) = L (0,w)
      rw [← show (s,v) - (s,0) = (0,v) by simp, ← show (s,w) - (s,0) = (0,w) by simp,
        map_sub, map_sub, show L (s,v) = L (s,w) from congrArg Prod.snd e]
  let g t y := (G (t,y)).2
  have back {t} (h : t ∈ I) : InvOn (g t) (r t) A A ∧ MapsTo (g t) A A := by
    have l : LeftInvOn (g t) (r t) A := fun x hx =>
      congrArg Prod.snd (left (show (t,x) ∈ I ×ˢ A from ⟨h,hx⟩))
    have q y (hy : y ∈ A) : r t (g t y) = y ∧ g t y ∈ A := by
      obtain ⟨x,hx,rfl⟩ := (bij t h).surjOn hy
      rw [l hx]; exact ⟨rfl,hx⟩
    exact ⟨⟨l,fun _ hy => (q _ hy).1⟩,fun _ hy => (q _ hy).2⟩
  have gc {t y} (ht : t ∈ I) (hy : y ∈ A) :
      ContDiffAt ℝ ∞ (Function.uncurry g) (t,y) := by
    obtain ⟨x,hx,rfl⟩ := (bij _ ht).surjOn hy
    exact (rev (t,x) ⟨ht,hx⟩).snd
  refine ⟨⟨r, g, fun t y => fderiv ℝ p (t,g t y) (1,0),
    fun ht hx => smooth _ ht _ hx, gc, ?_, start, bij _, fun ht =>
      (back ht).1.symm.bijOn (back ht).2 (bij _ ht).mapsTo, fun ht => (back ht).1, ?_⟩, rfl⟩
  · intro t y ht hy
    exact (((smooth _ ht _ ((back ht).2 hy)).fderiv_right (m := ∞) (by simp)).comp (t,y)
      (contDiffAt_fst.prodMk (gc ht hy))).clm_apply contDiffAt_const
  · intro t x ht hx
    rw [(back ht).1.1 hx]
    exact (((smooth _ ht _ hx).differentiableAt (by simp)).hasFDerivAt.comp t
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const x t))).hasDerivAt

end Inversion

structure Slides (H : ℝ → ℝ) (m : Motion I) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry m.run)
  dial {t} : t ∈ I → Dial (m.run t)
  begin_zero : m.run 0 = id
  interp (t) {x} : x ∈ I → m.run t x = (1-t)*x + t*H x

lemma intervalMotion {H : ℝ → ℝ}
    (sm : ContDiffOn ℝ ∞ H I) (ends : H 0 = 0 ∧ H 1 = 1)
    (pos : ∀ x ∈ I, 0 < derivWithin H I x) :
    ∃ m, Slides H m := by
  obtain ⟨g,d,q⟩ := extend_Icc sm
  have a : g 0 = 0 := (q (by simp)).trans ends.1
  have b : g 1 = 1 := (q (by simp)).trans ends.2
  let r t x := (1-t)*x + t*g x
  have s : ContDiff ℝ ∞ (Function.uncurry r) := by unfold r Function.uncurry; fun_prop
  have h {t} (ht : t ∈ I) : Dial (r t) := by
    refine ⟨by unfold r; fun_prop, by simp [r,a], by simp [r,b], ?_⟩
    intro x hx
    have dg := (d.differentiable (by simp) x).hasDerivAt
    have p := pos x hx
    rw [((dg.hasDerivWithinAt.congr q.symm (q.symm hx)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx))] at p
    have dr : HasDerivAt (r t) _ x := ((hasDerivAt_id' x).const_mul (1-t)).add (dg.const_mul t)
    rw [dr.deriv,mul_one]
    rcases ht.1.eq_or_lt with eq|lt
    · simp [← eq]
    · exact add_pos_of_nonneg_of_pos (by linarith [ht.2]) (mul_pos lt p)
  have start : r 0 = id := by ext; simp [r]
  obtain ⟨m,e⟩ := addVelocity isCompact_Icc r
    (fun _ _ _ _ => s.contDiffAt)
    (fun _ ht => ⟨(h ht).maps, (h ht).strict.injOn, (h ht).image.symm.subset⟩)
    (fun _ ht _ hx y z eq => by
      rw [fderiv_eq_smul_deriv,fderiv_eq_smul_deriv] at eq
      exact mul_right_cancel₀ ((h ht).pos hx).ne' eq)
    (by rw [start]; exact fun _ _ => rfl)
  refine ⟨m, by rwa [e], fun ht => by rw [e]; exact h ht, by rwa [e], ?_⟩
  intro t x hx
  simp [e,r,q hx]

section
variable {H : ℝ → ℝ} {m : Motion I}

lemma Slides.speed (h : Slides H m) {t x} (ht : t ∈ I) (hx : x ∈ I) :
    m.velocity t x = H (m.rev t x) - m.rev t x := by
  obtain ⟨y,hy,rfl⟩ := (m.bij ht).surjOn hx
  rw [(m.inverses ht).1 hy]
  apply (m.derivative ht hy).unique
  simp_rw [fun s => h.interp s hy]
  convert (((hasDerivAt_id' t).const_sub 1).mul_const y).add
    ((hasDerivAt_id' t).mul_const (H y)) using 1
  ring

open Lower

lemma Slides.turnSmooth (h : Slides H m) (j) {t z}
    (ht : t ∈ I) (hz : z ∈ patch) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => turn (m.run p.1) j p.2) (t,z) := by
  have a : ContDiff ℝ ∞ (alt j) := weight_smooth _
  have b : ContDiff ℝ ∞ (foot j) := weight_smooth _
  have n := (den (h.dial ht) ((region j).mp hz).1).ne'
  have d := h.smooth
  unfold turn slide
  fun_prop (disch := exact n)

end

open Lower

variable {H : Fin 3 → ℝ → ℝ} {m : Fin 3 → Motion I}

-- Original Dial.fill, with time dependence. Now used to obtain that result too.
lemma sweep (h : ∀ j, Slides (H j) (m j)) (S : Finset (Fin 3)) :
    ∃ r : ℝ → ℂ → ℂ,
      (∀ t ∈ I, ∀ z ∈ patch, ContDiffAt ℝ ∞ (Function.uncurry r) (t,z)) ∧
      r 0 = id ∧ (∀ t ∈ I, ShortCalibration (r t)) ∧
      ∀ t ∈ I, ∀ j x, x ∈ I →
        r t (edge j x) = edge j (if j ∈ S then (m j).run t x else x) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => id, fun _ _ _ _ => contDiffAt_snd,rfl,
      fun _ _ => ShortCalibration.id,by simp⟩
  | @insert k S n ih =>
    obtain ⟨r,sm,start,a,b⟩ := ih
    refine ⟨fun t => r t ∘ turn ((m k).run t) k,?_,?_,
      fun _ ht => (a _ ht).comp (twirl ((h k).dial ht) k),?_⟩
    · intro t ht z hz
      exact (sm t ht _ ((bij ((h k).dial ht) k).mapsTo hz)).comp (t,z)
        (contDiffAt_fst.prodMk ((h k).turnSmooth k ht hz))
    · simp only [start,(h k).begin_zero]
      have slide_id (c s) : slide id c s = s := by simp [slide]; ring
      funext z
      simp [turn,slide_id]
    · intro t ht j x hx
      simp only [Function.comp_apply]
      by_cases e : j = k
      · subst j
        simp [Lower.self ((h k).dial ht), b t ht _ _ (((m k).bij ht).mapsTo hx), n]
      · rw [other ((h k).dial ht) e hx,b t ht _ _ hx]
        simp [e]

public theorem Kinetic.of_prerequisites : Kinetic where
  extend H smooth ends pos := by
    choose m h using fun j => intervalMotion (smooth j) (ends j) (pos j)
    obtain ⟨r,sm,start,a,b⟩ := sweep h Finset.univ
    have d t (ht : t ∈ I) z (hz : z ∈ patch) : 0 < (fderiv ℝ (r t) z).det :=
      by simpa using ((a _ ht).signed hz).pos
    obtain ⟨w,e⟩ := addVelocity isCompact_patch r sm (fun t ht => (a t ht).bij)
      (fun t ht z hz => ((fderiv ℝ (r t) z).toContinuousLinearEquivOfDetNeZero
        (d t ht z hz).ne').injective)
      (fun _ _ => congrFun start _)
    subst r
    simp only [Finset.mem_univ,ite_true] at b
    refine ⟨⟨m,fun j {_ _} _ hx => (h j).interp _ hx, fun j => (h j).speed, ?_,
      w,fun j {_ _} ht hx => b _ ht j _ hx, ?_, ?_, fun ht hz => d _ ht _ hz⟩⟩
    · intro j t ht
      have z : (0:ℝ) ∈ I := by simp
      have u : (1:ℝ) ∈ I := by simp
      have l := ((m j).inverses ht).1 z
      have r := ((m j).inverses ht).1 u
      rw [((h j).dial ht).zero] at l
      rw [((h j).dial ht).one] at r
      simp [(h j).speed ht z,(h j).speed ht u,l,r,ends]
    · intro j x hx
      simp [b 1 (by simp) j x hx,(h j).interp 1 hx]
    · intro j t x ht hx
      obtain ⟨y,hy,rfl⟩ := ((m j).bij ht).surjOn hx
      rw [← b _ ht j _ hy]
      refine (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
        (w.derivative ht (edge_mem j hy)).hasDerivWithinAt ?_
      have speed := (edge_deriv j _).scomp t ((m j).derivative ht hy)
      exact speed.hasDerivWithinAt.congr (fun s hs => b s hs j y hy) (b t ht j y hy)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
