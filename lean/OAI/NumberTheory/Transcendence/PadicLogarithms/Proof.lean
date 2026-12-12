module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.SplitDrop
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.WorldProof
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-! # The logarithm estimate

Assembly of the local law. Here is a summary (the strategy also draws
on the sensor method for Mumford–Tate groups from paper 1):

* Reduce failure to a trial, which in particular has a sequence of
  de Rham rows of value super-small against the monomial vector of
  local logarithms (`Trial`).
* The torus construction supplies worlds for this monomial
  representation (`Torus.Spec` with `Box.rep`).
* In this file: apply archimedean rigidity to these worlds, deriving
  Galois-induced stability of the lattice W of horizontal directions.
  Use Kummer theory to get sufficiently many affine actions under
  which W is stable.
* Such stability is impossible, by `SplitDrop`. Roughly: the worlds
  see the full codimension of W in archimedean separated readings,
  but at p they can bridge to split worlds where one dimension has
  effectively disappeared. This disparity is forbidden by the mobile
  sensor principle.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Trial Box
open Arith Mobile MixedTate.Kalman LoopD
open Matrix Filter
open Real (exp)

private def two : Nat.Primes := ⟨2, Nat.prime_two⟩

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ} (T : Trial p K d)

private abbrev gal (s : ℕ) :=
  (rep d).gal T.logData (level s two)

variable [NumberField K]

/-- Obtain rigidity for this representation. -/
private lemma eventually_rigid
    (torus : Torus.Spec) (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw) :
    ∀ᶠ s : ℕ in atTop,
      ((2:ℝ)^s * (alphabet s:ℝ)^100 ≤ level s two) ∧
      ∀ᶠ B : ℝ in atTop, Rigid s two K T.P (gal T s) B := by
  obtain ⟨s₀, hs₀⟩ := torus K _ _ (rep d) T.logData
  filter_upwards [law, scale, ctrl, eventually_ge_atTop s₀,
    eventually_ge_atTop two.val, eventually_ge_atTop (Fintype.card (Box d))]
    with s law scale ctrl hs ht hd
  have sc := scale two ht 1 le_rfl (Box d) hd
  refine ⟨sc.fixed_lift, ?_⟩
  have hov : Tendsto (overhead s) atTop atTop := by
    rw [show overhead s = (fun b => exp ((s:ℝ)^25000) * b) by funext; rw [overhead_def]]
    exact (tendsto_id.const_mul_atTop (Real.exp_pos ((s:ℝ)^25000)))
  filter_upwards [eventually_ge_atTop 1, hov.eventually
    (hs₀ s hs _ _ sc.log_level sc.log_alphabet)] with B hB wh
  have sc := scale two ht B hB (Box d) hd
  change (cfg s two B).Valid _ → Torus.HasWorlds _ _ (cfg s two B) at wh
  obtain ⟨J, _, _, _, hJ, w, w', hw, -⟩ := wh sc.valid
  have wp : w.P false = T.P := hw.period
  rw [← wp]
  refine ctrl two K _ _ _ ((rep d).isLocallyConstant_gal _ _).continuous B ?_
  exact law two B K _ J w (gal T s)
    ⟨hJ, hw.valid, hw.height.trans sc.cap_margin, hw.localizes, hw.remarks⟩ hw.good

/-- A fixed Betti vector reachable from W at all levels is in W. -/
private lemma of_reachable
    (torus : Torus.Spec) (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw)
    (x y : Box d → ℤ) (hx : x ∈ T.W)
    (hr : ∀ s, ivec _ y ∈ reachable s two K (gal T s) x) : y ∈ T.W := by
  by_contra hy
  obtain ⟨C, hsep⟩ := T.separation hy
  let C' := max 1 C
  have lim : Tendsto (fun m => C' * T.b m) tail atTop :=
    T.tail_b.const_mul_atTop (by unfold C'; positivity)
  have e : Tendsto (fun s : ℕ => (2:ℝ)^s) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [eventually_rigid T torus law scale ctrl,
    eventually_ge_atTop two.val, eventually_ge_atTop (Fintype.card (Box d) ^ 2),
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
      (eventually_ge_atTop (Module.finrank ℚ K)),
    eventually_all.mpr (fun i => e.eventually (eventually_ge_atTop ‖x i‖)),
    eventually_all.mpr (fun i => e.eventually (eventually_ge_atTop ‖y i‖))]
    with s rigid tp dim deg xshort yshort
  suffices ∀ᶠ _ in tail, False from this.exists.choose_spec
  filter_upwards [lim.eventually rigid.2,
    T.tail_b.eventually (eventually_ge_atTop 1),
    (T.mem_W x).mp hx (precision s * C'), hsep]
    with m rigid' hb tiny sep
  have bB : T.b m ≤ C' * T.b m := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have map : (fun i => (T.row qbar m i : ℂ)) = T.row ℂ m :=
    funext (T.map_row qbar.val.toRingHom m)
  refine rigid' (T.row qbar m) x y
    ⟨dim, tp, deg, hb.trans bB, ?_, ?_, xshort, ?_, ?_, ?_⟩ (hr s)
  · intro i
    rw [congrFun map i, T.row_apply]
    exact K.intCast_mem _
  · exact (affineHeight_intCast_le qbar (by positivity) (T.f_bound m)).trans bB
  · rw [map, ← mul_assoc]
    exact tiny
  · intro i
    exact (mul_le_mul_of_nonneg_right (yshort i) (by positivity)).trans rigid.1
  · rw [map]
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) sep
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Kummer produces a dense set of stable transformations. -/
private lemma stable
    (torus : Torus.Spec) (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw) :
    T.Stable := by
  obtain ⟨D, hD, E, hE, kum⟩ := T.logData.exists_gal T.independent
  refine ⟨Set.range (fun j : ℕ => (↑(2*j+1) : ℤ) ^ E),
    Set.range (fun x : ℤ => D * x), ?_, ?_, ?_⟩
  · apply Set.infinite_range_of_injective
    apply StrictMono.injective
    intro x y h
    exact pow_left_strictMonoOn₀ hE.ne' (by simp; omega) (by simp; omega) (by omega)
  · exact Set.infinite_range_of_injective (mul_right_injective₀ (by positivity))
  rintro _ ⟨j, rfl⟩ a ha x hx
  choose b hb using ha
  refine of_reachable T torus law scale ctrl x _ hx fun s => ?_
  let n := primary s two
  let c : (ZMod n)ˣ := ZMod.unitOfCoprime (2*j+1)
    ((Nat.coprime_two_right.mpr ⟨j, rfl⟩).pow_right _)
  obtain ⟨σ, ha', hc⟩ := kum n (NeZero.pos _) (ivec _ b) c
  have hg : ((gal T s σ).val.map (project s two)) =
      (rep d).mat (c ^ E) (D • ivec (ZMod n) b) := by
    have he := (rep d).map_gal T.logData (primary_dvd_level s two) σ
    rw [AffRep.gal_apply (n := primary s two), ha', hc] at he
    exact congrArg Units.val he
  have cc : (Int.castRingHom (ZMod n)) ((↑(2*j+1) : ℤ)^E) = (c ^ E : (ZMod n)ˣ) := by
    rw [map_pow, Units.val_pow_eq_pow_val]
    dsimp only [c]
    erw [ZMod.coe_unitOfCoprime]
    simp
  have ab : (fun i => Int.castRingHom (ZMod n) (a i)) = D • ivec _ b := by
    funext i
    rw [← hb]
    simp [ivec_apply]
  rw [ivec_mulVec, map_raw, cc, ab, raw_eq, ← hg, smul_mulVec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

public theorem LocalLaw.assemblyStep
    (torus : Torus.Spec) (mobile : MobilePrinciple)
    (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw) :
    LocalLaw := by
  apply localLaw_of_no_trial
  intro p _ K _ I _ _ d _ T
  exact (stable T torus law scale ctrl).impossible torus mobile

end OAI.NumberTheory.Transcendence.PadicLogarithms
