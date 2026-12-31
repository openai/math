module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Packet
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.LocalPacket
public import OAI.NumberTheory.Langlands.MGL.ThetaAPI
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.AddCharacter.GlobalCharacterProduct
import OAI.NumberTheory.Langlands.Adele.GlobalStdCharacter
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.ParabolicMap
import OAI.NumberTheory.Langlands.HilbRepCentral

/-!
# Construction of the wave input
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open RepresentationTheory.Langlands

open _root_.NumberField Filter MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : AutoFamily F n} {ψ : AddCharacter (Adele F)}
  {W : MGL n (Adele F) → ℂ} {w : Pieces F n}

private lemma prod_congr {a b : Place F → ℂ} {c} (h : HasProd a c) (e : ∀ v, a v = b v) :
    HasProd b c := funext e ▸ h

section Product

open scoped _root_.Topology

variable (h : RS.Factored W w 1)
include h

private lemma prod_value (g) : HasProd (fun v ↦ w v (eval v g)) (W g) := by
  have hf : Function.HasFiniteMulSupport (fun v ↦ w v (eval v g)) := h.eventually g
  rw [h.eq g, one_mul, ← tprod_eq_finprod (L := .unconditional _) hf]
  exact (multipliable_of_hasFiniteMulSupport hf).hasProd

private lemma prod_continuous : Continuous W := by
  rw [continuous_iff_continuousAt]
  intro g
  have : ∀ᶠ p in 𝓝 g ×ˢ (cofinite : Filter (Place F)), w p.2 (eval p.2 p.1) = 1 := by
    filter_upwards [eventually_maxK_prod tendsto_id, tendsto_snd.eventually h.normalized]
      with p hp he
    exact he _ hp
  obtain ⟨_, hx, q, hq, he⟩ := eventually_prod_iff.mp this
  have hf : Set.Finite {v | ¬ q v} := hq
  have hc : Continuous (fun g ↦ ∏ v ∈ hf.toFinset, w v (eval v g)) :=
    continuous_finsetProd _ (fun v _ ↦ (h.continuous v).comp (by fun_prop))
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [hx] with x hx
  rw [h.eq x, one_mul, finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset)]
  intro v hv
  exact hf.mem_toFinset.mpr (fun hq ↦ hv (he hx hq))

variable (s : ∀ v, LocalSeed (π v) (ψ.loc v) (w v))
include s

private lemma prod_wh : ψ.IsWhittaker W := by
  intro u g
  have hw : HasProd (fun v ↦ ((ψ.loc v) (simpleSum u.val v) : ℂ))
      (ψ (simpleSum u.val) : ℂ) :=
    (ψ.hasProd_loc _).map Circle.coeHom continuous_subtype_val
  apply (prod_value h _).unique
  refine prod_congr (hw.mul (prod_value h g)) (fun v ↦ ?_)
  have e : simpleSum (eval v u.val) = simpleSum u.val v :=
    simpleSum_map (Adele.eval v).toRingHom u.val
  have m : eval v u.val ∈ unip n v.Comp := map_mem_unip _ u.prop
  rw [map_mul, (s v).wh.eq m, e]

private lemma prod_central (z : Idele F) : ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ g, W (scalar (Fin n) z * g) = c * W g := by
  have hz : HasProd (fun v ↦ ((π v).central (z v) : ℂ)) (W (scalar (Fin n) z)) := by
    refine prod_congr (prod_value h _) (fun v ↦ ?_)
    simpa [eval_scalar, (s v).one] using (s v).central (z v) 1
  refine ⟨W (scalar (Fin n) z),
    (hz.map (normHom : ℂ →*₀ ℝ) continuous_norm).unique ?_, fun g ↦ ?_⟩
  · change HasProd (fun v ↦ ‖((π v).central (z v) : ℂ)‖) 1
    simp [fun v ↦ (π v).central_unitary (z v)]
  · apply (prod_value h _).unique
    refine prod_congr (hz.mul (prod_value h g)) (fun v ↦ ?_)
    rw [map_mul, eval_scalar, (s v).central]

end Product

theorem construction [NeZero n] [HaveTheta F]
    [Satake.Classify] [Satake.Unramified] [Satake.Law] [GK.Theory]
    [BZ.AllBasicTheory] [BZ.AllExponentBound] [HasNonarchAdmissibility]
    [ArchGL.Decay] [RS.PairTheory F] :
    Construction F n := by
  intro S π h
  let ψ := Adele.stdCharacter F
  have hψ : ψ.IsGlobal := Adele.stdCharacter_isGlobal F
  have std v : ψ.loc v = stdCharacter v.Comp := Adele.stdCharacter_loc v
  have hn v : ψ.loc v ≠ 1 := (std v).symm ▸ stdCharacter_ne_one _
  have generic := RS.PairTheory.generic π h.tempered
  choose wa ha sa using fun v : InfinitePlace F ↦
    infinite_seed (generic v) (h.tempered v) (hn v)
  choose wf hf sf rf using fun v : FinPlace F ↦
    finite_seed (NeZero.pos _) (generic v) (h.tempered v) (hn v)
  let w : Pieces F n
    | .finite v => wf v
    | .infinite v => wa v
  have s (v) : LocalSeed (π v) (ψ.loc v) (w v) := by
    cases v with
    | finite v => exact sf v
    | infinite v => exact sa v
  have reg : ∀ᶠ v : FinPlace F in cofinite, TakeRegular (w v) := by
    filter_upwards [h.sphericalAE, hψ.eventually_conductor_eq_zero] with v hv he
    exact rf v hv he
  let W := fun g ↦ 1 * ∏ᶠ v, w v (eval v g)
  have f : RS.Factored W w 1 := by
    refine ⟨fun v ↦ (s v).continuous, Place.eventually_iff_finite.mpr ?_, fun _ ↦ rfl⟩
    filter_upwards [reg] with v hv k hk
    simpa [(s v).one] using hv.right k hk 1
  have good : IsGoodWhittaker ψ W := ⟨prod_continuous f, prod_wh f s,
    HaveTheta.decay_of_local w f.normalized (fun v ↦ (s v).decay)
      ⟨_, Place.eventually_iff_finite.mpr (reg.mono fun _ hr ↦ hr.estimate)⟩ 1⟩
  exact ⟨ψ, W, w,
    ⟨hψ, good, by simp [W, fun v ↦ (s v).one], prod_central f s⟩,
    std, f, HaveTheta.tilde good, fun v ↦ (s v).wh,
    ⟨hf, reg.mono (fun v hr ↦ ⟨(s v).one, hr.right⟩)⟩, ha⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
