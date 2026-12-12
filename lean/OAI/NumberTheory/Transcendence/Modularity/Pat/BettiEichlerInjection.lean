module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiEdge
import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiCauchy
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.EichlerFourier
import OAI.NumberTheory.Transcendence.Modularity.Aut.GReduction
import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeBar
import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeUnitary

/-!
# Positive-weight period comparison, via Cauchy transforms of edges

The transforms produce cusp forms. Transform both the edge and
its conjugate; joint vanishing detects constant edge. Thus going from
pairs of cusp forms to symbols via periods, then back by transforms,
gives an injection: constant edge detects the zero pair by Fourier
(`MumfordTate.CForms.Eichler`).
At each level this composite is therefore an isomorphism; we don't
need its precise normalization.

Result: `EichlerInjection` (all weights by also using LLC in weight two).
-/

noncomputable section

open UpperHalfPlane Filter Topology CongruenceSubgroup
open scoped MatrixGroups ComplexConjugate Manifold

namespace OAI.NumberTheory.Transcendence.Modularity

open MixedTate.Modular GLAd GLQr

/-! ## Cusp form criterion -/

open ModularForm

theorem A.of_slash {k : ℕ} {f : GLAd → ℍ → ℂ}
    (hl : IsLocallyConstant f)
    (hd : ∀ g, MDiff (f g))
    (hv : ∀ g, IsZeroAtImInfty (f g))
    (hs : ∀ (a : GLQr) g, f (ad a * g) = f g ∣[(k : ℤ)] adj a.val) :
    A.IsForm k f := by
  have hsl (g) (γ : SL(2, ℤ)) : f g ∣[(k : ℤ)] γ = f (ad (sl γ⁻¹) * g) := by
    rw [hs, sl_qsl, adj_qsl, inv_inv, slash_qsl]
  refine ⟨fun g => ⟨hd g, ?_, ?_⟩, hs, hl⟩
  · intro c hc
    exact (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr (fun γ _ => by rw [hsl]; exact hv _)
  · have h : ∀ᶠ x in 𝓝 (1:GLAd), f (x * g) = f g :=
      ((hl {f g}).preimage (continuous_id.mul continuous_const)).mem_nhds (by simp)
    obtain ⟨N, hN, h⟩ := Kp_basis.mem_iff.mp h
    have : NeZero N := ⟨hN⟩
    exact ⟨N, this, fun γ hγ => (hsl _ _).trans (h ((ad_mem_Kp N _).mpr
      ⟨_, Γ(N).inv_mem hγ, rfl⟩))⟩

namespace Pat.Kappa.Transform

open MumfordTate.CForms DP BoundaryCauchy
open scoped BoundedContinuousFunction

variable {m : ℕ} (hm : 0 < m) (c : Sym m)

theorem null (v : V m) : Null m (fun x => slopeEval x v) := by
  simp_rw [← into_eval, Eichler.eval, Eichler.tensor_slope]
  refine Null.sum fun b => (Null.neg_power ?_).mul_const _
  exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le

def input (hm : 0 < m) (c : Sym m) (g : GLAd) : ℝ →ᵇ ℂ := {
  toFun := edge hm c g
  continuous_toFun := edge_continuous ..
  map_bounded' := by
    obtain ⟨C, h⟩ := Metric.isBounded_iff.mp (edge_bounded hm c g)
    exact ⟨C, fun _ _ => h (Set.mem_range_self _) (Set.mem_range_self _)⟩ }

def form (hm : 0 < m) (c : Sym m) (g : GLAd) (z : ℍ) : ℂ :=
  transform m (edge hm c g) z

theorem move (g h) : form hm ((Sym m).ρ h c) g = form hm c (g * h) := by
  funext z
  rw [form, form, edge_shift]

theorem lc : IsLocallyConstant (form hm c) := by
  rw [show form hm c = fun g => form hm ((Sym m).ρ g c) 1 from
    funext fun _ => by rw [move, one_mul]]
  exact ((smooth m).lc c).comp (fun d => form hm d 1)

theorem zero (g) : IsZeroAtImInfty (form hm c g) :=
  limit (input hm c g) tendsto_comap

theorem holo (g) : MDiff (form hm c g) := by
  have h : DifferentiableOn ℂ (transform m (edge hm c g)) {z | 0 < z.im} :=
    fun z hz => (BoundaryCauchy.deriv (input hm c g) hz).differentiableAt.differentiableWithinAt
  exact mdifferentiable_iff.mpr (h.congr fun z hz => by
    change form hm c g (ofComplex z) = _
    rw [form, ofComplex_apply_of_im_pos hz])

theorem upper {a : GLQr} (ha : a.val 1 0 = 0) (g z) :
    form hm c (ad a * g) (real a • z) =
      (a.val.det.val : ℂ)⁻¹ * denom (real a) z ^ (m + 2) * form hm c g z := by
  have hp : 0 < (gradient a : ℝ) := Rat.cast_pos.mpr (slope_pos ha)
  have h := affine (m := m) (z := (z : ℂ)) hp _ _ (edge_upper hm c ha g)
  simp only [Complex.ofReal_ratCast] at h
  rw [form, form, smul_upper ha]
  refine h.trans (congrArg (· * _) ?_)
  have hd : (a.val 1 1 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (br_ne ha)
  have ht : (a.val 0 0 : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (div_ne_zero_iff.mp (slope_pos ha).ne').1
  rw [gradient, Rat.cast_div, det_upper ha, Rat.cast_mul, denom_upper ha, div_pow]
  field_simp

  ring

theorem swap (g z) :
    form hm c (ad s * g) (real s • z) =
      (s.val.det.val : ℂ)⁻¹ * denom (real s) z ^ (m + 2) * form hm c g z := by
  have d : denom (real s) z = -(z : ℂ) := by simp [denom, mat_s]
  have e : s.val.det.val = 1 := by simp [s]
  rw [d, e, Rat.cast_one, inv_one, one_mul]
  refine BoundaryCauchy.swap (input hm c g) (input hm c (ad s * g))
    (null _) (fun _ => edge_s hm c g) z.im_pos (real s • z).im_pos ?_
  rw [coe_smul_of_det_pos (real_pos s), d]
  simp [num, mat_s]

theorem slash_of (a : GLQr) (g)
    (h : ∀ z, form hm c (ad a * g) (real a • z) =
      (a.val.det.val : ℂ)⁻¹ * denom (real a) z ^ (m + 2) * form hm c g z) :
    form hm c (ad a * g) = form hm c g ∣[((m + 2 : ℕ) : ℤ)] adj a.val := by
  funext z
  obtain ⟨z, rfl⟩ := MulAction.surjective (real a) z
  rw [h, real_eq_toReal, slash_adj_apply a.property, zpow_natCast]

theorem isForm : A.IsForm (m + 2) (form hm c) := by
  refine A.of_slash (lc hm c) (holo hm c) (zero hm c) (fun a => ?_)
  induction a using gen with
  | upper a ha => exact fun g => slash_of _ _ _ _ (upper hm c ha _)
  | swap => exact fun g => slash_of _ _ _ _ (swap hm c g)
  | mul a b ha hb =>
    intro; rw [map_mul, mul_assoc, ha, hb, Subgroup.coe_mul, adj_mul, SlashAction.slash_mul]

def single (hm : 0 < m) : Sym m →ₗ[ℂ] A.rep (m + 2) where
  toFun c := ⟨_, isForm hm c⟩
  map_add' c d := Subtype.ext (funext fun g => funext fun z => by
    change transform m (edge hm (c + d) g) z = _
    rw [edge_add]
    exact transform_add (input hm c g) (input hm d g) z.im_pos)
  map_smul' r c := Subtype.ext (funext fun g => funext fun z => by
    change transform m (edge hm (r • c) g) z = _
    rw [edge_smul, transform_smul]; rfl)

theorem single_move (g) :
    single hm ((Sym m).ρ g c) = (A.rep (m + 2)).ρ g (single hm c) :=
  Subtype.ext (funext fun _ => move ..)

def down (hm : 0 < m) : (Sym m).Hom' (pair m) :=
  Rep.hom _ _ (LinearMap.pi ![single hm, A.bar.comp ((single hm).comp (bar m))]) (by
    intro g c
    funext i
    fin_cases i
    · exact single_move ..
    · change A.bar (single hm (bar m _)) = _
      rw [bar_ρ, single_move, A.bar_ρ]
      rfl)

theorem ker (h : down hm c = 0) : IsConstant hm c := by
  have h₁ : single hm c = 0 := congrFun h 0
  have h₂ : A.bar (single hm (bar m c)) = 0 := congrFun h 1
  have h₂ : single hm (bar m c) = 0 := by rw [← A.bar_bar (single hm _), h₂, map_zero]
  intro g
  refine detect (m := m) (input hm c g) (fun z hz =>
    congrArg (fun f : A.rep (m + 2) => f.val g ⟨z, hz⟩) h₁) (fun z hz => ?_)
  change transform m (fun x => conj (edge hm c g x)) z = 0
  rw [← edge_bar]
  exact congrArg (fun f : A.rep (m + 2) => f.val g ⟨z, hz⟩) h₂

/-! ## Period injection -/

abbrev lift (m : ℕ) := Period.lift (m := m) (A.smooth _)

def up (m : ℕ) : (pair m).Hom' (Sym m) :=
  Rep.hom _ _
    ((lift m).toLinearMap.comp (LinearMap.proj 0) +
     ((bar m).comp ((lift m).toLinearMap.comp A.bar) : A.rep (m + 2) →ₗ[ℂ] Sym m).comp
       (LinearMap.proj 1))
    (fun g f => by
      let r := (A.rep (m + 2)).ρ g
      change lift m (r (f 0)) + bar m (lift m (A.bar (r (f 1)))) =
        (Sym m).ρ g (lift m (f 0) + bar m (lift m (A.bar (f 1))))
      unfold r
      rw [A.bar_ρ, (lift m).map_ρ, (lift m).map_ρ, bar_ρ, map_add])

theorem edge_up (f : pair m) (g) :
    edge hm (up m f) g = fun x : ℝ =>
      Eichler.edge m ((f 0).val g) x + conj (Eichler.edge m ((A.bar (f 1)).val g) x) := by
  change edge hm (lift m _ + bar m (lift m _)) g = _
  rw [edge_add, edge_bar, lift, Period.edge_lift, Period.edge_lift]
  rfl

open Eichler

theorem separate_one {Γ Δ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Δ.IsArithmetic]
    {f : CuspForm Γ ((m : ℤ) + 2)} {g : CuspForm Δ ((m : ℤ) + 2)} {a b}
    (F : Series m f a) (G : Series m g b)
    (r : ℂ) (h : ∀ x : ℝ, Eichler.edge m f x + conj (Eichler.edge m g x) = r) :
    (f : ℍ → ℂ) = 0 := by
  have e : Series.wave m a + star (Series.wave m b) = r • fourier 0 := by
    ext y
    induction y using QuotientAddGroup.induction_on with | H x =>
      simp [F.wave_apply, G.wave_apply, h]
  have coeff (n : ℕ) : a n = 0 := by
    obtain rfl|hn := n.eq_zero_or_pos
    · exact F.zero
    have d := congrArg (mode n) e
    rw [map_add, map_smul, mode_fourier, ite_eq_right (by omega), mode_star, G.mode_nonpos _ (by omega),
        map_zero, add_zero, F.mode_wave, Int.toNat_natCast, smul_zero] at d
    simpa [Series.constant_ne_zero, hn.ne'] using d
  funext z
  simpa [coeff] using (F.series z).tsum_eq.symm

include hm

theorem series (f : ℍ → ℂ) (hf : Global ((m : ℤ) + 2) f) (wf : Width 1 f)
    {Γ : Subgroup SL(2, ℤ)} (i : InvAt ((m : ℤ) + 2) Γ f) :
    Series m (hf.bundle i) (fun n => Q n f) where
  pos := hm
  zero := by simpa using Q_zero_global hf
  series z := by simpa using! wf.hasQ z

theorem separate_width (f g : ℍ → ℂ)
    (hf : Global ((m : ℤ) + 2) f) (hg : Global ((m : ℤ) + 2) g)
    (wf : Width 1 f) (wg : Width 1 g)
    (r : ℂ) (h : ∀ x : ℝ, Eichler.edge m f x + conj (Eichler.edge m g x) = r) :
    f = 0 := by
  obtain ⟨_, _, i⟩ := hf.inv
  obtain ⟨_, _, j⟩ := hg.inv
  exact separate_one (series hm f hf wf i) (series hm g hg wg j) r h

theorem separate (f e : A.rep (m + 2)) (r : GLAd → ℂ)
    (h : ∀ g (x : ℝ), Eichler.edge m (f.val g) x + conj (Eichler.edge m (e.val g) x) = r g) :
    f = 0 := by
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨N, wf, we⟩ := (A.regular f g).common (A.regular e g)
  let a : GLQr := ⟨adj (Vmat N), adj_pos (pos_V wf.pos)⟩
  let t := ad a * g
  have w (v : A.rep (m + 2)) (wv : Width N (v.val g)) : Width 1 (v.val t) := by
    rw [(A.form v).slash a g, show adj a.val = Vmat N from adj_adj _]
    exact ⟨one_pos, _, by rw [Nat.cast_one]; exact wv.hasQ.from_scaled _ wv.pos⟩
  have z := separate_width hm _ _ (Period.global f t) (Period.global e t) (w f wf) (w e we)
    (r t) (h t)
  have k := (A.form f).slash a⁻¹ t
  rw [z, SlashAction.zero_slash, map_inv, inv_mul_cancel_left] at k
  exact k

theorem inj (f : pair m) (h : down hm (up m f) = 0) : f = 0 := by
  let r (g) := edge hm (up m f) g 0
  have w (g) (x : ℝ) :
      Eichler.edge m ((f 0).val g) x + conj (Eichler.edge m ((A.bar (f 1)).val g) x) = r g :=
    (congrFun (edge_up hm f g) x).symm.trans (ker hm _ h g x 0)
  funext i
  fin_cases i

  · exact separate hm _ _ r w
  · change f 1 = 0
    rw [← A.bar_bar (f 1),
        separate hm (A.bar (f 1)) (f 0) (fun g => conj (r g))
          (fun g x => by rw [← w g x, map_add, starRingEnd_self_apply, add_comm]),
        map_zero]

theorem core [GLq.Hecke] : Nonempty (Core m) :=
  sandwich (pair_adm (A.adm _)) (up m) (down hm) (inj hm)
    (fun {_} hN {_} hq c hc h => eisenstein hm hN hq (ker hm c h) hc)

end Pat.Kappa.Transform

namespace Pat

public theorem EichlerInjection.assemblyStep [GLq.Hecke] [ParBoundary]
    (h : LLC.ParES) : EichlerInjection :=
  Kappa.via_core h (fun _ hm => Kappa.Transform.core hm)

end Pat
end OAI.NumberTheory.Transcendence.Modularity
