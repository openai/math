module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiInterface
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CES
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSub
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSum
import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite

/-!
# The complex symbols in rational-arrow normalization

* `Kappa.Good`: coefficients divided powers; twist appears in the
  cocycle law, so the right action is plain right translation.
* `Core`: Eichler injection problem in this normalization,
  independent of both Tate twist and prime. Reduction by explicit
  trivialization of coefficients over the arrow space.
* Solution in weight two by the `LLC.ParES` comparison.

Measure-normalization here is purely algebraic (in particular, powers
of determinants mean determinants themselves, no square roots).
-/

@[expose] public section
noncomputable section

open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.Modularity

namespace GLAd

theorem detNegPow_ad (i : ℕ) (a : GLQr) :
    detNegPow i (GLQr.ad a) = (a.val.det.val : ℂ) ^ i := by
  simp [detNegPow_apply, detAbs_ad]

theorem detNegPow_single (i : ℕ) (q : Primes) {g : GLq q} (hg : GLq.ordq q g.det = 1) :
    detNegPow i (single q g) = (q.val : ℂ) ^ i := by
  simp [detNegPow_apply, detAbs_single, hg]

variable (π : Rep ℂ GLAd)

theorem opU_detNegPow (i : ℕ) (q : Primes) :
    opU (π.twist (detNegPow i)) q = (q.val : ℂ) ^ i • opU π q := by
  rw [opU_def, opU_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Rep.twist_ρ, detNegPow_single i q (by simp)]

theorem opT_detNegPow (i : ℕ) (q : Primes) :
    opT (π.twist (detNegPow i)) q = (q.val : ℂ) ^ i • opT π q := by
  rw [opT_def, opT_def, opU_detNegPow, smul_add, Rep.twist_ρ,
    detNegPow_single i q (by simp)]

end GLAd

namespace Pat.Kappa

open Matrix GLQr GLAd DP

abbrev V (m : ℕ) := Col m ℂ

def matrix : GLQr →* Mat ℂ :=
  ((Rat.castHom ℂ).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp
    (Subgroup.subtype _)

variable {m : ℕ}

theorem matrix_entry (a : GLQr) (i j) : matrix a i j = (a.val.val i j : ℂ) := rfl

theorem matrix_det (a : GLQr) : (matrix a).det = (a.val.det.val : ℂ) :=
  ((Rat.castHom ℂ).map_det _).symm

def D (m : ℕ) : Representation ℂ GLQr (V m) :=
  (linear ℂ ℂ m 0).comp matrix

theorem D_apply (a) (v : V m) : D m a v = mat m (matrix a) *ᵥ v := by
  rw [D, MonoidHom.comp_apply, linear_scalar, wt_untwist]

theorem D_eval (r) (a) (v : V m) :
    eval r (D m a v) = eval (r ᵥ* matrix a) v := by rw [D_apply, eval_mat]

theorem D_pure (a) (v) :
    D m a (DP.pure m v) = DP.pure m (matrix a *ᵥ v) := by rw [D_apply, mat_pure]

theorem D_zero (a) (v) : D 0 a v = v := by rw [D_apply, mat_zero_deg, one_mulVec]

/-- Twisted symbol. -/
structure Good (c : Ind → V m) : Prop where
  mul (a b g) : c (a * b, g) = c (a, ad b * g) + D m a (c (b, g))
  upper (a : GLQr) (g) : a.val.val 1 0 = 0 → c (a, g) = 0

namespace Good

variable {c d : Ind → V m}

theorem zero : Good (0 : Ind → V m) where
  mul := by simp
  upper := by simp

theorem add (hc : Good c) (hd : Good d) : Good (c + d) where
  mul a b g := by
    simp only [Pi.add_apply, map_add, hc.mul, hd.mul]; abel
  upper a g h := by rw [Pi.add_apply, hc.upper a g h, hd.upper a g h, add_zero]

theorem smul (hc : Good c) (r : ℂ) : Good (r • c) where
  mul a b g := by simp only [Pi.smul_apply, map_smul, hc.mul, smul_add]
  upper a g h := by rw [Pi.smul_apply, hc.upper a g h, smul_zero]

theorem shift (hc : Good c) (x) : Good (shift x c) where
  mul a b g := by simp only [Pat.shift, mul_assoc, hc.mul]
  upper a g h := hc.upper a _ h

end Good

abbrev Rk (m) := raw ℂ (V m)

def space (m) : Subrepresentation (Rk m).ρ where
  toSubmodule := { carrier := {c | Good c}, zero_mem' := Good.zero,
                    add_mem' := Good.add, smul_mem' := fun r _ hc => Good.smul hc r }
  apply_mem_toSubmodule x _ hc := Good.shift hc x

abbrev pair (m : ℕ) := Rep.pi (fun _ : Fin 2 => A.rep (m + 2))

/-- Eichler core statement. -/
structure Core (m : ℕ) where
  j : (pair m).Hom' (Rk m)
  inj : Function.Injective j
  good (f) : Good (j f)
  cokernel {N : ℕ} (hN : N ≠ 0)
    {q : Primes} (hq : q.val ≡ 1 [MOD N]) {c}
    (hc : Good c) (hc' : c ∈ (Rk m).Fixed (Kp N)) :
    ∃ f, j f = opT (Rk m) q c - (1 + (q.val : ℂ) ^ (m + 1)) • c

/-! ## Change of weight -/

section
variable (p : Primes) (m i : ℕ)

def gauge : Representation ℂ GLAd (V m) :=
  (Rep.of (weight p m i)).twistRep ((invMonoidHom (α := ℂ)).comp (detNegPow i))

theorem gauge_def (g v) :
    gauge p m i g v = (detNegPow i g)⁻¹ • weight p m i g v := rfl

theorem weight_def (g v) :
    weight p m i g v = detNegPow i g • gauge p m i g v := by
  rw [gauge_def, smul_inv_smul₀ ((Group.isUnit g).map (detNegPow i)).ne_zero]

theorem gauge_ad (a v) :
    gauge p m i (ad a) v = D m a v := by
  rw [gauge_def, detNegPow_ad, weight_apply, D_apply, wt_apply,
    show cmat p (ad a) = matrix a from cmat_ad p a, matrix_det,
    smul_mulVec, inv_smul_smul₀]
  exact pow_ne_zero _ (by exact_mod_cast a.property.ne')

/-- Reframe at target vertex. -/
def frame : (Ind → V m) ≃ₗ[ℂ] (Ind → V m) :=
  LinearEquiv.piCongrRight fun y =>
    LinearMap.GeneralLinearGroup.toLinearEquiv <| (gauge p m i).asGroupHom (ad y.1 * y.2)

theorem frame_apply (f) (a g) :
    frame p m i f (a, g) = gauge p m i (ad a * g) (f (a, g)) := rfl

theorem frame_good (f) :
    Good (frame p m i f) ↔ IsSymbol f := by
  have inj (g) : Function.Injective (gauge p m i g) :=
    (LinearMap.GeneralLinearGroup.toLinearEquiv ((gauge p m i).asGroupHom g)).injective
  constructor
  · exact fun h => {
      mul a b g := inj (ad (a * b) * g) (by
        rw [← frame_apply, h.mul, frame_apply, frame_apply,
            map_add, map_mul ad, mul_assoc, ← gauge_ad p m i,
            ← Module.End.mul_apply, ← map_mul])
      upper a g ha := inj (ad a * g) (by
        rw [map_zero, ← frame_apply]; exact h.upper a g ha) }
  · exact fun h => {
      mul a b g := by
        rw [frame_apply, frame_apply, frame_apply, h.mul,
            map_add, map_mul ad, mul_assoc, ← gauge_ad p m i,
            ← Module.End.mul_apply, ← map_mul]
      upper a g ha := by rw [frame_apply, h.upper a g ha, map_zero] }

theorem frame_ρ (g f) :
    frame p m i ((rawWeight p m i).ρ g f) =
      ((Rk m).twist (detNegPow i)).ρ g (frame p m i f) := by
  funext ⟨a, x⟩
  change gauge p m i (ad a * x) (weight p m i g (f (a, x * g))) =
    detNegPow i g • gauge p m i (ad a * (x * g)) (f (a, x * g))
  rw [weight_def, map_smul, ← Module.End.mul_apply, ← map_mul, mul_assoc]

theorem frame_opT (q f) :
    frame p m i (opT (rawWeight p m i) q f) =
      (q.val : ℂ) ^ i • opT (Rk m) q (frame p m i f) := by
  rw [map_opT (rawWeight p m i) q ((Rk m).twist (detNegPow i)) (frame p m i) f
      (fun _ => frame_ρ p m i _ f),
      opT_detNegPow, LinearMap.smul_apply]

theorem frame_fixed {f} {N} (h : f ∈ (rawWeight p m i).Fixed (Kp N)) :
    frame p m i f ∈ (Rk m).Fixed (Kp N) := by
  rw [Rep.mem_Fixed] at h ⊢
  intro g hg
  have e := frame_ρ p m i g f
  rw [h g hg, Rep.twist_ρ, detNegPow_K i (Kp_le N hg), one_smul] at e
  exact e.symm

def piTwist (P : Rep.{0} ℂ GLAd) (χ : GLAd →* ℂ) (J : Type) :
    (Rep.pi (fun _ : J => P.twist χ)).Equiv' ((Rep.pi (fun _ : J => P)).twist χ) :=
  Rep.equiv _ _ (LinearEquiv.refl _ _) (fun _ _ => rfl)

def doubleTwist : (doubled m i).Equiv' ((pair m).twist (detNegPow i)) :=
  piTwist _ _ _

end

namespace Core

open Function

private theorem transport {P Q P' Q' : Rep.{0} ℂ GLAd} {χ : GLAd →* ℂ}
    (u : P'.Equiv' (P.twist χ))
    (v : Q'.Equiv' (Q.twist χ))
    (j : P.Hom' Q) (hj : Injective j) :
    ∃ j' : P'.Hom' Q', Injective j' ∧
      ∀ x, (∃ f, j' f = x) ↔ ∃ f, j f = v x := by
  refine ⟨v.symm'.hom'.comp' ((j.twist χ).comp' u.hom'),
    v.symm'.injective.comp (hj.comp u.injective), fun x => ?_⟩
  rw [u.surjective.exists]
  exact exists_congr fun w =>
    v.toLinearEquiv.symm_apply_eq

theorem eichler (C : Core m) (p : Primes) (i : ℕ) : Nonempty (EichlerMap p m i) := by
  obtain ⟨j, hj, h⟩ := transport (doubleTwist m i)
    (Rep.equiv (rawWeight p m i) _ (frame p m i) (frame_ρ p m i)) C.j C.inj
  change ∀ x, (∃ f, j f = x) ↔ ∃ f, C.j f = frame p m i x at h
  refine ⟨⟨j, hj, fun w => (frame_good p m i _).mp ?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := (h _).mp ⟨w, rfl⟩
    rw [← hf]
    exact C.good f
  · intro N hN q hq c hc hc'
    obtain ⟨f, hf⟩ := C.cokernel hN hq ((frame_good p m i c).mpr hc) (frame_fixed p m i hc')
    refine (h _).mpr ⟨(q.val : ℂ) ^ i • f, ?_⟩
    rw [map_smul, hf, map_sub, frame_opT, map_smul, smul_sub, smul_smul]

end Core

theorem cokernel_crit {P Q : Rep.{0} ℂ GLAd} (j : P.Hom' Q) (q : Primes) (r : ℂ) (c : Q)
    (h : ∃ f : P, opT Q q (c - j f) = r • (c - j f)) :
    ∃ f, j f = opT Q q c - r • c := by
  obtain ⟨f, hf⟩ := h
  refine ⟨opT P q f - r • f, ?_⟩
  rw [map_sub, map_smul, map_opT P q Q j f (fun _ => j.isIntertwining ..)]
  rw [map_sub, smul_sub] at hf
  exact (sub_eq_sub_iff_sub_eq_sub.mp hf).symm

/-! ## Weight two -/

namespace MixedTate

theorem good_iff (c : Ind → V 0) : Good c ↔ IsSymbol c := by
  constructor
  · exact fun h => {mul := fun a b g => by rw [h.mul, D_zero], upper := h.upper}
  · exact fun h => {mul := fun a b g => by rw [h.mul, D_zero], upper := h.upper}

variable (P : LLC.ES)

def scalar (P : LLC.ES) : (pair 0).Hom' (raw ℂ ℂ) where
  toLinearMap := P.symbol
  isIntertwining' g := LinearMap.ext fun f => P.symbol_ρ g f

theorem scalar_cokernel [ParBoundary] {N} (hN : N ≠ 0)
    {q : Primes} (hq : q.val ≡ 1 [MOD N]) (c : Scalar (Kp N) ℂ) :
    ∃ f, scalar P f = opT (raw ℂ ℂ) q c.val - (q.val + 1 : ℂ) • c.val := by
  apply cokernel_crit
  obtain ⟨f, hf⟩ := (P.bijective_restrict_toSymbol (co_Kp N)).surjective (Scalar.restrict c)
  exact ⟨fun i => (f i).val, ParBoundary.opT_ker hN le_rfl (Kp_le N) hq (c - P.toSymbol _ f)
    (by rw [map_sub, ← hf]; exact sub_self _)⟩

def first : V 0 ≃ₗ[ℂ] ℂ := LinearEquiv.funUnique (Fin 1) ℂ ℂ

def peel : (Rk 0) ≃ₗ[ℂ] raw ℂ ℂ := LinearEquiv.piCongrRight fun _ => first

theorem peel_ρ (g f) :
    peel ((Rk 0).ρ g f) = (raw ℂ ℂ).ρ g (peel f) := rfl

def inc (P : LLC.ES) : (pair 0).Hom' (Rk 0) where
  toLinearMap := peel.symm.toLinearMap ∘ₗ P.symbol
  isIntertwining' g := LinearMap.ext fun f => congrArg peel.symm (P.symbol_ρ g f)

theorem peel_inc (f) : peel (inc P f) = scalar P f := peel.apply_symm_apply _

def core [ParBoundary] (P : LLC.ES) : Core 0 where
  j := inc P
  inj := peel.symm.injective.comp P.symbol_injective
  good f := (good_iff _).mpr ((P.symbol_is f).map first.symm)
  cokernel {N} hN {q} hq {c} hc hc' := by
    have h : peel c ∈ Scalar (Kp N) ℂ :=
      ⟨((good_iff c).mp hc).map first, fun a g k => congrFun
        ((peel_ρ k c).symm.trans (congrArg peel ((Rep.mem_Fixed _).mp hc' k k.prop))) (a, g)⟩
    obtain ⟨f, hf⟩ := scalar_cokernel P hN hq ⟨peel c, h⟩
    refine ⟨f, peel.injective ?_⟩
    rw [peel_inc, hf, map_sub, map_smul, map_opT _ _ (raw ℂ ℂ) _ _ (fun _ => peel_ρ _ _),
      show (q.val : ℂ) ^ (0 + 1) = q.val from pow_one _, add_comm 1]

end MixedTate

theorem via_core [ParBoundary] (P : LLC.ParES)
    (h : ∀ m : ℕ, 0 < m → Nonempty (Core m)) : EichlerInjection where
  exists_map p m i := by
    rcases m.eq_zero_or_pos with rfl | hm
    · exact P.elim fun e => (MixedTate.core e).eichler p i
    · exact (h m hm).elim fun C => C.eichler p i

/-! ## Smooth symbols -/

open Filter Topology

def smoothPart (P : Rep ℂ GLAd) : P.Sub where
  toSubmodule := {
    carrier := {v | ∀ᶠ g in 𝓝 (1 : GLAd), P.ρ g v = v}
    zero_mem' := .of_forall fun _ => map_zero _
    add_mem' := fun {_ _} h i => (h.and i).mono fun _ ⟨a, b⟩ => by rw [map_add, a, b]
    smul_mem' := fun _ _ h => h.mono fun _ e => by rw [map_smul, e] }
  apply_mem_toSubmodule g v h := by
    have e : Tendsto (fun x => g⁻¹ * x * g) (𝓝 1) (𝓝 1) := by
      simpa using (show Continuous (fun x => g⁻¹ * x * g) by fun_prop).tendsto 1
    exact (e.eventually h).mono fun x hx => by
      rw [← Module.End.mul_apply, ← map_mul, ← mul_inv_cancel_left g (x * g),
          ← mul_assoc g⁻¹, map_mul, Module.End.mul_apply, hx]

def moduleK (m) : (Rk m).Sub := space m ⊓ smoothPart _

abbrev Sym (m) := (moduleK m).rep

theorem good (c : Sym m) : Good c.val := c.prop.1
theorem smooth (m) : (Sym m).IsSmooth := fun c =>
  c.prop.2.mono fun _ e => Subtype.ext e

theorem adm_pi {ι : Type} [Fintype ι] (P : ι → Rep ℂ GLAd)
    (h : ∀ i, (P i).IsAdm) : (Rep.pi P).IsAdm :=
  (Rep.IsAdm.dsum_finite h).of_isEquiv
    ⟨Rep.equiv _ _ (DirectSum.linearEquivFunOnFintype _ _ _) fun g x =>
      funext (Rep.dsum_ρ_apply P g x)⟩

theorem pair_adm (h : (A.rep (m + 2)).IsAdm) : (pair m).IsAdm := adm_pi _ (fun _ => h)

theorem sym_ρ_val (g) (c : Sym m) : ((Sym m).ρ g c).val = shift g c.val := rfl

theorem sym_fixed_iff (H) (c : Sym m) :
    c ∈ (Sym m).Fixed H ↔ c.val ∈ (Rk m).Fixed H :=
  ((moduleK m).subtype.mem_Fixed_iff Subtype.val_injective).symm

theorem sym_opT_val (q) (c : Sym m) :
    (opT (Sym m) q c).val = opT (Rk m) q c.val :=
  map_opT _ _ _ (moduleK m).subtype c (fun _ => rfl)

def toSym {P : Rep ℂ GLAd} (s : P.IsSmooth) (f : P.Hom' (Rk m)) (h : ∀ x, Good (f x)) :
    P.Hom' (Sym m) :=
  f.codRestrict _ (fun x => ⟨h x, (s x).mono fun _ e => by rw [← f.map_ρ, e]⟩)

/-- Sandwich the smooth symbols; injective endomorphism of forms,
Hecke scalar on kernel of the return map, suffices. -/
theorem sandwich (adm : (pair m).IsAdm)
    (up : (pair m).Hom' (Sym m)) (down : (Sym m).Hom' (pair m))
    (inj : ∀ f, down (up f) = 0 → f = 0)
    (ker : ∀ {N}, N ≠ 0 → ∀ {q : Primes}, q.val ≡ 1 [MOD N] →
      ∀ c ∈ (Sym m).Fixed (Kp N), down c = 0 →
      opT (Sym m) q c = (1 + (q.val : ℂ) ^ (m + 1)) • c) :
    Nonempty (Core m) := by
  let j := (moduleK m).subtype.comp' up
  let t := down.comp' up
  have ht : Function.Injective t := (injective_iff_map_eq_zero t).mpr inj
  refine ⟨⟨j, fun _ _ e => ht (congrArg down (Subtype.ext e)), fun f => good (up f), ?_⟩⟩
  intro N hN q hq c hc hc'
  let d : Sym m := ⟨c, hc, Filter.eventually_of_mem (co_Kp N).nhds
    (fun _ hg => (Rep.mem_Fixed _).mp hc' _ hg)⟩
  have hd := (sym_fixed_iff _ d).mpr hc'
  apply cokernel_crit
  have := adm.finite _ (co_Kp N).isOpen
  obtain ⟨f, hf⟩ := LinearMap.surjective_of_injective (t.injective_fixed ht (Kp N))
    ⟨_, down.mem_Fixed hd⟩
  refine ⟨f, ?_⟩

  have h0 : down (d - up f) = 0 := by
    rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hf.symm
  have e := ker hN hq _ (Submodule.sub_mem _ hd (up.mem_Fixed f.prop)) h0
  exact (sym_opT_val _ (d - up f)).symm.trans (congrArg Subtype.val e)

/-! ## Conjugation -/

open scoped ComplexConjugate

theorem D_conj (a) (v) :
    D m a (conj ∘ v) = conj ∘ D m a v := by
  have e := linear_map 0 (matrix a) v (RingHom.toSemilinearMap conj)
  rw [show (matrix a).map conj = matrix a by ext; simp [matrix_entry]] at e
  exact e

def bar (m) : Sym m →ₗ⋆[ℂ] Sym m :=
  (gridMap conj).restrict (by
    intro c hc
    exact ⟨{
      mul a b g := by
        change conj ∘ c _ = (conj ∘ c _) + D m a (conj ∘ c _)
        rw [Good.mul hc.1, D_conj]
        exact funext fun _ => map_add conj _ _
      upper a g ha := by
        change conj ∘ c _ = 0
        rw [Good.upper hc.1 a g ha]
        exact funext fun _ => map_zero conj },
      hc.2.mono fun _ e => congrArg (fun x : Rk m => fun y => conj ∘ x y) e⟩)

theorem bar_val (c : Sym m) (y) : (bar m c).val y = conj ∘ c.val y := rfl

theorem bar_ρ (g) (c : Sym m) :
    bar m ((Sym m).ρ g c) = (Sym m).ρ g (bar m c) := rfl

theorem bar_bar (c : Sym m) : bar m (bar m c) = c :=
  Subtype.ext (funext fun _ => funext fun _ => star_star _)

end Pat.Kappa
end OAI.NumberTheory.Transcendence.Modularity
