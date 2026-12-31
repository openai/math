module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Backdrop
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Flask
public import OAI.NumberTheory.Langlands.Period.Factor.Statement
public import OAI.NumberTheory.Langlands.LocalWD.Realization
public import OAI.NumberTheory.Langlands.LocalWD.Away.Comparison
public import OAI.NumberTheory.Langlands.LocalWD.Away.Parameter
import OAI.NumberTheory.Langlands.LocalWD.Away.Specialization
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.Period.Factor.Bridge
import OAI.NumberTheory.Langlands.Period.Factor.Charts
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound.Enlarge
import OAI.NumberTheory.Langlands.CommonPower
import OAI.NumberTheory.Langlands.Jordan.WeightFunction
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteModel
import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions

/-!
# Verification of the local prescriptions

From the comparisons at p (Period.Factor) and away (LocalWD.Away), plus
a natural variant of the scaling lemma so that we identify with the MS construction
on arbitrary choice of factor, respectively arbitrary choice of tame parameter.
-/

noncomputable section

set_option autoImplicit false

/-!
## Natural form of Deligne scaling trick

Used to align with arbitrary choices of tame parameter and arbitrary factors.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound

open Function

variable {k : Type} [Field k] [CharZero k]
    (W : Type) [Group W] [TopologicalSpace W] [WeilDegree W]

structure Scaling (a : k) where
  m (D : WD k W) : D ≃ₗ[k] D
  n (D : WD k W) (x) : m D (D.N x) = a • D.N (m D x)
  w (D : WD k W) (v x) : m D (D.r.ρ v x) = D.r.ρ v (m D x)
  natural {D E : WD k W} (f : D.Hom E) (x) : m E (f x) = f (m D x)

open Module End Jordan WeilDegree

lemma max_pow {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {A : End k V} {x : k} {v : V} (h : v ∈ A.maxGenEigenspace x) (n : ℕ) :
    v ∈ (A ^ n).maxGenEigenspace (x ^ n) := by
  rw [← eigenspace_ss] at h ⊢
  rw [ss_pow, mem_eigenspace_iff]
  by_cases hv : v = 0
  · rw [hv, map_zero, smul_zero]
  exact HasEigenvector.pow_apply ⟨h, hv⟩ n

variable [IsAlgClosed k]

-- A single function on eigenvalues, constant across roots of unity twists,
-- picking up a factor a whenever the input is scaled by q.
lemma fun_exists (ι : k ≃+* ℂ) (a : k) (ha : a ≠ 0) :
    ∃ f : k → k, (∀ x, x ≠ 0 → f x ≠ 0) ∧ (∀ x, f (q W * x) = a * f x) ∧
      ∀ n : ℕ, 0 < n → ∃ g : k → k, ∀ x, g (x ^ n) = f x := by
  obtain ⟨u, sc, ne⟩ := scale_function _ (cast_q_ne_zero W)
    (zpow_natCast_injective one_lt_q) a ha
  let f (x : k) := u (ι.symm ‖ι x‖)
  refine ⟨f, fun x hx => ne _ (by simpa), ?_, ?_⟩
  · intro x
    simpa [f] using sc (ι.symm ‖ι x‖)
  · intro n hn
    choose r hr using fun x : k => IsAlgClosed.exists_pow_nat_eq x hn
    refine ⟨fun x => f (r x), ?_⟩
    intro x
    have e : ‖ι (r (x ^ n))‖ = ‖ι x‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').mp
      rw [← norm_pow, ← norm_pow, ← map_pow, hr, map_pow]
    exact congrArg (fun y : ℝ => u (ι.symm y)) e

lemma scaling (ι : k ≃+* ℂ) (a : k) (ha : a ≠ 0) : Nonempty (Scaling W a) := by
  obtain ⟨f, ne, sc, powers⟩ := fun_exists W ι a ha
  let F (D : WD k W) := D.r.ρ (frob W)
  refine ⟨⟨fun D => LinearEquiv.ofBijective (weightEnd (F D) f) ((isUnit_iff _).mp
    (isUnit_weightEnd (D.r.ρu _).isUnit ne)), ?_, ?_, ?_⟩⟩
  · intro D x
    refine weightEnd_smul D.N (A := F D) (B := F D) _ _ ?_ f f sc x
    simpa only [deg_frob, zpow_one] using D.relation (frob W)
  · intro D w x
    obtain ⟨n, hn, h⟩ := D.openKer.exists_central_power
    obtain ⟨g, hg⟩ := powers n hn
    suffices h' : Commute (weightEnd (F D) f) (D.r.ρ w) from LinearMap.congr_fun h'.eq x
    have e : weightEnd (F D) f = weightEnd (F D ^ n) g :=
      max_ext (F D) fun y v hv => by
        rw [weightEnd_apply _ _ hv, weightEnd_apply _ _ (max_pow hv n), hg]
    rw [e]
    exact (commute_weightEnd (h _ _).symm g).symm
  · intro D E g x
    exact (semiconj_weightEnd g.r.toLinearMap (A := F D) (B := F E)
      (g.intertwine _) f x).symm

lemma scales {p : ℕ} [Fact p.Prime] (a : QpBar p) (ha : a ≠ 0) : Nonempty (Scaling W a) :=
  scaling W (exists_padic_complex_equiv p).some a ha

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound

/-!
## Natural identification, all factors
-/

namespace OAI.NumberTheory.Langlands.Period.Factor
open WeightMonodromy.Charter

variable {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p)
variable [PeriodRings] [PeriodRingFacts]
variable (H : OpenSubgroup (AbsGal K))

section

variable (X Y : FRep (QpBar p) (AbsGal K))

omit [LocalFld K] [IsUltrametricDist K] [PeriodRingFacts] in
lemma F_nat (n : ℕ) (f : X →ₗ[QpBar p] Y) (x) :
    PT.map f LinearMap.id ((F X ^ n) x) =
      (F Y ^ n) (PT.map f LinearMap.id x) := by
  rw [← zpow_natCast, ← zpow_natCast]
  refine Sound.semiPow _ (F X) (F Y) (fun y => ?_) _ x
  let φ := (BSt.phi p).toLinearMap
  change PT.map f LinearMap.id (PT.map LinearMap.id φ y) =
    PT.map LinearMap.id φ (PT.map f LinearMap.id y)
  rw [PT.map_map, PT.map_map]
  rfl

end

variable [LocalWDData]

/-- Comparison to narrower-ring periods (going from WD to factor). -/
structure ToPeriods (τ : base h H →ₐ[ℚ_[p]] QpBar p) where
  e (X : FRep (QpBar p) (AbsGal K)) (g : X.LocalGeometric) (s : Expected h X H) :
    X.localWD.r ≃ₗ[QpBar p] fiber h X H τ
  mon (X g s x) : (e X g s (X.localWD.N x)).val = N X (e X g s x)
  weil (X g s w x) : (e X g s (X.localWD.r.ρ w x)).val = W h X w (e X g s x)
  natural (X Y g s g' s') (f : X.Hom Y) (x) :
    (e Y g' s' (X.localWDMap f x)).val = PT.map f.toLinearMap LinearMap.id (e X g s x)

variable (hn : H.toSubgroup.Normal) (c : Comparison h)

include hn c in
lemma to_canonical : Nonempty (ToPeriods h H (factor h H 1)) := by
  let τ := factor h H 1
  let m (X : FRep (QpBar p) (AbsGal K)) (g : X.LocalGeometric) (s : Expected h X H) :
      fiber h X H τ ≃ₗ[QpBar p] X.localWD.r :=
    LinearEquiv.ofBijective ((c.map X g 1).domRestrict _)
      ⟨(c.realizes X g 1 H).injective, (c.realizes X g 1 H).surjective s⟩
  let check (X g s x y) (hy : y ∈ fiber h X H τ)
      (e : c.map X g 1 y = x) : ((m X g s).symm x).val = y := by
    rw [← show m X g s ⟨y, hy⟩ = x from e, LinearEquiv.symm_apply_apply]
  refine ⟨⟨fun X g s => (m X g s).symm, ?_, ?_, ?_⟩⟩
  · intro X g s x
    obtain ⟨x, rfl⟩ := (m X g s).surjective x
    rw [LinearEquiv.symm_apply_apply]
    exact check X g s _ _ ((c.factors X H).N _ _ x.property)
      ((c.realizes X g 1 H).N _ x.property.1)
  · intro X g s w x
    have hw : Normalizes H w := by
      change _ ∈ Subgroup.normalizer (H.toSubgroup : Set (AbsGal K))
      rw [Subgroup.normalizer_eq_top]; trivial
    obtain ⟨x, rfl⟩ := (m X g s).surjective x
    rw [LinearEquiv.symm_apply_apply]
    exact check X g s _ _ ((c.factors X H).W w hw _ _ x.property)
      ((c.realizes X g 1 H).W _ _ x.property.1)
  · intro X Y g s g' s' f x
    obtain ⟨x, rfl⟩ := (m X g s).surjective x
    rw [LinearEquiv.symm_apply_apply]
    exact check Y g' s' _ _ (Bridge.map_mem f x.property)
      (c.natural X Y g g' H f x x.property.1)

include hn c in
-- Any factor, by Frobenius rotation. Correct by scaling to match N exactly.
lemma toPeriods (τ : base h H →ₐ[ℚ_[p]] QpBar p) :
    Nonempty (ToPeriods h H τ) := by
  obtain ⟨t⟩ := to_canonical h H hn c
  obtain ⟨n, _, -, shift⟩ := coefficient h H (factor h H 1) τ
  obtain ⟨a⟩ := Sound.scales (LocalWeil K) (p := p) (↑(p ^ n : ℕ))
    (by exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  refine ⟨⟨fun X g s =>
    a.m _ ≪≫ₗ t.e X g s ≪≫ₗ Sound.restrict (F X ^ n) (fun x => (shift X x).1),
    ?_, ?_, ?_⟩⟩
  · intro X g s x
    change (F X ^ n) (t.e X g s (a.m _ (X.localWD.N x))).val =
      N X ((F X ^ n) (t.e X g s (a.m _ x)).val)
    rw [a.n, Nat.cast_smul_eq_nsmul, map_nsmul, Submodule.coe_smul_of_tower,
      t.mon, map_nsmul, N_F]
  · intro X g s w x
    change (F X ^ n) (t.e X g s (a.m _ (X.localWD.r.ρ w x))).val =
      W h X w ((F X ^ n) (t.e X g s (a.m _ x)).val)
    rw [a.w, t.weil, W_F]
  · intro X Y g s g' s' f x
    change (F Y ^ n) (t.e Y g' s' (a.m _ (X.localWDMap f x))).val =
      PT.map _ _ ((F X ^ n) (t.e X g s (a.m _ x)).val)
    rw [a.natural, t.natural X Y g s g' s', F_nat]

end OAI.NumberTheory.Langlands.Period.Factor

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound

open Function Period
attribute [local instance] scalars tower

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] {v : FinPlace F}
variable [PeriodRings] [PeriodRingFacts] [LocalWDData]
variable (h : (resChar (camp v).K).val = p) (q : resCard (camp v).K = v.q)
variable (H : OpenSubgroup (AbsGal (camp v).K))
variable {b : Flask p} (hb : b.Adequate)

section

variable {h q H} {τ : L₀ (lift h q) H →ₐ[ℚ_[p]] QpBar p}
variable (r : Factor.ToPeriods h H τ)
variable (X : GaloisRep p (camp v).K)

/-- Final comparison map, into classical-ring periods. -/
def tSmall (g : FRep.LocalGeometric X) (s : Factor.Expected h X H) :
    (FRep.localWD X).r →ₗ[QpBar p] D b.fill (lift h q) X H :=
  (expand h q hb X H).toLinearMap ∘ₗ Submodule.inclusion inf_le_left ∘ₗ
    (r.e X g s).toLinearMap

variable (g : FRep.LocalGeometric X) (s : Factor.Expected h X H)

lemma inj : Injective (tSmall hb r X g s) :=
  (expand h q hb X H).injective.comp ((Submodule.inclusion_injective inf_le_left).comp
    (r.e X g s).injective)

lemma image (x : D b.fill (lift h q) X H) :
    x ∈ Set.range (tSmall hb r X g s) ↔
      ∀ a, times X (base h q b H a) x = τ a • x.val := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (expand_fiber h q hb X H τ (Submodule.inclusion inf_le_left (r.e X g s y))).mpr
      (r.e X g s y).property
  · obtain ⟨x, rfl⟩ := (expand h q hb X H).surjective x
    intro hx
    obtain ⟨y, e⟩ := (r.e X g s).surjective
      ⟨x.val, (expand_fiber h q hb X H τ x).mp hx⟩
    refine ⟨y, congrArg (expand h q hb X H) ?_⟩
    have e' := congrArg Subtype.val e
    exact Subtype.ext e'

lemma tSmall_val (x) :
    (tSmall hb r X g s x).val = into b X (r.e X g s x) :=
  expand_val ..

lemma mon (x) :
    (tSmall hb r X g s ((FRep.localWD X).N x)).val =
      tensor X X LinearMap.id b.fill.N (tSmall hb r X g s x) := by
  rw [tSmall_val, tSmall_val, into_N X hb, r.mon]

lemma weil (w : (camp v).W) (x) :
    (tSmall hb r X g s ((FRep.localWD X).r.ρ w x)).val =
      descent b.fill (lift h q) X ((camp v).send w)
        ((phiD h q hb X H ^ (-((camp v).deg w * (lift h q).f))) (tSmall hb r X g s x)) := by
  rw [tSmall_val, r.weil]
  have e := phi_expand h q hb X H (-((camp v).deg w * (lift h q).f))
    (Submodule.inclusion inf_le_left (r.e X g s x))
  change ((phiD h q hb X H ^ (-((camp v).deg w * (lift h q).f))) (tSmall hb r X g s x)).val = _ at e
  rw [e, into_descent h q hb]
  rfl

lemma natural (Y : GaloisRep p (camp v).K)
    (g' : FRep.LocalGeometric Y) (s' : Factor.Expected h Y H) (f : X.Hom Y) (x) :
    (tSmall hb r Y g' s' (X.localWDMap f x)).val =
      tensor X Y f.toLinearMap LinearMap.id (tSmall hb r X g s x) := by
  rw [tSmall_val, tSmall_val, r.natural X Y g s g' s', into_natural]

end

include hb
variable (hn : H.toSubgroup.Normal) (c : Factor.Comparison h)

include hn c in
lemma fontaine (τ : L₀ (lift h q) H →ₐ[ℚ_[p]] QpBar p) :
    Nonempty (Fontaine b.fill (vista p v) (lift h q) H τ) := by
  classical
  obtain ⟨r⟩ := Factor.toPeriods h H hn c τ
  refine ⟨⟨base h q b H, inc_base h q hb H, fun X => phiD h q hb X H,
    fun X => phiD_val h q hb X H,
    fun X => if gs : FRep.LocalGeometric X ∧ Factor.Expected h X H then
      tSmall hb r X gs.1 gs.2 else 0, ?_, ?_⟩⟩
  · intro X g ss
    have s := (semistable_iff h q hb X H).mp ss
    rw [dite_eq_left ⟨g, s⟩]
    exact ⟨inj hb r X g s, image hb r X g s, mon hb r X g s, weil hb r X g s⟩
  · intro X Y f g g' ss ss'
    have s := (semistable_iff h q hb X H).mp ss
    have s' := (semistable_iff h q hb Y H).mp ss'
    rw [dite_eq_left ⟨g', s'⟩, dite_eq_left ⟨g, s⟩]
    exact natural hb r X g s Y g' s' f

include h q in
lemma diagonal (fon : Nonempty (Factor.Comparison h)) :
    ∃ c, AtP b.fill (vista p v) c := by
  obtain ⟨c⟩ := fon
  have hi := (Factor.openEmbedding h).isOpen_range
  refine ⟨lift h q, ?_, ?_, ?_, ?_, ?_, ?_, fun H hn => fontaine h q H hb hn c⟩
  · intro X
    rw [deRham_iff b]
    exact ⟨fun g => ⟨FRep.LocalGeometric.isContinuous g,
      FRep.LocalGeometric.dRAdmissible g h⟩,
      fun ⟨u, d⟩ => ⟨u, fun _ => d⟩⟩
  · intro X
    have := FRep.finiteDdR X hi
    exact LinearEquiv.finiteDimensional (restrict (pass ..) (mem_DdR b (lift h q) X))
  · intro X g τ j
    rw [step_dim h q b]
    exact (FRep.LocalGeometric.dRAdmissible g h).dimDdRFil_eq hi _ j
  · exact fun H => (c.factors 0 H).base_finite
  · intro X H
    have := (c.factors X H).finite
    exact LinearEquiv.finiteDimensional (expand h q hb X H)
  · intro X g H
    simp only [semistable_iff h q hb]
    exact c.enough X g H

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound

/-!
## Deligne identification, all choices; conclusion of Sound
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound

open LieTheory.Langlands

open LocalWD LocalWD.Away WeilDegree

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] {v : FinPlace F}

open LocalWD.Local

section

variable (t : KummerSystem v.Comp p) (ht : t.x = uniformizer v.Comp)
    (hc : IsParameter (parameter t))

lemma qpow (w : LocalWeil v.Comp) :
    (v.q : QpBar p) ^ ((camp v).deg w) = normChar _ _ w := by
  rw [← v.resCard_comp]
  exact Eq.refl (_ ^ deg w)

open Filter Topology in
def tame : Tame p (camp v) where
  π := t.x
  root := t.u
  z := t.z
  val := t.val
  compat n := ⟨t.compat n, t.compat_z n⟩
  primitive := t.primitive
  exponent w := t.c ((camp v).send w)
  kummer w n := t.spec _ _
  c := parameter t
  value _ := rfl
  cocycle w w' := by rw [qpow]; exact hc.mul w w'
  nonzero U o hu := by
    let i := LocalWeil.toGalois v.Comp
    have h : ∀ᶠ w in 𝓝 (1 : LocalWeil v.Comp), i w ∈ U :=
      i.continuous.continuousAt (o.mem_nhds (by change i 1 ∈ U; rw [map_one]; exact hu))
    have k : ∀ᶠ w in 𝓝 (1 : LocalWeil v.Comp), deg w = 0 :=
      (isOpen_inertia _).mem_nhds (inertia _).one_mem
    obtain ⟨w, a, b, c⟩ := (hc.frequently.and_eventually (h.and k)).exists
    exact ⟨w, b, c, a⟩
  uniformizer := by
    refine ⟨t.ne_zero, ?_⟩
    rw [ht]
    refine ⟨norm_uniformizer_lt_one v.Comp, ?_⟩
    intro (x : v.Comp) hx
    rw [← ord_pos] at hx
    rw [← ord_le_ord, ord_uniformizer]
    generalize ord v.Comp x = z at hx ⊢
    cases z
    · exact le_top
    · exact WithTop.coe_le_coe.mpr (Int.add_one_le_iff.mpr (WithTop.coe_lt_coe.mp hx))

lemma twist {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    {d : QpBar p} (hd : d ≠ 0) (s : Scaling W d⁻¹) (D : WD (QpBar p) W)
    (w : W) (a : QpBar p) (x : D) :
    s.m D (exponential ((d * a) • D.N) (D.r.ρ w x)) =
      endExp (a • D.N) (D.r.ρ w (s.m D x)) := by
  rw [← s.w]
  have e := commute_exp_smul D.nilpotent D.nilpotent (s.m D).toLinearMap d⁻¹
    (s.n D) (d * a) (D.r.ρ w x)
  rw [mul_right_comm d, mul_inv_cancel₀ hd, one_mul] at e
  exact e

variable [PeriodRings] [LocalWDData]
variable (cmp : (comparison hc (LocalWeil.toGalois v.Comp).toMonoidHom).Compatible
  (extract v.Comp p) (fun X => X.IsContinuous))

include cmp ht in
lemma offDiagonal (ne : (resChar v.Comp).val ≠ p) : Away (vista p v) := by
  refine ⟨fun _ => ⟨FRep.LocalGeometric.isContinuous,
    fun h => ⟨h, fun e => (ne e).elim⟩⟩, tame t ht hc, ?_⟩
  intro d a hd
  obtain ⟨s⟩ := scales (LocalWeil v.Comp) d⁻¹ (inv_ne_zero hd)
  let frame {X} (h : (vista p v).good X) :=
    cmp.frame (FRep.LocalGeometric.isContinuous h)
  refine ⟨⟨fun X h => s.m _ ≪≫ₗ atPoint (frame h) a, ?_, ?_⟩⟩
  · intro X h w x
    simp only [LinearEquiv.trans_apply]
    rw [qpow, mul_sub, mul_one, mul_comm a, ← add_sub_assoc]
    rw [twist hd]
    exact formula (frame h) a w _
  · intro X Y h k f x
    simp only [LinearEquiv.trans_apply]
    change atPoint (frame k) a (s.m _ ((extract v.Comp p).map f x)) = _
    erw [s.natural, cmp.map_eq (FRep.LocalGeometric.isContinuous h) (FRep.LocalGeometric.isContinuous k)]
    exact LocalWD.Away.natural (frame h) (frame k) f a _

end

variable [PeriodRings] [LocalWDData]

public theorem proof [PeriodRingFacts] {b : Flask p} (hb : b.Adequate)
    (fon : ∀ h : (resChar v.Comp).val = p, Nonempty (Period.Factor.Comparison h))
    {t : KummerSystem v.Comp p} (ht : t.x = uniformizer v.Comp)
    (del : (resChar v.Comp).val ≠ p →
      ∃ hc : IsParameter (parameter t),
        Nonempty ((comparison hc (LocalWeil.toGalois v.Comp).toMonoidHom).Compatible
          (extract v.Comp p) (fun X => X.IsContinuous))) :
    Sound b.fill (vista p v) := by
  refine ⟨fun _ h => h.exists_finite_model ℚ_[p], ?_, ?_⟩
  · rw [← v.resChar_comp]
    intro h
    exact diagonal h v.resCard_comp hb (fon h)
  · rw [← v.resChar_comp]
    intro ne
    obtain ⟨k, ⟨c⟩⟩ := del ne
    exact offDiagonal t ht k c ne

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
