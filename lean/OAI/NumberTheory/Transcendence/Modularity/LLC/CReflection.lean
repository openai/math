module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CBetti
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeBar
import OAI.NumberTheory.Transcendence.Modularity.LLC.CConjWp
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral
import Mathlib.Analysis.Calculus.Deriv.Star
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Detection

/-!
# Reflection and Eichler symbols

Complex conjugation on the curve in terms of the adelic
uniformization. Under the periods identification its pullback on
cohomology is the corresponding reflection on loops.
Second, the embedding of two copies of the forms into parabolic
cohomology at each level, via equivariant assignment of symbols.
We use weight-two modular period theory. First symbol is the
primitive-shift symbol (periods on loops, with factor 2πi).
The second, a conjugate-holomorphic symbol, chosen so that
reflection interchanges the two up to minus sign.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization

open UpperHalfPlane Pat AlgebraicGeometry
open scoped ComplexConjugate Matrix

abbrev reflection : GLAd := GLAd.rat A.JQ

lemma reflection_sq : reflection * reflection = 1 := by
  rw [reflection,← map_mul,A.JQ_mul,map_one]

def flip (a : GLQr) : GLQr :=
  ⟨A.JQ * a.val * A.JQ, by
    change 0 < (A.JQ * a.val * A.JQ).det.val
    simpa [A.JQ] using (show 0 < a.val.det.val from a.property)⟩

lemma flip_sq (a) : flip (flip a) = a := by
  apply Subtype.ext
  change _ * (_ * a.val * A.JQ) * A.JQ = _
  rw [← mul_assoc,← mul_assoc,A.JQ_mul,one_mul,mul_assoc,A.JQ_mul,mul_one]

lemma real_flip (a) : GLQr.real (flip a) = J * GLQr.real a * J := by
  simp only [GLQr.real_eq_toReal,flip,map_mul,A.JQ_real]

lemma ad_flip (a) : GLQr.ad (flip a) = reflection * GLQr.ad a * reflection := by
  simp [GLQr.ad_eq,flip,reflection]

lemma flip_real_smul (a) (z : ℍ) : GLQr.real (flip a) • J • z = J • GLQr.real a • z := by
  rw [real_flip, mul_smul, ← mul_smul J J, ← sq, J_sq, one_smul, mul_smul]

lemma flip_ad_mul (a) (g) :
    GLQr.ad (flip a) * (reflection * g) = reflection * (GLQr.ad a * g) := by
  rw [ad_flip,mul_assoc,← mul_assoc reflection reflection,reflection_sq,one_mul,mul_assoc]

lemma flip_loop {L : Subgroup GLAd} {g a} (ha : a ∈ loop L g) :
    flip a ∈ loop L (reflection * g) := by
  rw [mem_loop,mul_assoc,flip_ad_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left,← mul_assoc]
  exact mem_loop.mp ha

/-! ## Level marking

Under conjugation the basis changes via minus J, the same as J up to center.
-/

def negReflection : GLAd.K := GLAd.integral.symm (G2.d _ (-1))

lemma negReflection_val : negReflection.val = central (-1) * reflection := by
  rw [central_eq,← GLAd.rat_z,reflection,← map_mul]
  ext q i j
  rw [GLAd.rat_entry,negReflection,GLAd.integral_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [A.JQ]

lemma negReflection_act (m) (x) :
    (red m negReflection).val *ᵥ x = ![x 0,-x 1] := by
  ext i
  fin_cases i <;> simp [red, negReflection, Matrix.mulVec,dotProduct,Fin.sum_univ_two,GLAd.red_apply]

lemma baseMark_conj (m) (τ) :
    (baseMark m τ).map conj = marking (red m negReflection) (J • τ) := by
  refine Mark.ext (EC.conj_short τ) (fun x => ?_)
  rewrite [marking_mark,negReflection_act]
  exact EC.conj_shortLevel τ _ _

variable [Model]

/-- Compatibility with complex conjugation. -/
lemma point_conj (m g τ) :
    (point m g τ).map conj = point m (reflection * g) (J • τ) := by
  obtain ⟨a,g,rfl⟩ := ad_decomp g
  obtain ⟨τ,rfl⟩ := MulAction.surjective (GLQr.real a) τ
  rw [point_ad, ← flip_ad_mul, ← flip_real_smul,point_ad]
  have h := (point_models m g τ).map conj
  rewrite [marking,Mark.map_change,baseMark_conj,marking_change,← map_mul] at h
  rw [h.unique (point_models m (negReflection*g) (J • τ)), Subgroup.coe_mul,
    negReflection_val,mul_assoc,point_central]

variable [Betti.AnRegular]

lemma periods_conj {m} {R : Type} [CommRing R] (c : C(Surface m, Surface m))
    (hc : ∀ x, c x = x.map conj) (v : Betti.cohom R (Surface m) 1)
    {g a} (ha : a ∈ loop (K m) g) :
    (periods m R (Betti.pullH R c 1 v)).val (a,g) =
      (periods m R v).val (flip a,reflection * g) :=
  periods_transport _ _ ha (flip_loop ha) _ (continuous_const_smul J)
    (fun _ => (flip_real_smul ..).symm) (fun _ => (hc _).trans (point_conj ..))

end OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization.Eichler

open UpperHalfPlane Pat ModularForm MixedTate.Modular
open scoped ComplexConjugate MatrixGroups

/-! ## Symbols of holomorphic forms -/

abbrev Form := A.rep 2

lemma slash_shift (f : Form) (a : GLQr) (g) :
    (f.val (GLQr.ad a * g) ∣[(2:ℤ)] a.val) = f.val g := by
  rw [(A.form f).slash,Nat.cast_ofNat, ← SlashAction.slash_mul,adj_self,slash_Z a.val.det.ne_zero]
  simp

def hol : Form →ₗ[ℂ] Ind → ℂ :=
  LinearMap.pi fun x =>
    LinearMap.proj (GLQr.real x.1 • I) ∘ₗ ePrimitive ∘ₗ A.ev _ (GLQr.ad x.1 * x.2) -
      LinearMap.proj I ∘ₗ ePrimitive ∘ₗ A.ev _ x.2

lemma hol_at (f : Form) (a g) :
    hol f (a,g) = eConst a.val (f.val (GLQr.ad a * g)) := by
  rw [eConst,slash_shift,← GLQr.real_eq_toReal]
  rfl

lemma hol_is (f : Form) : IsSymbol (hol f) where
  mul a b g := by
    rw [hol_at,hol_at,hol_at,map_mul,mul_assoc, Subgroup.coe_mul,
      ((A.form f).isGlobal _).eConst_mul a.property, slash_shift,add_comm]
  upper a g ha := by
    rw [hol_at]; exact ((A.form f).isGlobal _).eConst_upper a.property ha

lemma hol_shift (f : Form) (g) :
    hol (Form.ρ g f) = shift g (hol f) := by
  funext ⟨a,x⟩
  change _ = hol f (a,x*g)
  rw [hol_at,hol_at,A.val_ρ,mul_assoc]

lemma bar_primitive (f : Form) (g) :
    ePrimitive ((A.bar f).val g) =
      fun z => conj (ePrimitive (f.val (reflection * g)) (J • z)) := by
  apply ((A.form _).isGlobal _).primitive.unique
  have h := ((A.form f).isGlobal (reflection * g)).primitive
  refine ⟨fun z => ?_, by
    simpa [Function.comp_def] using
      (Complex.continuous_conj.tendsto _).comp
        (h.infinity.comp (tendsto_smul_atImInfty (g:=J) (by simp)))⟩
  have h' := (h.deriv (J • z)).conj_conj
  rw [show conj ((J • z : ℍ) : ℂ) = -(z : ℂ) from by simp [coe_J_smul]] at h'
  have h'' := HasDerivAt.comp (z:ℂ) (show HasDerivAt _ _ ((-(fun x => x)) (z:ℂ)) from h')
    (hasDerivAt_id' _).neg
  rw [A.bar_val]
  simp only [map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal,mul_neg,neg_mul,
    neg_neg,mul_one] at h''
  exact deriv_congr_upper h'' (fun w => by simp [← coe_J_smul])

lemma hol_bar (f : Form) (a g) :
    conj (hol (A.bar f) (a,g)) = hol f (flip a, reflection * g) := by
  have e : J • I = I := by ext; rw [coe_J_smul]; simp
  have e' := flip_real_smul a I
  rw [e] at e'
  rw [hol_at,hol_at,eConst,eConst,slash_shift,slash_shift,bar_primitive,bar_primitive,
    ← GLQr.real_eq_toReal,← GLQr.real_eq_toReal,map_sub,starRingEnd_self_apply,starRingEnd_self_apply,
    flip_ad_mul,e,e']

/-- Sum of holomorphic and antiholomorphic symbols, with minus sign
to absorb the Tate twist in the swap. -/
def pair : (Fin 2 → Form) →ₗ[ℂ] Ind → ℂ :=
  hol ∘ₗ LinearMap.proj 0 -
    LinearMap.funLeft ℂ ℂ (fun x : Ind => (flip x.1, reflection * x.2))
      ∘ₗ hol ∘ₗ LinearMap.proj 1

lemma pair_apply (f) (a g) :
    pair f (a,g) = hol (f 0) (a,g) - hol (f 1) (flip a,reflection * g) := rfl

lemma pair_swap (f) (a g) :
    pair (f ∘ Fin.rev) (a,g) = -pair f (flip a,reflection * g) := by
  rw [pair_apply,pair_apply,flip_sq,← mul_assoc,reflection_sq,one_mul,neg_sub]; rfl

lemma pair_sum (f) : pair f = hol (f 0) + conj ∘ hol (-A.bar (f 1)) := by
  funext ⟨a,g⟩
  rw [pair_apply,Pi.add_apply,Function.comp_apply,map_neg,Pi.neg_apply,map_neg,hol_bar,sub_eq_add_neg]

lemma pair_is (f) : IsSymbol (pair f) := by
  rw [pair_sum]
  exact (hol_is _).add ((hol_is _).map _)

lemma pair_shift (g f) :
    pair (fun i => Form.ρ g (f i)) = shift g (pair f) := by
  funext ⟨a,x⟩
  change _ = pair f (a,x*g)
  rw [pair_apply,pair_apply,hol_shift,hol_shift,← mul_assoc]; rfl

/-! ## Detection even after restriction to loops -/

open Filter Topology CongruenceSubgroup

lemma smooth (f : Form) (g : GLAd) :
    ∀ᶠ x in 𝓝 (1:GLAd), f.val (x*g) = f.val g :=
  ((A.form f).smooth.comp_continuous (continuous_id.mul continuous_const)
    {f.val g}).mem_nhds (by simp)

lemma slash_sl (f : Form) (g) (γ : SL(2,ℤ))
    (h : f.val (GLQr.ad (GLQr.sl γ) * g) = f.val g) :
    f.val g ∣[(2:ℤ)] γ = f.val g := by
  simpa only [h,GLQr.sl_qsl,slash_qsl] using slash_shift f (GLQr.sl γ) g

lemma detects_two (f f' : Form) (h : ∀ g : GLAd, ∀ᶠ x in 𝓝 (1:GLAd), ∀ a : GLQr,
    GLQr.ad a = x → hol f (a,g) + conj (hol f' (a,g)) = 0) :
    f = 0 ∧ f' = 0 := by
  have r (g : GLAd) : f.val g = 0 ∧ f'.val g = 0 := by
    obtain ⟨m,_,hm⟩ := K_basis.mem_iff.mp (((h g).and (smooth f g)).and (smooth f' g))
    have hh := fun γ hγ => hm ((GLQr.ad_sl_mem_Kp m γ).mpr hγ)
    refine detect ((A.form f).isGlobal g) ((A.form f').isGlobal g)
      (fun γ hγ => slash_sl _ _ _ (hh γ hγ).1.2)
      (fun γ hγ => slash_sl _ _ _ (hh γ hγ).2) ?_
    intro γ hγ
    have := (hh γ hγ).1.1 _ rfl
    rw [hol_at,hol_at,(hh γ hγ).1.2,(hh γ hγ).2,GLQr.sl_qsl] at this
    exact this
  exact ⟨Subtype.ext (funext fun g => (r g).1),Subtype.ext (funext fun g => (r g).2)⟩

lemma detects (f : Fin 2 → Form) {L : Subgroup GLAd} (hL : (L : Set GLAd) ∈ 𝓝 (1:GLAd))
    (h : ∀ g, ∀ a ∈ loop L g, pair f (a,g) = 0) :
    f = 0 := by
  obtain ⟨h₀,h₁⟩ := detects_two (f 0) (-A.bar (f 1)) (fun g => by
    have e : ∀ᶠ x in 𝓝 (1:GLAd), g⁻¹ * x * g ∈ L :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto _ (by simpa)
    filter_upwards [e]
    rintro _ hx a rfl
    have := h _ _ (mem_loop.mpr hx)
    rw [pair_sum] at this
    exact this)
  funext i
  fin_cases i
  · exact h₀
  · change f 1 = _
    rw [← A.bar_bar (f 1), neg_eq_zero.mp h₁, map_zero]; rfl

lemma pair_injective : Function.Injective pair :=
  (injective_iff_map_eq_zero _).mpr fun f h =>
    detects f (L:=⊤) (by simp) (fun g a _ => congrFun h _)

/-! ## Embedding into Par -/

abbrev Fixed (m : Lvl) := Form.Fixed (K m)

abbrev Twin (m : Lvl) := Fin 2 → Fixed m

def embed (m) : Twin m →ₗ[ℂ] Par (K m) ℂ :=
  Scalar.restrict ∘ₗ
    ((pair ∘ₗ LinearMap.pi (fun i => (Fixed m).subtype ∘ₗ LinearMap.proj i))
      |>.codRestrict _ (fun f => ⟨pair_is _,fun a g k => by
        change shift k (pair (fun i => (f i).val)) (a,g) = _
        rw [← pair_shift]
        simp_rw [fun i => Form.mem_Fixed.mp (f i).property k k.property]
        rfl⟩))

lemma embed_val {m} (f : Twin m) {g a} (ha : a ∈ loop (K m) g) :
    (embed m f).val (a,g) = pair (fun i => (f i).val) (a,g) :=
  Scalar.restrict_apply _ ha

lemma embed_injective (m) : Function.Injective (embed m) := by
  refine (injective_iff_map_eq_zero _).mpr fun f h => ?_
  have := detects (fun i => (f i).val) (K_co m).nhds (fun g a ha => by
    rw [← embed_val f ha,h]; rfl)
  exact funext fun i => Subtype.ext (congrFun this i)

/-- Remaining task: show surjectivity. -/
class Complete : Prop where
  surj (m : Lvl) : Function.Surjective (embed m)

variable [Complete]

def iso (m) : Par (K m) ℂ ≃ₗ[ℂ] Twin m :=
  (LinearEquiv.ofBijective _ ⟨embed_injective m, Complete.surj m⟩).symm

lemma pair_iso {m} (x : Par (K m) ℂ) {g a} (ha : a ∈ loop (K m) g) :
    pair (fun i => (iso m x i).val) (a,g) = x.val (a,g) := by
  rw [← embed_val _ ha,show embed m (iso m x) = x from (iso m).symm_apply_apply x]

def package : ES where
  es := iso
  symbol := pair
  symbol_injective := pair_injective
  symbol_is := pair_is
  symbol_ρ := pair_shift
  symbol_es _ := pair_iso

theorem assemblyStepES : ParES := ⟨package⟩

lemma package_swap {m} {x y : Par (K m) ℂ}
    (h : ∀ g, ∀ a ∈ loop (K m) g, y.val (a,g) = -x.val (flip a,reflection*g)) :
    package.es m y = package.es m x ∘ Fin.rev :=
  package.es_eq_of_symbol (fun g a ha =>
    (pair_swap (fun i => (iso m x i).val) a g).trans (by rw [pair_iso _ (flip_loop ha), h _ _ ha]))

end OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization.Eichler
