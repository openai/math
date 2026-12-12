module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Restriction
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
import OAI.NumberTheory.Transcendence.Geo.Spread.Along
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Arith.Galois
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Action of gauges on Artin schemes

This realizes the restriction-to-Artin homomorphism from gauges over ℚ
to the absolute Galois group of ℚ. Its kernel is exactly the image of
gauges over the algebraic closure. Surjectivity will be proven separately.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Gauge
open Cell

local notation "s₀" => algebraMap ℚ ℂ
local notation "t₀" => Sp.pt (algebraMap ℚ ℂ)

variable {k l : Type} [Field k] [NumberField k] [Field l] [NumberField l]
variable {X : Cell (SchFT k)} {Y Y' : Cell (SchFT ℚ)} {i : ℤ}


abbrev Fibers (X : Cell (SchFT k)) (i : ℤ) := (s : k →+* ℂ) → X.HB (Sp.pt s) ℂ i

def pullFibers (f : Along X Y (Sp.map (algebraMap ℚ k))) (y : Y.HB t₀ ℂ i) :
    Fibers X i :=
  fun _ => f.pullB ℂ i (Subsingleton.elim ..) y

variable [HBFinite] (g : Gauge s₀)

def fiberAct (X : Cell (SchFT k)) (i : ℤ) : Module.End ℂ (Fibers X i) :=
  (X.postQB t₀ ℂ i).conj (g.actB _ i)

def artinAct (k : Type) [Field k] [NumberField k] :
    Module.End ℂ ((k →+* ℂ) → ℂ) :=
  (artinB k t₀ ℂ).conj (g.actB _ 0)

lemma artinB_act (y) :
    artinB k t₀ ℂ (g.actB _ 0 y) = g.artinAct k (artinB k t₀ ℂ y) := by
  simp [artinAct,LinearEquiv.conj_apply]

lemma fiberAct_pull (f : Along X Y (Sp.map (algebraMap ℚ k))) (y) :
    g.fiberAct X i (pullFibers f y) = pullFibers f (g.actB _ i y) := by
  let := sftQ k
  have hh z : pullFibers f z = X.postQB t₀ ℂ i (pullB t₀ ℂ i f.vertDesc z) := by
    funext s
    rw [postQB_apply, ← Along.pullB_rcomp, Along.vertDesc_fac]
    rfl
  rw [hh,hh]
  simp [fiberAct,LinearEquiv.conj_apply,g.actB_pull]

omit [HBFinite] in
lemma pullFibers_artin (y) :
    pullFibers (artinPt k) (i := 0) y =
      fun s => unitB (Sp.pt s) ℂ (artinB k t₀ ℂ y s) :=
  funext (pullB_artinPt k t₀ ℂ y)

lemma fiberAct_unit (x : (k →+* ℂ) → ℂ) :
    g.fiberAct (𝟙_ (Cell (SchFT k))) 0 (fun s => unitB (Sp.pt s) ℂ (x s)) =
      fun s => unitB (Sp.pt s) ℂ (g.artinAct k x s) := by
  obtain ⟨y,rfl⟩ := (artinB k t₀ ℂ).surjective x
  erw [← pullFibers_artin, fiberAct_pull, pullFibers_artin, artinB_act]


omit [HBFinite] in
lemma pullFibers_smulpt (f : Along X Y (Sp.map (algebraMap ℚ k))) (x y) :
    pullFibers (((artinPt k).tensor f).lcomp (λ_ X).inv)
      (crossB t₀ ℂ (zero_add i) x y) =
      fun s => artinB k t₀ ℂ x s • pullFibers f y s := by
  funext s
  rw [pullFibers,Along.pullB_lcomp]
  erw [Along.pullB_crossB,pullB_artinPt]
  have he a : unitB (Sp.pt s) ℂ a = a • unitB (Sp.pt s) ℂ 1 := by rw [← map_smul]; simp
  erw [he, map_smul, LinearMap.smul_apply, map_smul,
    unitB_oneS, crossS_one_left,
    ← LinearMap.comp_apply, ← pullS_comp, Iso.inv_hom_id, pullS_id]
  rfl

lemma fiberAct_smul (x : (k →+* ℂ) → ℂ) (y : Fibers X i) :
    g.fiberAct X i (fun s => x s • y s) =
      fun s => g.artinAct k x s • g.fiberAct X i y s := by
  obtain ⟨x,rfl⟩ := (artinB k t₀ ℂ).surjective x
  have h : Function.Surjective (pullFibers X.toPostQ (i := i)) :=
    (X.postQB t₀ ℂ i).surjective
  obtain ⟨y,rfl⟩ := h y
  erw [← pullFibers_smulpt, fiberAct_pull, g.actB_cross,
    pullFibers_smulpt, fiberAct_pull, artinB_act]

lemma artinAct_mul (x y) :
    g.artinAct k (x * y) = g.artinAct k x * g.artinAct k y := by
  funext s
  apply (unitB (Sp.pt s) ℂ).injective
  have h := g.fiberAct_unit (x*y)
  simp only [Pi.mul_apply, ← smul_eq_mul, map_smul] at h
  rw [fiberAct_smul, fiberAct_unit] at h
  conv_rhs => rw [Pi.mul_apply, ← smul_eq_mul, map_smul]
  exact congrFun h.symm s

lemma artinAct_natural (u : k →+* l) (x) :
    g.artinAct l (fun s => x (s.comp u)) = fun s => g.artinAct k x (s.comp u) := by
  let f := (Along.singleCart (SFT.Cart.base (Sp.map u))).comp' (artinPt k)
    (Sp.map (algebraMap ℚ l)) (Subsingleton.elim ..)
  have hh y : pullFibers f (i := 0) y =
      fun s => unitB (Sp.pt s) ℂ (artinB k t₀ ℂ y (s.comp u)) := by
    funext s
    rw [pullFibers, Along.pullB_comp' ℂ 0 (Along.change_pt (t := s) (u := u) rfl)
      (Subsingleton.elim ..), pullB_artinPt, Along.pullB_unitB]
  obtain ⟨x,rfl⟩ := (artinB k t₀ ℂ).surjective x
  have h := g.fiberAct_pull f x
  erw [hh, hh, artinB_act g x, fiberAct_unit] at h
  exact funext fun s => (unitB (Sp.pt s) ℂ).injective (congrFun h s)


lemma mul_artinAct (h : Gauge s₀) (x) :
    (g*h).artinAct k x = g.artinAct k (h.artinAct k x) := by
  obtain ⟨x,rfl⟩ := (artinB k t₀ ℂ).surjective x
  rw [← artinB_act, ← artinB_act, ← artinB_act]
  erw [BaseGauge.mul_actB]
  rfl

lemma one_artinAct (x) :
    (1 : Gauge s₀).artinAct k x = x := by
  obtain ⟨x,rfl⟩ := (artinB k t₀ ℂ).surjective x
  rw [← artinB_act]
  erw [BaseGauge.one_actB]
  rfl

lemma artinAct_one :
    g.artinAct k 1 = 1 := by
  let x := (g⁻¹).artinAct k 1
  have hx : g.artinAct k x = 1 := by
    unfold x; rw [← mul_artinAct, mul_inv_cancel, one_artinAct]
  have h := (g.artinAct_mul (k := k) 1 x).symm
  rwa [one_mul, hx, mul_one] at h

lemma exists_artin_image (s : k →+* ℂ) :
    ∃ t, ∀ x, g.artinAct k x s = x t := by
  classical
  let e (t u : k →+* ℂ) : ℂ := if t = u then 1 else 0
  have he : ∑ t, e t = 1 := by ext; simp [e]
  have : ∃ t, g.artinAct k (e t) s ≠ 0 := by
    by_contra! hh
    have h := g.artinAct_one (k := k)
    conv at h => lhs; rw [← he, map_sum]
    simpa [hh] using congrFun h s
  obtain ⟨t,ht⟩ := this
  refine ⟨t, fun x => mul_right_cancel₀ ht ?_⟩
  have hx : x * e t = x t • e t := by ext u; by_cases h : t=u <;> simp [e, h]
  have h := (g.artinAct_mul x (e t)).symm
  rw [hx, map_smul] at h
  exact congrFun h s

def actEmb (s : k →+* ℂ) : k →+* ℂ :=
  (g.exists_artin_image s).choose

lemma artinAct_apply (x) (s : k →+* ℂ) :
    g.artinAct k x s = x (g.actEmb s) :=
  (g.exists_artin_image s).choose_spec _


lemma actEmb_comp (s : l →+* ℂ) (u : k →+* l) :
    g.actEmb (s.comp u) = (g.actEmb s).comp u := by
  ext x
  have h := congrFun (g.artinAct_natural u (fun t => t x)).symm s
  rw [artinAct_apply, artinAct_apply] at h
  exact h

open IntermediateField

variable {K L : IntermediateField ℚ ℂ}

private lemma extendEmb : ∃ φ : qbar → ℂ,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x : K),
      φ (inclQbar K x) = g.actEmb (algebraMap K ℂ) x := by
  suffices ∀ z : qbar, ∃ w, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x : K),
      inclQbar K x = z → w = g.actEmb (algebraMap K ℂ) x by
    choose φ hφ using this
    exact ⟨φ, fun _ _ _ => hφ _ _ _ rfl⟩
  intro z
  let K := ℚ⟮(z:ℂ)⟯
  have : FiniteDimensional ℚ K :=
    adjoin.finiteDimensional (mem_algebraicClosure_iff.mp z.prop).isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ _
  let x : K := ⟨z, mem_adjoin_simple_self ℚ (z : ℂ)⟩
  refine ⟨g.actEmb (algebraMap K ℂ) x, ?_⟩
  intro L _ y h
  let i := inclusion (show K ≤ L by
    unfold K; rw [adjoin_simple_le_iff, ← h]
    exact y.prop)
  exact (DFunLike.congr_fun (g.actEmb_comp (algebraMap L ℂ) i.toRingHom) x).trans
    (congrArg (g.actEmb (algebraMap L ℂ)) (show i x = y from Subtype.ext (
      congrArg (Subtype.val : qbar → ℂ) h.symm)))

open Algebra in
lemma exists_gal_actEmb : ∃ σ : ℂ ≃+* ℂ, ∀ (k : Type) [Field k] [NumberField k]
    (s : k →+* ℂ), g.actEmb s = σ.toRingHom.comp s := by
  obtain ⟨φ,hφ⟩ := g.extendEmb
  have h (x y : qbar) :
      φ 0 = 0 ∧ φ 1 = 1 ∧ φ (x*y) = φ x * φ y ∧ φ (x+y) = φ x + φ y := by
    let K := ℚ⟮(x:ℂ), (y:ℂ)⟯
    have : FiniteDimensional ℚ K :=
      finiteDimensional_adjoin_pair (mem_algebraicClosure_iff.mp x.prop).isIntegral
        (mem_algebraicClosure_iff.mp y.prop).isIntegral
    have : NumberField K := NumberField.of_module_finite ℚ _
    obtain ⟨a,hx⟩ : ∃ a : K, inclQbar K a = x :=
      ⟨⟨x, mem_adjoin_pair_left ℚ _ (y:ℂ)⟩,rfl⟩
    obtain ⟨y,hy⟩ : ∃ a : K, inclQbar K a = y :=
      ⟨⟨y, mem_adjoin_pair_right ℚ (x:ℂ) _⟩,rfl⟩
    rw [← hx, ← hy, ← map_mul, ← map_add]
    simp only [hφ]
    exact ⟨by simpa using hφ K 0, by simpa using hφ K 1, map_mul .., map_add ..⟩
  let f : qbar →+* ℂ :=
    { toFun := φ
      map_one' := (h 0 0).2.1
      map_mul' := fun x y => (h x y).2.2.1
      map_zero' := (h 0 0).1
      map_add' := fun x y => (h x y).2.2.2 }
  obtain ⟨σ,hσ⟩ := Fields.exists_extend f.toRatAlgHom
    (.inl (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  refine ⟨σ.toRingEquiv, fun k _ _ s => ?_⟩
  let K := s.toRatAlgHom.fieldRange
  let u := s.toRatAlgHom.equivFieldRange
  have : NumberField K := NumberField.of_ringEquiv _ _ u.toRingEquiv
  ext x
  calc g.actEmb s x
    _ = g.actEmb (algebraMap K ℂ) (u x) :=
      DFunLike.congr_fun (g.actEmb_comp (algebraMap K ℂ) u.toRingHom) x
    _ = φ (inclQbar K (u x)) := (hφ ..).symm
    _ = _ := (hσ _).symm

def FixesArtin : Prop :=
  ∀ (k : Type) (_ : Field k) (_ : NumberField k), ∀ x, g.artinAct k x = x

lemma fixesArtin_of_inv_mul (h : Gauge s₀)
    (he : ∀ (k : Type) (_ : Field k) (_ : NumberField k), ∀ x, g.artinAct k x = h.artinAct k x) :
    (g⁻¹*h).FixesArtin := by
  intro k _ _ x
  rw [mul_artinAct, ← he, ← mul_artinAct, inv_mul_cancel, one_artinAct]

lemma FixesArtin.fiber {g} (hg : FixesArtin g) {s : k →+* ℂ} {x y : Fibers X i}
    (h : x s = y s) : g.fiberAct X i x s = g.fiberAct X i y s := by
  classical
  let e (u) : ℂ := if u = s then 1 else 0
  have hh : (fun t => e t • x t) = (fun t => e t • y t) := by
    funext t
    obtain rfl|he := eq_or_ne t s
    · rw [h]
    · simp [e,he]
  replace hh := congrArg (g.fiberAct X i) hh
  rw [fiberAct_smul, fiberAct_smul, hg] at hh
  simpa [e] using congrFun hh s

variable {l : Type} [Field l] [CharZero l] [Algebra.IsAlgebraic ℚ l]

omit [HBFinite] in
theorem quotients_rat [ForgetToQ] (t : l →+* ℂ) :
    Quotients (show t.comp (algebraMap ℚ l) = s₀ from Subsingleton.elim ..) := by
  intro X i
  obtain ⟨Y,f,hf⟩ := ForgetToQ.exists_surj X
  exact ⟨Y,f,LinearMap.baseChange_surjective ℂ (hf ℚ i _ _)⟩

theorem FixesArtin.lift [Spread.BasicFacts.{0}] [ForgetToQ]
    {g} (hg : FixesArtin g) (t : l →+* ℂ) :
    ∃ h : Gauge t, res (algebraMap ℚ l) (Subsingleton.elim ..) h = g := by
  apply exists_res_of_consistent _ (quotients_rat t)
  apply consistent_of_actB
  intro X Y Y' f f' i y y'
  obtain ⟨K,_,_,u,Z,a,b,b',ha,rfl,rfl⟩ := Spread.along_pair_descends_nf f f'
  have hu := Along.change_pt (t := t) (u := u) rfl
  simp only [Along.pullB_comp' ℂ i hu (Subsingleton.elim ..), (ha.bijective_pullB ℂ i hu).1.eq_iff]
  intro h
  have hh := hg.fiber (x := pullFibers b y) (y := pullFibers b' y') h
  rw [fiberAct_pull, fiberAct_pull] at hh
  exact hh


lemma artinAct_res_nf (s : k →+* ℂ) (h : Gauge s) (x) :
    (res (algebraMap ℚ k)
      (show s.comp (algebraMap ℚ k) = s₀ from Subsingleton.elim ..) h).artinAct k x s = x s := by
  obtain ⟨x,rfl⟩ := (artinB k t₀ ℂ).surjective x
  rw [← artinB_act]
  apply (unitB (Sp.pt s) ℂ).injective
  rw [← pullB_artinPt, ← pullB_artinPt, ← res_pullB]
  exact DFunLike.congr_fun h.actB_unit _

omit [Algebra.IsAlgebraic ℚ l] in
lemma fixesArtin_res {t : l →+* ℂ}
    (ht : ∀ (k : Type) (_ : Field k) (_ : NumberField k) (s : k →+* ℂ),
      ∃ u, t.comp u = s)
    (h : Gauge t) :
    FixesArtin (res (algebraMap ℚ l) (Subsingleton.elim ..) h) := by
  intro k _ _ x
  funext s
  obtain ⟨u,hu⟩ := ht k _ inferInstance s
  rw [← res_res (show s.comp (algebraMap ℚ k) = s₀ from Subsingleton.elim ..)
    hu _ (Subsingleton.elim ..)]
  exact artinAct_res_nf ..

end OAI.NumberTheory.Transcendence.Gauge
