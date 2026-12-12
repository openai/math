module

import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Spanning
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath
public import OAI.NumberTheory.Transcendence.MixedTate.Actor.Reflection

/-!
# Construction of a Hoffman actor

Use the *ordinary* loop vertex at 1/2 on the projective line minus 0, 1, ∞.
Its loop magnus coordinates can be normalized on two analytic inertia loops.
The leading-term comparison guarantees this coordinate change is integral.
Apply joint specialization with cyclotomic character over the whole Galois
group, and the two-conjugator recovery.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Arithmetic

open Curves Series Function Matrix
attribute [local instance] analyticCurve

local notation "R" => ℤ_[2]

abbrev inc := algebraMap Q ℂ

structure Chart (A : Type) [CommRing A] [Algebra Q A] where
  point : Sol (RingHom.id Q) A
  b : PathBasis (Sol inc A) Bool
  ω : Bool → KaehlerDifferential Q A
  basis : IsFormBasis ω

namespace Chart

variable {A : Type} [CommRing A] [Algebra Q A] (F : Chart A)

abbrev o := F.point.extend inc

def frame : PathFrame Q A Bool := ⟨F.point, F.point, F.b, F.ω, F.basis⟩

abbrev Ω := ProPath F.o F.o

theorem bound {n : ℕ} : Bound.fin n ≤ Bound.top := by simp

def series (p : F.Ω) : PowS R := ofTrunc fun n _ => F.b.proBetti R n p

theorem trunc_series (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.series p) = F.b.proBetti R n p :=
  trunc_ofTrunc _ (fun _ _ _ _ => F.b.trunc_proBetti ..) _ _

def mag : F.Ω →* U R :=
  MonoidHom.mk' (fun p => ⟨F.series p, by
    change aug _ = 1
    rw [← aug_trunc (bound (n := 0)), trunc_series, PathBasis.aug_proBetti]⟩) fun p q =>
  Subtype.ext (show F.series (q.trans p) = _ * _ from trunc_ext fun n _ => by
    rw [map_mul, trunc_series, trunc_series, trunc_series, PathBasis.proBetti_trans])

theorem trunc_mag (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.mag p).val = F.b.proBetti R n p :=
  F.trunc_series n p

theorem continuous_mag : Continuous F.mag := by
  apply continuous_induced_rng.mpr
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [Function.comp_apply, trunc_mag]
  exact F.b.continuous_proBetti

theorem mag_gen (i) : F.mag (.of (F.b.gen F.o i)) = x i :=
  Subtype.ext (trunc_ext fun n _ => by rw [trunc_mag]; simp [x_val])

theorem mag_universal (f : F.Ω →* U R) (hf : Continuous f) :
    ∃ a, ∀ p, runU a (F.mag p) = f p := by
  let a := fun i => f (.of (F.b.gen F.o i))
  refine ⟨a, fun p => ?_⟩
  induction p using ProPath.induction with
  | closed => exact isClosed_eq ((continuous_runU _).comp F.continuous_mag) hf
  | of p =>
    suffices e : ((runU a).comp F.mag).comp (ProPath.ofLoop _) = f.comp (ProPath.ofLoop _)
      from DFunLike.congr_fun e p
    apply F.b.hom_ext
    intro i
    change runU _ (F.mag (.of _)) = a i
    rw [mag_gen, runU_x]

/-! ## Normalization on two loops -/

theorem normalize (ell : Bool → F.Ω)
    (bij : Bijective (runU (F.mag ∘ ell))) :
    ∃ n : F.Ω →* U R, Continuous n ∧
      (∀ p, runU (F.mag ∘ ell) (n p) = F.mag p) ∧
      (∀ i, n (ell i) = x i) ∧
      (∀ f : F.Ω →* U R, Continuous f → ∀ p, runU (f ∘ ell) (n p) = f p) := by
  let e := MulEquiv.ofBijective _ bij
  refine ⟨e.symm.toMonoidHom.comp F.mag, ?_, fun _ => e.apply_symm_apply _,
    fun i => e.injective (Eq.trans (e.apply_symm_apply _) (runU_x (F.mag ∘ ell) i).symm), ?_⟩
  · have he : Continuous e.symm :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (continuous_runU _)).symm.continuous
    exact he.comp F.continuous_mag
  intro f hf p
  obtain ⟨a, ha⟩ := F.mag_universal f hf
  rw [show f ∘ ell = fun i => runU a ((F.mag ∘ ell) i) from funext fun i => (ha _).symm,
    ← runU_runU]
  change runU a (e (e.symm _)) = _
  rw [e.apply_symm_apply, ha]

variable [SmoothCurve Q A] [CurveTopo]

def hol (p : πpath F.o F.o) : U ℂ :=
  ⟨regularHolonomy F.ω .top p, by simp⟩

def C : Bool → U ℂ := fun i => F.hol (F.b.gen F.o i)

theorem trunc_compare (f : U ℂ) (n) :
    trunc (bound (n := n)) (runU F.C f).val =
    F.b.comparison n (oneForm inc ∘ F.ω) F.o F.o (trunc bound f.val) := by
  rw [val_runU, send, trunc_subst, PathBasis.comparison, PathBasis.lift_self]
  simp [C, hol, regularHolonomy, PathBasis.liftLoop]

def realize (p : F.Ω) : U ℂ := runU F.C (carry emb (F.mag p))

theorem realize_of (p : πpath F.o F.o) :
    F.realize (.of p) = F.hol p :=
  Subtype.ext (trunc_ext fun n _ => by
    rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag,
      PathBasis.proBetti_of, PathBasis.map_betti, PathBasis.comparison_betti]
    simp [hol, regularHolonomy])

theorem change_bijective (m : LoopModel) (ell : Bool → πpath F.o F.o)
    (he : ∀ i, F.hol (ell i) = m.L i)
    (hl : Leading F.C m.t) :
    Bijective (runU (F.mag ∘ (fun i => .of (ell i)))) := by
  apply Leading.bijective _ isUnit_one
  intro i j
  have h := m.leading i j
  rw [← he, ← realize_of, realize, hl.run, val_carry, Series.map_apply] at h
  apply emb_injective
  apply mul_left_cancel₀ m.nz
  rw [Function.comp_apply, h]
  split <;> simp

/-! ## Specialization arrows and loop period vectors -/

variable [Curves.Perfect]

theorem realize_coeff (n : ℕ) (p : F.Ω) :
    (trunc bound (F.realize p).val).coeff =
      (F.frame.vertex n).P.val *ᵥ (Series.map emb (F.b.proBetti R n p)).coeff := by
  rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag, PathFrame.vertex_P]
  change _ = (F.b.compGL F.ω n F.o F.o).val *ᵥ _
  rw [F.b.compGL_val F.basis, toMatrix_mulVec]

variable [ProGalois]

abbrev gal (s : Gamma) : F.Ω ≃ₜ F.Ω :=
  ProPath.galK F.point F.point s

omit [Curves.Perfect] [CurveTopo] in
theorem gal_vector (n : ℕ) (p : πpath F.o F.o) (s : Gamma) :
    (Series.map emb (F.b.proBetti R n (F.gal s (.of p)))).coeff =
      ((F.frame.vertex n).galC two s).val *ᵥ (F.b.betti ℂ n p).coeff := by
  have h := F.b.map_gal_proBetti n F.point F.point (ZHat.continuous_proj two) s (.of p)
  rw [PathBasis.proBetti_of] at h
  rw [← F.b.map_betti emb]
  funext w
  have coeff_map (u : TWords R Bool n) :
      (Series.map emb u).coeff = emb ∘ u.coeff := by ext; simp
  simp only [coeff_map]
  rw [Function.comp_apply, gal]
  erw [← h, RingHom.map_mulVec]
  rfl

theorem arrows_loop (n : ℕ) (p : πpath F.o F.o) (s : Gamma)
    (G : Graph) (h : Arrows (F.frame.vertex n) s G)
    (w : List Bool) (hw : w.length ≤ n) :
    G.edge ((F.hol p).val w) ((F.realize (F.gal s (.of p))).val w) := by
  let v : Word Bool n := ⟨w, hw⟩
  have e (q : F.Ω) :
      (F.realize q).val w =
        (trunc bound (F.realize q).val).coeff v :=
    by rw [coeff_eq, trunc_apply _ _ v.isLe]
  rw [← realize_of, e, e, realize_coeff, realize_coeff, PathBasis.proBetti_of,
    PathBasis.map_betti, gal_vector, mulVec_mulVec]
  refine G.sum _ fun j => G.mul (h _ _) ?_
  rw [← F.b.map_betti (Int.castRingHom ℂ)]
  simpa only [coeff_eq, Series.map_apply, Int.coe_castRingHom] using G.int ((F.b.betti ℤ n p).coeff j)

open scoped ComplexConjugate
open Filter

theorem actor (m : LoopModel) (period_m : m.t = period)
    (kz : IsKZ m.A.val)
    (real : ∀ w, conj (m.A.val w) = m.A.val w)
    (ell : Bool → πpath F.o F.o)
    (he : ∀ i, F.hol (ell i) = m.L i)
    (hl : Leading F.C m.t)
    (T : Scaling)
    (hp : ∀ n, Primed (F.frame.vertex n)) :
    ActorAssembly := by
  let p : Bool → F.Ω := fun i => .of (ell i)
  obtain ⟨u, cont, norm, xu, univ⟩ :=
    F.normalize p (F.change_bijective m ell he hl)
  have eq (q : F.Ω) : runU m.L (carry emb (u q)) = F.realize q := by
    rw [realize, ← norm, carry_runU, runU_runU]
    congr 2
    funext i
    rw [← he, ← realize_of]; rfl
  obtain ⟨g, hg⟩ := T.five
  refine m.actor period_m kz real emb T.char T.cont bar g T.neg hg
    (fun s i => u (F.gal s (p i))) ?_ ?_ ?_ ?_
  · exact continuous_pi fun i => cont.comp
      (ProPath.continuous_galK _ _ continuous_id continuous_const)
  · simpa [gal] using funext xu
  · intro s t
    let f : F.Ω →* U R := u.comp (MonoidHom.mk' (F.gal s)
      fun a b => ProPath.galK_trans _ _ _ _ b a)
    funext i
    conv => lhs; rw [gal, ProPath.galK_mul]
    exact (univ f (cont.comp (F.gal s).continuous) (F.gal t (p i))).symm
  intro s
  choose G arrows t barG using fun n => T.transfer _ (hp n) s
  let H := Graph.eventual G
  have ht : H.edge m.t (emb (T.char s) * m.t) := period_m.symm ▸ Eventually.of_forall t
  have unit : IsUnit (T.char s) := (Group.isUnit s).map T.char
  refine ⟨H.frac, ⟨emb_injective, unit, H.to_frac ht,
    H.inv_frac ht m.nz (mul_ne_zero (unit.map emb).ne_zero m.nz), ?_⟩,
    fun hs z => H.to_frac (Eventually.of_forall fun n => barG n hs z)⟩
  intro i
  rw [eq, ← he]
  exact fun w => H.to_frac <| (eventually_ge_atTop w.length).mono fun n hw =>
    F.arrows_loop n (ell i) s _ (arrows n) w hw

end Chart

open Curves.Tangent

namespace Middle

open scoped ComplexConjugate

theorem real (w) : conj (associator w) = associator w := by
  have h : associator w ∈ hoffSpan ℝ w.length := by
    rw [← associator_kz.spanning ℝ]; exact coeff_mem rfl
  unfold hoffSpan at h
  generalize associator w = z at *
  induction h using Submodule.span_induction with
  | mem _ hx => obtain ⟨_, rfl⟩ := hx; simp [hoffman]
  | zero => simp
  | add => simp_all
  | smul => simp_all

abbrev half : ℝ := 1/2

theorem hhalf : half ∈ Set.Ioo 0 1 := by norm_num [half, Set.mem_Ioo]

abbrev mid : poleDomain (liPole 1) := ⟨half, clear_one half hhalf⟩

theorem slit_mid (i) : (mid : ℂ) ∈ slit (liPole 1) (liPole 1 i) := by
  cases i
  · simpa [mid] using clear_one.slit_zero hhalf
  · simpa [mid] using clear_one.slit_one hhalf

def B (i : Bool) : U ℂ :=
  ⟨frame (liPole 1) (liPole 1 i) mid (Real.log half), aug_frame _ _ (slit_mid i) _⟩

theorem B_A : ((B true)⁻¹ * B false).val = associator := by
  rw [associator, straight, backward, show 1 - (1:ℝ)/2 = 1/2 by norm_num]
  simp [forward, B, half]

def model : LoopModel where
  t := period
  nz := tatePeriod_ne_zero
  L i := B i * circ period i * (B i)⁻¹
  B := B
  inter i := by rw [inv_mul_cancel_right]
  norm i j k := by
    have h : axis i ((B true)⁻¹ * B false) = axis i 1 := by
      apply axis_eq
      intro n
      cases n with
      | zero =>
        have nil (u : U ℂ) : u.val [] = 1 := u.property
        exact (nil _).trans (nil _).symm
      | succ n => rw [B_A, associator_kz.replicate i (by omega)]; simp [List.replicate_succ]
    rw [map_one, map_mul, map_inv, inv_mul_eq_one] at h
    cases j <;> cases k <;> simp [h]

theorem mid_loop (p : Bool ↪ ℂ) (hp : p = liPole 1)
    (z : poleDomain p) (hz : (z : ℂ) = half) (i) :
    ∃ γ : πpath z z, poleHolonomy p .top γ = (model.L i).val := by
  subst p
  obtain rfl : z = mid := Subtype.ext hz
  let p := liPole (1 : ℂˣ)
  let t : Endpoint ℂ := (p i, if i then -1 else 1)
  let w : ℂ := Real.log half
  have he : (mid:ℂ) - t.1 = Complex.exp w * t.2 := by
    rw [show Complex.exp w = half by rw [← Complex.ofReal_exp, Real.exp_log hhalf.1]]
    cases i <;> norm_num [mid, t, p, half]
  let a : Anchor p t := ⟨mid, w, slit_mid i, .inr he⟩
  let b : Anchor p t := ⟨mid, w + period, slit_mid i,
    .inr (by rwa [Complex.exp_add, period, Complex.exp_two_pi_mul_I, mul_one])⟩
  obtain ⟨γ, hγ⟩ := a.transport b
  refine ⟨γ, a.unit.mul_right_cancel ?_⟩
  erw [← hγ]
  change frame p (p i) mid (w + period) = (model.L i * model.B i).val
  rw [frame_add, residue_eq_X _ _ i rfl, ← model.inter]
  rfl

def poles : Bool ↪ Q :=
  ⟨fun i => if i then 1 else 0, by intro i j; cases i <;> cases j <;> simp⟩

abbrev line := poleLine poles

theorem poles_ok : poleMap poles inc = liPole 1 := by
  ext i
  cases i
  · change inc (0 : Q) = 0
    exact map_zero inc
  · change inc (1 : Q) = ((1 : ℂˣ) : ℂ)⁻¹
    simp

variable [CurveTopo] [Curves.Perfect] [FreeLine] [ProGalois]
    [Drive.Closure] [CoverReady False]

theorem build (d : LoopD.DQual) : ActorAssembly := by
  obtain ⟨T⟩ := scaling d
  obtain ⟨b, hb⟩ := poleLine_normal poles inc
  let z : poleDomain (poleMap poles inc) := ⟨half, poles_ok.symm ▸ mid.property⟩
  obtain ⟨point, hpoint⟩ := exists_polePt poles (z := z)
    ⟨1/2, by rw [map_div₀, map_one, map_ofNat]; simp [z, half]⟩
  let F : Chart line.R := ⟨point, b, poleDlog poles, poleDlog_basis poles inc⟩
  have hmid : ((poleEquiv poles inc F.o) : ℂ) = half :=
    congrArg Subtype.val hpoint
  have loop (i) : ∃ p : πpath F.o F.o, F.hol p = model.L i := by
    obtain ⟨γ, hγ⟩ := mid_loop _ poles_ok _ hmid i
    obtain ⟨p, rfl⟩ := (PathBasis.viaHomeo (poleEquiv poles inc) F.o F.o).surjective γ
    exact ⟨p, Subtype.ext ((poleHolonomy_map poles p .top).symm.trans hγ)⟩
  choose ell hell using loop
  have hA : model.A.val = associator := B_A
  refine F.actor model rfl (hA.symm ▸ associator_kz) (hA.symm ▸ real) ell hell ?_ T
    (primed_cover (Cover.unit line) F.frame)
  intro i j
  change regularHolonomy (poleDlog poles) .top (b.gen F.o i) [j] = _
  rw [regularHolonomy_apply _ _ (by trivial)]
  simp only [@eq_comm _ i j]
  exact hb F.o j i

end Middle
end Arithmetic

open Curves

public theorem ActorAssembly.assemblyStep
    [CurveTopo] [Curves.Perfect] [FreeLine] [ProGalois]
    [Drive.Closure] (h : CoverReadyQual)
    (d : LoopD.DQual) :
    ActorAssembly := by
  let : CoverReady False := h
  exact Arithmetic.Middle.build d

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
