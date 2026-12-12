module

public import OAI.NumberTheory.Transcendence.Curves.Patching
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalExists
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Finite
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.Curves.Paths.Spread

/-!
# Riemann existence on smooth affine curves

Over algebraically closed k with an embedding in ℂ. The input here is
Riemann existence on punctured lines. We descend from principal opens
finite étale over punctured lines. For essential surjectivity we form
the ring of global functions on the topological space with algebraic
charts, checking localization using full faithfulness.
-/

@[expose] public section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {s : k →+* ℂ}
  {L : Line k}

namespace FinEt

/-- Compose with a finite model over the line. -/
@[implicit_reducible] def asCover (D : Cover L) (B : FinEt k D) : Cover L :=
  letI := ((algebraMap D B).comp (algebraMap L.R D)).toAlgebra
  have : IsScalarTower L.R D B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := ((algebraMap L.R B).comp (algebraMap (Polynomial k) L.R)).toAlgebra
  { carrier := B
    towerPoly := IsScalarTower.of_algebraMap_eq fun _ => rfl
    tower := IsScalarTower.to₁₂₄ k L.R D B
    finite := .trans D _
    etale := .comp _ D _ }

def coverMap (D : Cover L) (B : FinEt k D) : D →ₐ[L.R] B.asCover D where
  __ := algebraMap D B
  commutes' _ := rfl

lemma z_proj (D : Cover L) (B : FinEt k D) (x : Sol s B) :
    D.z (B.proj s x) = (B.asCover D).z x :=
  Cover.z_pull (B.coverMap D) x

lemma unit_or {u v : A} (h : IsCoprime u v) (x : Sol s A) :
    IsUnit (x u) ∨ IsUnit (x v) := by
  obtain ⟨a, b, e⟩ := h
  have e' := congrArg x e
  simp only [isUnit_iff_ne_zero]
  by_contra! hh
  simp [hh.1, hh.2] at e'

variable [Cover.RET] [IsAlgClosed k]

lemma full_chart (D : Cover L) (B : FinEt k A)
    (f : A →+* D) (g : Sol s D → Sol s B) (gc : Continuous g)
    (gf : ∀ x a, g x (algebraMap A B a) = x (f a)) (b : B) :
    ∃ d, ∀ x, g x b = x d := by
  obtain ⟨E, ψ, h⟩ := B.baseChange k f
  let i (x : Sol s D) : Sol s E :=
    ⟨h.lift x.toRingHom (g x).toRingHom (gf x), fun r => by
      rw [IsScalarTower.algebraMap_apply k D E r, h.lift_algebraMap]
      exact x.commutes r⟩
  have ip x d : i x (algebraMap D E d) = x d := h.lift_algebraMap ..
  have ig x v : i x (ψ v) = g x v := h.lift_apply ..
  have ic : Continuous i := by
    rw [Sol.continuous_iff]
    intro e
    induction e using h.induction with
    | smul d v =>
      simp_rw [Algebra.smul_def, map_mul, ip, ig]
      exact (Sol.continuous_apply d).mul ((Sol.continuous_apply v).comp gc)
    | add _ _ h₁ h₂ => simp_rw [map_add]; exact h₁.add h₂
  have iz (x) : (E.asCover D).z (i x) = D.z x := by
    rw [← E.z_proj, show E.proj s (i x) = x from Sol.ext (ip x)]
  obtain ⟨t, ht⟩ := (Cover.RET.full (A := E.asCover D) (B := D) i ic iz).exists
  refine ⟨t (ψ b), fun x => ?_⟩
  rw [← ig, ← ht]
  rfl

/-- Lifting regular functions across a finite étale morphism. -/
lemma full_curve {D : Type} [CommRing D] [Algebra k D] [SmoothCurve k D] (B : FinEt k A)
    (f : A →+* D) (g : Sol s D → Sol s B) (gc : Continuous g)
    (gf : ∀ x a, g x (algebraMap A B a) = x (f a)) (b : B) :
    ∃ d, ∀ x, g x b = x d := by
  obtain ⟨T, -⟩ := Projection.Pair.exists_through (A := D) s ∅
  have h (P : Projection k D) : ∃ p, ∀ x : Sol s P.B, g (x.restrict D) b = x p :=
    B.full_chart P.B ((algebraMap D P.B).comp f) _
      (gc.comp (Sol.continuous_restrict D)) (fun x a => gf _ a) b
  obtain ⟨p, hp⟩ := h T.P
  obtain ⟨q, hq⟩ := h T.Q
  have e : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    apply ext_points s
    intro x
    rw [← Sol.restrict_apply, ← Sol.restrict_apply, ← hp, ← hq]
    congr 2
    ext a
    simp only [Sol.restrict_apply, ← IsScalarTower.algebraMap_apply]
  obtain ⟨d, rfl, rfl⟩ := T.glue_funcs e
  refine ⟨d, fun x => ?_⟩
  rcases unit_or T.coprime x with xp|xq
  · simpa using hp (Sol.liftAway _ _ x xp)
  · simpa using hq (Sol.liftAway _ _ x xq)

lemma full [SmoothCurve k A] (B D : FinEt k A)
    (g : Sol s D → Sol s B) (gc : Continuous g)
    (gf : ∀ x, B.proj s (g x) = D.proj s x) :
    ∃! f : B →ₐ[A] D, ∀ x b, g x b = x (f b) := by
  have h x a : g x (algebraMap A B a) = x (algebraMap A D a) := DFunLike.congr_fun (gf x) a
  choose f hf using B.full_curve _ g gc h
  exact ⟨{
    toFun := f
    map_zero' := ext_points s fun x => by rw [← hf, map_zero, map_zero]
    map_one' := ext_points s fun x => by rw [← hf, map_one, map_one]
    map_add' u v := ext_points s fun x => by rw [← hf, map_add, map_add, hf, hf]
    map_mul' u v := ext_points s fun x => by rw [← hf, map_mul, map_mul, hf, hf]
    commutes' a := ext_points s fun x => by rw [← hf, h]
  }, fun x b => hf b x,
    fun _ hi => AlgHom.ext fun b => ext_points s fun x => (hi x b).symm.trans (hf b x)⟩

end FinEt

variable {Y : Type} [TopologicalSpace Y]

namespace FinEt

@[implicit_reducible] def ofCover {B D : Cover L} (f : B →ₐ[L.R] D) : FinEt k B :=
  letI := f.toAlgebra
  have : IsScalarTower L.R B D := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  { carrier := D
    tower := IsScalarTower.to₁₃₄ k L.R B D
    etale := .of_restrictScalars L.R _ _
    finite := .of_restrictScalars_finite L.R _ _ }

lemma realize_over [Cover.RET] [IsAlgClosed k] {B : Cover L}
    {p : Y → Sol s B} (hp : FinCovering p) :
    ∃ (E : FinEt k B) (e : Sol s E ≃ₜ Y), ∀ x, p (e x) = E.proj s x := by
  have hb : FinCovering (B.proj s) := ⟨B.isCoveringMap s, B.finite_fiber_proj s⟩
  obtain ⟨D, d, hd⟩ := Cover.RET.ess_surj L s _
    (hb.comp hp).covering (hb.comp hp).finite_fiber
  have hz x : B.z (p (d.symm x)) = D.z x := by
    have := hd (d.symm x)
    rw [d.apply_symm_apply] at this
    exact congrArg Subtype.val this.symm
  obtain ⟨f, hf⟩ := (Cover.RET.full (A := B) (B := D) (p ∘ d.symm)
    (hp.covering.continuous.comp d.symm.continuous) hz).exists
  exact ⟨ofCover f, d.symm, congrFun hf.symm⟩

end FinEt

lemma FinCovering.homeo_comp {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {p : Y → X} (hp : FinCovering p) (e : X ≃ₜ Z) : FinCovering (e ∘ p) where
  covering := hp.covering.homeomorph_comp e
  finite_fiber z := (hp.finite_fiber (e.symm z)).subset (fun _ h =>
    e.injective ((show _ = z from h).trans (e.apply_symm_apply z).symm))

namespace Riemann

def locus (p : Y → Sol s A) (a : A) := {y | p y a ≠ 0}

/-- Algebraization on a principal open. -/
structure Chart (p : Y → Sol s A) where
  P : Projection k A
  E : FinEt k P.B
  e : Sol s E ≃ₜ locus p P.s
  comm (x : Sol s E) : p (e x) = (E.proj s x).restrict A

variable {p : Y → Sol s A}

lemma exists_chart [Cover.RET] [IsAlgClosed k] (hp : FinCovering p) (P : Projection k A) :
    ∃ C : Chart p, C.P = P := by
  obtain ⟨E, e, h⟩ := FinEt.realize_over ((hp.restrictPreimage _).homeo_comp
    (Sol.awayHomeo P.B P.s (ι := s)).symm)
  exact ⟨⟨P, E, e, fun x => by rw [← h x]; exact (Sol.restrict_awayHomeo_symm (ι:=s) P.B P.s
    ⟨p (e x), (e x).property⟩).symm⟩, rfl⟩

namespace Chart

variable (C D : Chart p)

abbrev pullA : A →+* C.E :=
  (algebraMap C.P.B C.E).comp (algebraMap A C.P.B)

lemma comm_apply (x : Sol s C.E) (a) :
    p (C.e x) a = x (C.pullA a) :=
  DFunLike.congr_fun (C.comm x) a

lemma pullA_unit : IsUnit (C.pullA C.P.s) :=
  (IsLocalization.Away.algebraMap_isUnit C.P.s : IsUnit (algebraMap A C.P.B C.P.s)).map (algebraMap C.P.B C.E)

section

variable [Cover.RET] [IsAlgClosed k]

lemma plot {R : Type} [CommRing R] [Algebra k R] [SmoothCurve k R]
    (f : A →+* R) (fu : IsUnit (f C.P.s))
    (g : Sol s R → locus p C.P.s) (gc : Continuous g)
    (gf : ∀ x a, p (g x) a = x (f a)) (b : C.E) :
    ∃ r, ∀ x, C.e.symm (g x) b = x r := by
  refine C.E.full_curve (IsLocalization.Away.lift C.P.s fu) (C.e.symm ∘ g)
    (C.e.symm.continuous.comp gc) ?_ b
  intro x
  suffices h : (C.e.symm (g x)).toRingHom.comp (algebraMap C.P.B C.E) =
      x.toRingHom.comp (IsLocalization.Away.lift C.P.s fu) from DFunLike.congr_fun h
  apply IsLocalization.ringHom_ext (Submonoid.powers C.P.s)
  ext a
  change (C.e.symm (g x)) (C.pullA a) = x (IsLocalization.Away.lift C.P.s fu (algebraMap A C.P.B a))
  rw [← comm_apply, Homeomorph.apply_symm_apply, gf, IsLocalization.Away.lift_eq]

lemma extend_pow (b : C.E) (u : Y → ℂ) (hu : ∀ x, u (C.e x) = x b) :
    ∃ (n : ℕ) (c : D.E),
      ∀ x, u (D.e x) * p (D.e x) C.P.s ^ n = x c := by
  let r := D.pullA C.P.s
  let R := Localization.Away r
  have : Algebra.Etale D.E R := .of_isLocalizationAway r
  have : SmoothCurve k R := .of_etale k D.E _
  have unit : IsUnit (algebraMap D.E R r) := IsLocalization.Away.algebraMap_isUnit r
  let g (x : Sol s R) : locus p C.P.s :=
    ⟨D.e (x.restrict D.E), by
      change p _ _ ≠ 0
      rw [D.comm_apply]
      exact (unit.map x).ne_zero⟩
  obtain ⟨z, hz⟩ := C.plot ((algebraMap D.E R).comp D.pullA) unit g
    (((continuous_subtype_val.comp D.e.continuous).comp (Sol.continuous_restrict _)).subtype_mk _)
    (fun x a => D.comm_apply _ _) b
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj r z
  refine ⟨n+1, c*r, fun x => ?_⟩
  rw [D.comm_apply, map_mul, pow_succ, ← mul_assoc]
  change _ * x r = _
  by_cases hx : x r = 0
  · rw [hx, mul_zero, mul_zero]
  obtain ⟨x, rfl⟩ : ∃ x' : Sol s R, x'.restrict D.E = x :=
    ⟨_, Sol.restrict_liftAway _ _ _ (isUnit_iff_ne_zero.mpr hx)⟩
  have e := hu (C.e.symm (g x))
  rw [Homeomorph.apply_symm_apply, hz] at e
  change u (g x) * _ * _ = _
  rw [e, Sol.restrict_apply, Sol.restrict_apply,
    ← map_pow, ← map_mul, hc]

end

omit [TopologicalSpace Y] in
def base (p : Y → Sol s A) : A →+* (Y → ℂ) :=
  RingHom.pi (fun y => (p y).toRingHom)

def reg : Subring (Y → ℂ) where
  carrier := {u | ∃ b, ∀ x, u (C.e x) = x b}
  zero_mem' := ⟨0, fun x => (map_zero x).symm⟩
  one_mem' := ⟨1, fun x => (map_one x).symm⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, fun x => by rw [Pi.add_apply, h, h', map_add]⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨-a, fun x => by rw [Pi.neg_apply, h, map_neg]⟩
  mul_mem' := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a * b, fun x => by rw [Pi.mul_apply, h, h', map_mul]⟩

lemma base_mem (a) : base p a ∈ C.reg :=
  ⟨C.pullA a, fun x => C.comm_apply x a⟩

variable {R : Type} [CommRing R] [Algebra A R] [Algebra k R]

/-- A global algebra of functions and its evaluation. -/
structure Model (q : Y → Sol s R) : Prop where
  comm (y a) : q y (algebraMap A R a) = p y a
  sep {r r'} : (∀ y, q y r = q y r') → r = r'
  funs : range (fun r y => q y r) = ((C.reg ⊓ D.reg : Subring (Y → ℂ)) : Set (Y → ℂ))

lemma exists_model :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra k R)
      (_ : IsScalarTower k A R) (q : Y → Sol s R), C.Model D q := by
  let R := C.reg ⊓ D.reg
  have h (a) : base p a ∈ R := ⟨C.base_mem a, D.base_mem a⟩
  let := ((base p).codRestrict R h).toAlgebra
  let := ((algebraMap A R).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q (y : Y) : Sol s R :=
    ⟨(Pi.evalRingHom _ y).comp R.subtype, fun k => (p y).commutes k⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, this, q,
    fun _ _ => rfl, fun h => Subtype.ext (funext h), ?_⟩
  exact Subtype.range_val

variable {q : Y → Sol s R}

lemma Model.symm (m : C.Model D q) : D.Model C q :=
  ⟨m.comm, m.sep, by rw [m.funs, inf_comm]⟩

/-- Restriction to the chart. -/
lemma Model.res_exists [Cover.RET] [IsAlgClosed k] (m : C.Model D q) :
    ∃ (_ : Algebra R C.E) (_ : IsScalarTower k R C.E),
      (∀ x, q (C.e x) = x.restrict R) ∧
      (∀ a, algebraMap R C.E (algebraMap A R a) = C.pullA a) ∧
      IsLocalization.Away (algebraMap A R C.P.s) C.E := by
  have reg r : ∃ b, ∀ x, q (C.e x) r = x b :=
    (m.funs.le (mem_range_self r)).1
  choose f hf using reg
  let F : R →ₐ[k] C.E :=
    { toFun := f
      map_zero' := ext_points s fun x => by rw [← hf, map_zero, map_zero]
      map_one' := ext_points s fun x => by rw [← hf, map_one, map_one]
      map_add' a b := ext_points s fun x => by rw [← hf, map_add, map_add, hf, hf]
      map_mul' a b := ext_points s fun x => by rw [← hf, map_mul, map_mul, hf, hf]
      commutes' a := ext_points s fun x => by rw [← hf, Sol.commutes, Sol.commutes] }
  let := F.toAlgebra
  have : IsScalarTower k R C.E :=
    IsScalarTower.of_algebraMap_eq fun a => (F.commutes a).symm
  have hf : ∀ r x, q (C.e x) r = x (algebraMap R C.E r) := hf
  have e (a) : algebraMap R C.E (algebraMap A R a) = C.pullA a :=
    ext_points s fun x => by rw [← hf, m.comm, C.comm_apply]
  refine ⟨inferInstance, this, fun x => Sol.ext fun a => hf a x, e,
    .mk _ (by rw [e]; exact C.pullA_unit) ?_ ?_⟩
  · intro b
    classical
    let u (y : Y) := if h : y ∈ locus p C.P.s then C.e.symm ⟨y, h⟩ b else 0
    have hu (x) : u (C.e x) = x b := by simp [u]
    obtain ⟨n, c, hc⟩ := C.extend_pow D b u hu
    let v (y) := u y * p y C.P.s ^ n
    have hv x : v (C.e x) = x (b * C.pullA C.P.s ^ n) := by
      rw [map_mul, map_pow, ← C.comm_apply, ← hu]
    obtain ⟨r, hr⟩ := m.funs.ge (show v ∈ (C.reg ⊓ D.reg) from ⟨⟨_, hv⟩, c, hc⟩)
    rw [e]
    exact ⟨n, r, ext_points s fun x => by rw [← hv, ← hf, ← hr]⟩
  · intro r r' h
    refine ⟨1, m.sep fun y => ?_⟩
    rw [pow_one, map_mul, map_mul, m.comm]
    by_cases hy : p y C.P.s = 0
    · rw [hy, zero_mul, zero_mul]
    obtain ⟨x, hx⟩ := C.e.surjective ⟨y, hy⟩
    rw [← show (C.e x).val = y from congrArg Subtype.val hx, hf, hf, h]

variable {C D}

lemma Model.finite_etale [Cover.RET] [IsAlgClosed k]
    (m : C.Model D q) (h : IsCoprime C.P.s D.P.s) :
    Module.Finite A R ∧ Algebra.Etale A R := by
  rw [← RingHom.finite_algebraMap, ← RingHom.etale_algebraMap]
  refine (RingHom.finite_ofLocalizationSpan.and RingHom.Etale.ofLocalizationSpan).ofIsLocalization
    (RingHom.finite_respectsIso.and RingHom.Etale.respectsIso)
    _ {C.P.s, D.P.s} ((Ideal.eq_top_iff_one _).mpr (Ideal.mem_span_pair.mpr h)) ?_
  rintro ⟨a, ha⟩
  obtain ⟨B, B', mb, rfl⟩ : ∃ B B' : Chart p, B.Model B' q ∧ a = B.P.s :=
    ha.elim (fun e => ⟨_, _, m, e⟩) (fun e => ⟨_, _, m.symm, e⟩)
  obtain ⟨_, _, -, e, hloc⟩ := Model.res_exists _ _ mb
  exact ⟨B.P.B, B.E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hloc, algebraMap _ _, (RingHom.ext e).symm,
    RingHom.finite_algebraMap.mpr inferInstance, RingHom.etale_algebraMap.mpr inferInstance⟩

variable [IsScalarTower k A R] [Cover.RET] [IsAlgClosed k]

lemma Model.pt (m : C.Model D q) (h : IsCoprime C.P.s D.P.s) (hp : Continuous p)
    (x : Sol s R) :
    ∃ y, q y = x ∧ ContinuousAt q y ∧ ∀ z, q z = x → z = y := by
  obtain ⟨B, B', mb, u⟩ : ∃ B B' : Chart p, B.Model B' q ∧
      IsUnit (x (algebraMap A R B.P.s)) :=
    (FinEt.unit_or h (x.restrict A)).elim (fun e => ⟨_, _, m, e⟩) (fun e => ⟨_, _, m.symm, e⟩)
  obtain ⟨_, _, e, -, _⟩ := Model.res_exists _ _ mb
  obtain ⟨x, rfl⟩ : ∃ w : Sol s B.E, w.restrict R = x :=
    ⟨_, Sol.restrict_liftAway _ _ _ u⟩
  refine ⟨B.e x, e x, ?_, fun z hz => ?_⟩
  · have o : IsOpen (locus p B.P.s) := (Sol.isOpen_away B.P.s).preimage hp
    apply (o.isOpenEmbedding_subtypeVal.comp B.e.isOpenEmbedding).continuousAt_iff.mp
    rw [show q ∘ (Subtype.val ∘ B.e) = Sol.restrict R from funext e]
    exact (Sol.continuous_restrict R).continuousAt
  · have uz : p z B.P.s ≠ 0 := by rw [← mb.comm, hz]; exact u.ne_zero
    obtain ⟨w, hw⟩ := B.e.surjective ⟨z, uz⟩
    obtain rfl := congrArg Subtype.val hw
    rw [e] at hz
    rw [Sol.restrict_injective (Submonoid.powers (algebraMap A R B.P.s)) hz]

end Chart
end Riemann

open Riemann

lemma FinEt.realize [Cover.RET] [IsAlgClosed k] [SmoothCurve k A]
    {p : Y → Sol s A} (hp : FinCovering p) :
    ∃ (B : FinEt k A) (e : Y ≃ₜ Sol s B), ∀ y, B.proj s (e y) = p y := by
  obtain ⟨T, -⟩ := Projection.Pair.exists_through (A := A) s ∅
  obtain ⟨C, hC⟩ := exists_chart hp T.P
  obtain ⟨D, hD⟩ := exists_chart hp T.Q
  have h : IsCoprime C.P.s D.P.s := by rw [hC, hD]; exact T.coprime
  obtain ⟨R, _, _, _, _, q, m⟩ := C.exists_model D
  obtain ⟨_, _⟩ := m.finite_etale h
  let B : FinEt k A := ⟨R⟩
  have comm y : B.proj s (q y) = p y := Sol.ext (m.comm y)
  choose r hr hc hu using m.pt h hp.covering.continuous
  have cont : Continuous q :=
    continuous_iff_continuousAt.mpr fun y => hu _ y rfl ▸ hc (q y)
  have fq : FinCovering q :=
    (B.proj_finCovering s).of_comp cont (by rwa [show B.proj s ∘ q = p from funext comm])
  let e : Y ≃ Sol s B := ⟨q, r, fun y => (hu _ y rfl).symm, hr⟩
  exact ⟨B, e.toHomeomorphOfContinuousOpen cont fq.covering.isOpenMap, comm⟩

variable [Cover.RET] [CurveTopo] [SmoothCurve k A]

open Analytic in
lemma FinEt.realize_action [IsAlgClosed k]
    {F : Sol s A → Type} [∀ x, Finite (F x)] (T : PathAction F) :
    ∃ B : FinEt k A, Nonempty (T.Iso (B.action s)) := by
  have : CManifold (Sol s A) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨e, he⟩ := CurveTopo.chart x
    exact ⟨_, (e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have := CManifold.slc (Sol s A)
  obtain ⟨E, _, p, hp, ⟨i⟩⟩ := T.exists_finCovering
  obtain ⟨B, e, h⟩ := FinEt.realize hp
  exact ⟨B, ⟨(i.trans (Covering.isoFiberOver _ _ e h)).trans (B.fiberIso s)⟩⟩

lemma ProPath.detect_algClosed [IsAlgClosed k] {x y : Sol s A} {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) : p = q := by
  apply ProPath.ext
  intro D _ T d
  obtain ⟨B, ⟨i⟩⟩ := FinEt.realize_action T
  apply (i.e y).injective
  rw [← i.proAct, ← i.proAct]
  exact h B _

omit [Cover.RET] [CurveTopo] in
lemma ProPath.map_surj_homeo {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y) (x y : X) :
    Surjective (ProPath.map (x:=x) (y:=y) (⟨e, e.continuous⟩ : C(X, Y))) := by
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  intro p
  refine ⟨(p.map g).cast (e.left_inv x).symm (e.left_inv y).symm, ?_⟩
  erw [map_cast, map_leftInverse, cast_cast, cast_rfl]
  exact e.right_inv

open scoped TensorProduct in
lemma ProPath.detect {x y : Sol s A} {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) : p = q := by
  let := s.toAlgebra
  have := s.charZero
  let K := algebraicClosure k ℂ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let e : Sol (algebraMap K ℂ) (K ⊗[k] A) ≃ₜ Sol s A := Sol.tensorHomeomorph
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨p, rfl⟩ := map_surj_homeo e x y p
  obtain ⟨q, rfl⟩ := map_surj_homeo e x y q
  congr 1
  exact detect_algClosed (FinEt.cofinal_tr (IsChange.tensor k K A)
    ⟨e, e.continuous⟩ (fun _ _ => rfl) h)

theorem ProGalois.assemblyStep [CurveComponents] : ProGalois where
  exists_unique hx hy p := by
    obtain ⟨q, hq⟩ := ProPath.exists_galRel hx hy p
    refine ⟨q, hq, ?_⟩
    intro r hr
    apply ProPath.detect
    intro B u
    obtain ⟨u, rfl⟩ := (Sol.conj _ hx).surjective u
    exact (ProPath.GalRel.tr_conj hr B u).trans (hq.tr_conj B u).symm

end OAI.NumberTheory.Transcendence.Curves
