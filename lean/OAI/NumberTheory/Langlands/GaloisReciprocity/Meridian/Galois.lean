module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian.Dial.Motion
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ForwardMeridian
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-!
# Gaussian meridian Galois characters

Integral model over ℤ₅ from the algebraic Hecke character avatar theorem,
matching *all* the motion stabilizers of nonnegative time away from 5.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian

open ArithmeticGeometry.Langlands Langlands

open _root_.NumberField Langlands.LocalWeil _root_.Topology
open scoped ComplexConjugate

variable [PeriodRings]

/-- Part of the avatar theorem used here. -/
class HasAvatar : Prop where
  avatar {F : Type} [Field F] [NumberField F] (χ : AlgHeckeChar F (QpBar 5))
    (h : ∀ τ, 0 ≤ χ.label τ) :
    ∃ b : AbsGal F →ₜ* QpBar 5, (FRep.line b.toMonoidHom).Geometric ∧
      (FRep.line b.toMonoidHom).Effective ∧
      ∀ (v : FinPlace F), v.p.val ≠ 5 →
        ∀ l : ClosureHom F v.Comp, l.base = algebraMap F v.Comp → ∀ w,
          b (l.galMap (toGalois _ w)) =
            χ.φ (Idele.single v.toPlace (classGeom _ w))

variable {F : Type} [Field F] [NumberField F]

omit [PeriodRings] in
lemma class_norm [LocalReciprocity] {v : FinPlace F} (w : LocalWeil v.Comp)
    (hw : 0 ≤ (ntime _ w).toAdd) :
    1 ≤ ‖(classGeom _ w).val‖ := by
  have h := Real.one_le_exp hw
  rw [← LocalReciprocity.modulus_classGeom,coe_modulus] at h
  exact le_of_not_gt fun h' => (pow_lt_one₀ (norm_nonneg _) h' (absDegree_pos _).ne').not_ge h


omit [PeriodRings] in
lemma by_dens [PNT.FrobeniusDensity] (c : AbsGal F →ₜ* QpBar 5)
    {s : Set (QpBar 5)} (hs : IsClosed s)
    (h : ∀ (v : FinPlace F), v.p.val ≠ 5 → ∀ w, 0 ≤ (ntime _ w).toAdd →
      c (v.loc.galMap (toGalois _ w)) ∈ s)
    (g) : c g ∈ s := by
  have t : {v : FinPlace F | v.p.val ≠ 5} ∈ degreeOne F := by
    apply degreeOne_le_cofinite
    apply (FinPlace.finite_over F ⟨5,Fact.out⟩).subset
    exact fun v hv => Subtype.ext (not_not.mp hv)
  apply closure_minimal _ (hs.preimage (show Continuous c from c.continuous)) (PNT.FrobeniusDensity.dense_arithmetic t g)
  rintro _ ⟨v,hv,a,rfl⟩
  obtain ⟨w,e,hw⟩ := exists_lift_na (AbsGal.aFrob v.Comp) 1 (by simp)
  rw [← e, Set.mem_preimage, map_mul, map_mul, mul_comm (c a),mul_assoc,
    ←map_mul,mul_inv_cancel,map_one,mul_one]
  apply h v hv
  rw [ntime_apply_na,hw, Int.cast_one,one_mul]
  exact Real.log_nonneg (by exact_mod_cast (one_lt_resCard _).le)

def inc : ℤ_[5] →+* QpBar 5 := (algebraMap ℚ_[5] _).comp (algebraMap _ ℚ_[5])

omit [PeriodRings] in
lemma emb_inc : IsClosedEmbedding inc :=
  (show Isometry inc from ((isometry_algebraMap ℚ_[5] (QpBar 5)).comp isometry_subtype_coe)).isClosedEmbedding


omit [PeriodRings] [NumberField F] in
lemma lift_inc (c : AbsGal F →ₜ* QpBar 5) (h : ∀ g, c g ∈ Set.range inc) :
    ∃ b : AbsGal F →ₜ* ℤ_[5]ˣ, ∀ g, inc (b g) = c g := by
  choose f hf using h
  let b : AbsGal F →* ℤ_[5] :=
    { toFun := f
      map_one' := emb_inc.injective (by rw [hf,map_one,map_one])
      map_mul' x y := emb_inc.injective (by rw [hf,map_mul,map_mul,hf,hf]) }
  have hf' : Continuous f := emb_inc.continuous_iff.mpr (by
    rw [show inc ∘ f = c from funext hf]
    exact c.continuous)
  refine ⟨⟨b.toHomUnits, Units.continuous_iff.mpr ⟨hf',?_⟩⟩,hf⟩
  exact hf'.comp continuous_inv

def exChar (b : AbsGal F →ₜ* ℤ_[5]ˣ) : AbsGal F →* QpBar 5 :=
  inc.toMonoidHom.comp ((Units.coeHom _).comp b.toMonoidHom)


/-- A 5-adic badge for the angle amplitude. -/
structure Badge (D : District F) (P : Pin F) (u : InfinitePlace F)
    (δ : ℂ →+* ℂ) (a b : ℕ) where
  β : AbsGal F →ₜ* ℤ_[5]ˣ
  geometric : (FRep.line (exChar β)).Geometric
  effective : (FRep.line (exChar β)).Effective
  zero : a = 0 → b = 0 → β = 1
  spec (v : FinPlace F) (hv : v.p.val ≠ 5)
    (l : ClosureHom F v.Comp) (hl : l.base = algebraMap F v.Comp)
    (w : LocalWeil v.Comp) (hw : 0 ≤ (ntime _ w).toAdd) :
    let z := δ (P.coord u (IdeleClass.single v.toPlace (classGeom _ w)))
    ∃ m : GaussianInt, (m : ℂ) = z ^ a * conj z ^ b ∧
      D.evaluate (δ.comp u.oriented) m = β (l.galMap (toGalois _ w))

theorem badge [HasAvatar] [PNT.FrobeniusDensity] [LocalReciprocity]
    (D : District F) (P : Pin F) (u : InfinitePlace F) (δ : ℂ →+* ℂ) (a b : ℕ) :
    Nonempty (Badge D P u δ a b) := by
  let i := algebraMap ℚ_[5] (QpBar 5)
  obtain ⟨c,g,e,h⟩ := HasAvatar.avatar (D.compare P i a b) (D.nonneg_compare P i a b)
  have cmp := D.compare_match P i u δ a b
  obtain ⟨β,hβ⟩ := lift_inc c (by
    apply by_dens c emb_inc.isClosed_range
    intro v hv w hw
    rw [h v hv _ v.toPlace.loc_base]
    obtain ⟨m,-,hm⟩ := cmp v _ (class_norm w hw)
    exact ⟨D.evaluate (δ.comp u.oriented) m,hm⟩)
  have ex : exChar β = c.toMonoidHom := MonoidHom.ext hβ
  rw [← ex] at g e
  refine ⟨⟨β,g,e,?_,?_⟩⟩
  · rintro rfl rfl
    ext x
    apply emb_inc.injective
    change inc (β x) = inc 1
    rw [hβ,map_one]
    refine by_dens c (s := {1}) isClosed_singleton ?_ x
    intro v hv w _
    rw [h v hv _ v.toPlace.loc_base, District.compare,Pin.φ_pair]
    simp
  · intro v hv l hl w hw
    obtain ⟨m,hm,he⟩ := cmp v _ (class_norm w hw)
    exact ⟨m,hm,emb_inc.injective (by rw [hβ,h v hv l hl]; exact he)⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]
  {e : ClosureHom ℚ F} {P : Pin F} {D : District F}
  {w : InfinitePlace ℚ} {X : Prolong K (.id ℚ) w}
  (s : Dial e P X) (B : ∀ d : ℕ, ∀ m : ℤ, Badge D P s.v s.δ (d + m).toNat (d - m).toNat)

omit [PeriodRings] in
lemma index_mask (e : ClosureHom ℚ F) (D : District F) :
    (fieldMask e).toSubgroup.index = 2 := by
  change e.range.index = _
  rw [e.index_range e.finite, Subsingleton.elim e.base (algebraMap ℚ F),
    RingHom.degree_algebraMap, D.quad.1]

def make : Meridian K where
  S := fieldMask e
  index := index_mask e D
  c := s.phase
  norm := s.phase_norm
  eva := D.evaluate (s.δ.comp s.v.oriented)
  b d m := (B d m).β.comp ((fieldMask.toAbs e) : _ →ₜ* _)
  zero := by rw [(B 0 0).zero rfl rfl]; rfl

lemma oriented : (make s B).Oriented (fun w => (X.locInf w).2.val) :=
  ⟨s.j_not_mem,s.arch_mem,s.arch_phase⟩

lemma valid [FullLocalBasic K] (hb : ∀ n, Nonempty ((make s B).Book n)) :
    (make s B).Valid := by
  refine ⟨hb,?_⟩
  intro x v hv h5 t ht
  change ∀ g : galMask K (fieldMask e), _
  intro g hg d m hm
  have hex : ∃ u : FinPlace F, x.place e = u ∧ u.p.val ≠ 5 := by
    have hu := (x.restrict_rational e).trans hv
    cases h : x.place e with
    | finite u =>
      rw [h] at hu
      refine ⟨u,rfl,?_⟩
      rwa [← u.p_restrict (algebraMap ℚ F), Place.finite.inj hu]
    | infinite u => rw [h] at hu; cases hu
  obtain ⟨u,hu,hu5⟩ := hex
  obtain ⟨Y,rfl⟩ := Prolong.exists_pt e _ x hu
  let y : ZF K e := (t,fieldMask.toKF K e g)
  obtain ⟨r,hr⟩ : y ∈ Set.range Y.locFin := by rw [Y.range_locFin]; exact hg
  have ht' : 0 ≤ (ntime _ (Y.proj r.1)).toAdd := by rw [← Y.time_locFin r,hr]; exact ht
  obtain ⟨a,ha,ea⟩ := (B d m).spec u hu5 Y.loc Y.loc_base _ ht'
  rw [← s.fin Y r,hr, s.radial_pow y g rfl d m hm] at ha
  rw [← Y.gal_locFin r,hr] at ea
  have ey : ZF.gal K e y = fieldMask.toAbs e (galMask.gal K _ g) :=
    fieldMask.gal_toKF K e g
  rw [ey] at ea
  exact ⟨a, ha, ea⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian
