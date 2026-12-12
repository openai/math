module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FramedSystemOperations
import OAI.NumberTheory.Transcendence.PeriodSystems.ProbeCoordinates
import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# Gluing frames on principal open covers

Regular functions, matrix entries and invertible frame changes glue on an
affine probe from compatible evaluations on a principal open cover. Adding all
frames that belong locally to a valid atlas preserves validity.
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodSystems

open Groups Matrix

variable {W : MarkedBase} {K L : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
  {P : AffineProbe W K} {Q : AffineProbe W L}

namespace AffineProbe

lemma Hom.map_liftAway (g : P.Hom Q) {a : Q.A} (h : IsUnit (g.r a)) (v : P.LiftedPoint) :
    (Q.awayMap a).map ((g.liftAway h).map v) = g.map v := by
  refine Q.liftedPoint_ext (AlgHom.ext fun b => ?_) rfl
  rw [eval_map, eval_map, g.liftAway_r, g.eval_map]

variable (P)

lemma span_eq_top_iff_exists_eval_ne_zero (s : Set P.A) :
    Ideal.span s = ⊤ ↔ ∀ v : P.LiftedPoint, ∃ a ∈ s, P.eval v a ≠ 0 := by
  constructor
  · intro h v
    by_contra! k
    exact RingHom.ker_ne_top (P.eval v)
      (top_unique (h ▸ Ideal.span_le.mpr k))
  intro h
  by_contra bad
  obtain ⟨m, hm, l⟩ := Ideal.exists_le_maximal _ bad
  obtain ⟨f, rfl⟩ := exists_algHom_ker K ℂ hm
  obtain ⟨v, rfl⟩ := P.surjective_eval f
  obtain ⟨a, ha, hn⟩ := h v
  exact hn (l (Ideal.subset_span ha))

lemma away_eval_ext {a : P.A} {f g : (P.away a).A →ₐ[K] ℂ}
    (h : ∀ b, f ((P.awayMap a).r b) = g ((P.awayMap a).r b)) : f = g := by
  suffices f.toRingHom = g.toRingHom from AlgHom.ext fun a =>
    show f.toRingHom a = _ from DFunLike.congr_fun this a
  exact IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext h)

/-! ### Gluing -/

lemma exists_eval_eq_of_away {s : Set P.A} (hs : Ideal.span s = ⊤) (f : P.LiftedPoint → ℂ)
    (h : ∀ a ∈ s, ∃ b, ∀ v, f ((P.awayMap a).map v) = (P.away a).eval v b) :
    ∃ b, ∀ v, f v = P.eval v b := by
  let : Algebra P.A (P.LiftedPoint → ℂ) := (RingHom.pi fun v => (P.eval v).toRingHom).toAlgebra
  suffices f ∈ LinearMap.range (Algebra.linearMap P.A (P.LiftedPoint → ℂ)) by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, congrFun hb.symm⟩
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hs
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := h a ha
  obtain ⟨m, c, hc⟩ := IsLocalization.Away.surj a b
  refine ⟨m+1, a * c, ?_⟩
  funext v
  change P.eval v _ = P.eval v (a ^ (m+1)) * f v
  rw [map_mul, map_pow, pow_succ', mul_assoc]
  by_cases hz : P.eval v a = 0
  · rw [hz, zero_mul, zero_mul]
  congr 1
  obtain ⟨u, rfl⟩ := (P.mem_range_away a _).mpr hz
  rw [hb, (P.awayMap a).eval_map, (P.awayMap a).eval_map, mul_comm, ← map_pow, ← map_mul]
  exact congrArg _ hc.symm

lemma matrix_ext {m p : Type} {b c : Matrix m p P.A}
    (h : ∀ v, b.map (P.eval v) = c.map (P.eval v)) : b = c := by
  ext i j
  exact P.eq_of_eval_eq fun v => congrFun (congrFun (h v) i) j

lemma exists_matrix_eval_eq_of_away {m p : Type} {s : Set P.A} (hs : Ideal.span s = ⊤)
    (f : P.LiftedPoint → Matrix m p ℂ)
    (h : ∀ a ∈ s, ∃ b : Matrix m p (P.away a).A,
      ∀ v, f ((P.awayMap a).map v) = b.map ((P.away a).eval v)) :
    ∃ b : Matrix m p P.A, ∀ v, f v = b.map (P.eval v) := by
  have coord (i j) : ∃ b, ∀ v, f v i j = P.eval v b := by
    apply P.exists_eval_eq_of_away hs
    intro a ha
    obtain ⟨d, hd⟩ := h a ha
    exact ⟨d i j, fun v => congrFun (congrFun (hd v) i) j⟩
  choose d hd using coord
  exact ⟨Matrix.of d, fun v => Matrix.ext fun i j => hd i j v⟩

abbrev evalGL (v : P.LiftedPoint) : GL n P.A →* GL n ℂ :=
  GeneralLinearGroup.map (P.eval v).toRingHom

lemma evalGL_ext {b c : GL n P.A} (h : ∀ v, P.evalGL v b = P.evalGL v c) : b = c :=
  Units.ext (P.matrix_ext (fun v => congrArg Units.val (h v)))

lemma exists_gl_eval_eq_of_away {s : Set P.A} (hs : Ideal.span s = ⊤) (f : P.LiftedPoint → GL n ℂ)
    (h : ∀ a ∈ s, ∃ b, ∀ v, f ((P.awayMap a).map v) = (P.away a).evalGL v b) :
    ∃ b, ∀ v, f v = P.evalGL v b := by
  obtain ⟨b, hb⟩ := P.exists_matrix_eval_eq_of_away hs (fun v => (f v).val) (by
    intro a ha
    obtain ⟨d, hd⟩ := h a ha
    exact ⟨d.val, fun v => congrArg Units.val (hd v)⟩)
  obtain ⟨c, hc⟩ := P.exists_matrix_eval_eq_of_away hs (fun v => (f v)⁻¹.val) (by
    intro a ha
    obtain ⟨d, hd⟩ := h a ha
    refine ⟨d⁻¹.val, fun v => ?_⟩
    rw [hd v, ← map_inv]
    rfl)
  have e : b * c = 1 := P.matrix_ext fun v => by
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), ← hb, ← hc, Units.mul_inv]
  have e' : c * b = 1 := P.matrix_ext fun v => by
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), ← hc, ← hb, Units.inv_mul]
  exact ⟨⟨b,c,e,e'⟩, fun v => Units.ext (hb v)⟩

namespace Frame.Changes
variable {P} {X Y Z : P.Frame n} {d e : GL n P.A}

theorem refl (X : P.Frame n) : X.Changes X 1 := fun v => by rw [map_one, one_mul]

theorem unique (h : X.Changes Y d) (k : X.Changes Y e) : d = e :=
  P.evalGL_ext fun v => mul_right_cancel ((h v).symm.trans (k v))

theorem symm (h : X.Changes Y d) : Y.Changes X d⁻¹ :=
  fun v => by rw [map_inv, h v, inv_mul_cancel_left]

theorem trans (h : X.Changes Y d) (k : Y.Changes Z e) : X.Changes Z (e * d) :=
  fun v => by rw [map_mul, k v, h v, mul_assoc]

theorem via (h : X.Changes Y d) (g : Q.Hom P) :
    Changes (X ∘ g.map) (Y ∘ g.map) (GeneralLinearGroup.map g.r d) :=
  fun v => h (g.map v)

theorem glue {s : Set P.A} (hs : Ideal.span s = ⊤)
    (h : ∀ a ∈ s, ∃ d, (X.away a).Changes (Y.away a) d) :
    ∃ d, X.Changes Y d := by
  obtain ⟨d, hd⟩ := P.exists_gl_eval_eq_of_away hs (fun v => (Y v).P * (X v).P⁻¹) (by
    intro a ha
    obtain ⟨e, he⟩ := h a ha
    exact ⟨e, fun v => mul_inv_eq_iff_eq_mul.mpr (he v)⟩)
  exact ⟨d, fun v => mul_inv_eq_iff_eq_mul.mp (hd v)⟩

end Frame.Changes
end AffineProbe

/-! ### Zariski closure of an atlas -/

namespace FramedPeriodSystem

/-- Adjoin every frame covered by principal opens of the given atlas. -/
@[expose] def zariskiClosure (F : FramedPeriodSystem W n) : FramedPeriodSystem W n where
  toMarkedBettiData := F.toMarkedBettiData
  IsFrame X := Ideal.span {a | F.IsFrame (X.away a)} = ⊤

variable {F : FramedPeriodSystem W n}

theorem Valid.isFrame_zariskiClosure (f : F.Valid) {X : P.Frame n} (h : F.IsFrame X) : F.zariskiClosure.IsFrame X :=
  (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (f.via _ h))

theorem Valid.localize (f : F.Valid) (g : P.Hom Q) {X : Q.Frame n} {a : Q.A}
    (h : F.IsFrame (X.away a)) (ha : IsUnit (g.r a)) : F.IsFrame (X ∘ g.map) :=
  (show X.away a ∘ (g.liftAway ha).map = X ∘ g.map from
    funext fun v => congrArg X (g.map_liftAway ha v)) ▸ f.via (g.liftAway ha) h

theorem Valid.dvd (f : F.Valid) {X : P.Frame n} {a b : P.A}
    (h : F.IsFrame (X.away a)) (hab : a ∣ b) : F.IsFrame (X.away b) :=
  f.localize (P.awayMap b) h (isUnit_of_dvd_unit (map_dvd _ hab) (P.away_unit b))

theorem Valid.zariskiClosure (f : F.Valid) : F.zariskiClosure.Valid where
  valid := f.valid
  cover P := span_eq_top_of_subset (f.cover P) (by rintro _ ⟨_, x⟩; exact ⟨_, f.isFrame_zariskiClosure x⟩)
  via := by
    intro _ _ P Q g X h
    apply (P.span_eq_top_iff_exists_eval_ne_zero _).mpr
    intro v
    obtain ⟨a, ha, hv⟩ := (Q.span_eq_top_iff_exists_eval_ne_zero _).mp h (g.map v)
    exact ⟨g.r a, f.localize ((P.awayMap _).trans g) ha (P.away_unit _), hv⟩
  transition := by
    intro _ P X Y x y
    apply AffineProbe.Frame.Changes.glue
      (s := {a | F.IsFrame (X.away a) ∧ F.IsFrame (Y.away a)})
    · apply span_eq_top_of_mul x y
      intro a ha b hb
      exact ⟨f.dvd ha (dvd_mul_right a b), f.dvd hb (dvd_mul_left b a)⟩
    · exact fun _ h => f.transition h.1 h.2
  read := by
    intro _ P X x
    constructor
    · intro v
      obtain ⟨a, ha, hv⟩ := (P.span_eq_top_iff_exists_eval_ne_zero _).mp x v
      obtain ⟨v, rfl⟩ := (P.mem_range_away a _).mpr hv
      exact (f.read ha).torus v
    · intro u v h
      obtain ⟨a, ha, hu⟩ := (P.span_eq_top_iff_exists_eval_ne_zero _).mp x u
      obtain ⟨v, rfl⟩ := (P.mem_range_away a _).mpr (h ▸ hu)
      obtain ⟨u, rfl⟩ := (P.mem_range_away a _).mpr hu
      exact (f.read ha).shift u v (P.away_eval_ext (DFunLike.congr_fun h))

/-! ### Exhaustion test -/

/-- A frame has the prescribed torus and a transition matrix
from every frame in the atlas on every subprobe. -/
structure CompatibleFrame (F : FramedPeriodSystem W n) (X : P.Frame n) : Prop where
  torus (v) : (X v).T = F.torus (P.lift v)
  transition {k} {Q : AffineProbe W k} (g : Q.Hom P) {Y : Q.Frame n} :
    F.IsFrame Y → ∃ d, AffineProbe.Frame.Changes Y (X ∘ g.map) d

/-- Allows all de Rham frame changes. -/
@[expose] def Flexible (F : FramedPeriodSystem W n) : Prop :=
  ∀ {k} {Q : AffineProbe W k} {X Y : Q.Frame n}, F.IsFrame X →
    (∀ v, (Y v).T = (X v).T) → ∀ d, X.Changes Y d → F.IsFrame Y

theorem Valid.compatibleFrame (f : F.Valid) {X : P.Frame n} (x : F.IsFrame X) : F.CompatibleFrame X where
  torus := (f.read x).torus
  transition g _ y := f.transition y (f.via g x)

/-- If all frame changes are allowed, the pages of the Zariski closure
are exactly all the possible frames, characterized by the original atlas. -/
theorem Valid.isFrame_zariskiClosure_iff (f : F.Valid) (h : F.Flexible) (X : P.Frame n) :
    F.zariskiClosure.IsFrame X ↔ F.CompatibleFrame X := by
  constructor
  · intro x
    exact ⟨(f.zariskiClosure.read x).torus, fun g _ y => f.zariskiClosure.transition (f.isFrame_zariskiClosure y) (f.zariskiClosure.via g x)⟩
  intro s
  apply span_eq_top_of_subset (f.cover P)
  rintro a ⟨_, y⟩
  obtain ⟨d, hd⟩ := s.transition (P.awayMap a) y
  exact h y (fun v => (s.torus _).trans ((f.read y).torus v).symm) d hd

theorem Flexible.zariskiClosure (h : F.Flexible) : F.zariskiClosure.Flexible := by
  intro _ P X Y x eq d hd
  apply span_eq_top_of_subset x
  intro a hx
  exact h hx (fun v => eq _) _ (hd.via (P.awayMap a))

end FramedPeriodSystem
end OAI.NumberTheory.Transcendence.PeriodSystems
