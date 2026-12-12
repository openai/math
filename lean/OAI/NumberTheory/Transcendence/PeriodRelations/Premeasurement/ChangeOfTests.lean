module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Rescaling
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Existence

/-!
# Test transfer

Validity along paths. Validity along base change/rescaling (mark transfer).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open AlgebraicGeometry CategoryTheory Polynomial MumfordTate.M Betti Curves FiniteMeasurement
open Matrix Module

variable {n r : ℕ}
variable {A A' : Type} [CommRing A] [CommRing A']
variable {S : Scene n r A} {S' : Scene n r A'}
variable {s : A →+* ℂ} {s' : A' →+* ℂ}
variable {P : Shape}

/-! ## Spark pullback -/

namespace Scene.Cart

variable {f : A →+* A'} {c : A'ˣ}
variable (u : Cart S S' f c) (hs : s'.comp f = s)
variable {R : Type} [CommRing R]

lemma spark_pull {v : S.B s 0 R} (h : Spark s S.beacon v) :
    Spark s' S'.beacon (u.pull hs (mul_zero (s' c)) R v) := by
  unfold Spark at *
  let g := point_scale hs c.val (mul_zero (s' c))
  have e := Cell.Along.mapS_pullB_cartAlong R r g (Cube.baseCell _) u.cart v
  change onCube S'.F _ _ (u.pull hs (mul_zero _) R v) = _ at e
  rw [e]
  exact h.pull (u.cart.an g) (by
    intro i
    rw [anShell_face, anShell_face, u.face]
    intro x hx
    change (((u.cart.app _).hom).pt x.1).support ∈ S.beacon.face i
    erw [Scheme.pt.support_pt]
    exact hx)

lemma pullOver_exists {U V : Set ℂ} (e : ∀ z ∈ V, s' c * z ∈ U)
    (y : S.Over s U R) :
    ∃ y' : S'.Over s' V R,
      ∀ (z z' : ℂ) (hz : s' c * z' = z) (g : z ∈ U) (g' : z' ∈ V),
      S'.eval s' R g' y' = u.pull hs hz R (S.eval s R g y) := by
  let a : C(V,U) :=
    ⟨fun z => ⟨_, e z z.prop⟩, (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let d := (probe s U).comp a
  have hd (p : V) :
      (Sp.map (scale f c)).pt (probe s' V p) = d p :=
    point_scale hs _ rfl
  let b := S.cell.resB R r d (probe s U) a (fun _ => rfl) y
  refine ⟨u.along.probePull R r hd b, ?_⟩
  rintro _ z' rfl g g'
  erw [eval, u.along.evB_probePull R r hd ⟨_, g'⟩ rfl rfl (hd ⟨_, g'⟩)]
  dsimp only [b]
  rw [Cell.evB_resB]
  rfl

variable [StiffGeometry]
variable {z : S.plane s} {z' : S'.plane s'}
variable (hz : s' c * z' = (z : ℂ))

lemma fromCusp_pull {v : S.B s z ℤ} (h : S.FromCusp s z v) :
    S'.FromCusp s' z' (u.pull hs hz ℤ v) := by
  obtain ⟨ε, hε, y, hy, w, hw, p, rfl⟩ := h
  let V := Metric.closedBall (0 : ℂ) (ε / ‖s' c‖)
  have e (t) : t ∈ V ↔ s' c * t ∈ Metric.closedBall (0 : ℂ) ε := by
    have hpos := norm_pos_iff.mpr (c.isUnit.map s').ne_zero
    dsimp [V]
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hpos,
      Metric.mem_closedBall, dist_zero_right, norm_mul]
  obtain ⟨y',g⟩ := u.pullOver_exists hs (fun t => (e t).mp) y
  let w' := (u.equiv hs).symm w
  have iw' : s' c * w' = (w : ℂ) :=
    congrArg Subtype.val ((u.equiv hs).apply_symm_apply w)
  induction p with | mk p =>
    obtain ⟨q,hq⟩ := u.exists_path' hs iw' hz p
    have hv : 0 ∈ V := by rwa [e, mul_zero]
    have hw' : (w' : ℂ) ∈ V := by rwa [e, iw']
    refine ⟨_, hv, y', ?_, w', hw', .mk q, ?_⟩
    · change Spark s' _ (S'.eval s' ℤ hv y')
      rw [g 0 0 (mul_zero _) hε]
      exact u.spark_pull hs hy
    · rw [u.pull_tr hs iw' hz ℤ p q hq, g _ _ iw' hw]

lemma fromCusp_pull_iff [Flashes] (v : S.B s z ℤ) :
    S'.FromCusp s' z' (u.pull hs hz ℤ v) ↔ S.FromCusp s z v := by
  refine ⟨fun h => ?_, u.fromCusp_pull hs hz⟩
  obtain ⟨w, hw⟩ := Flashes.exists_fromCusp S s z
  obtain ⟨q,hq⟩ := Flashes.orbit (u.fromCusp_pull hs hz hw) h
  induction q with | mk q =>
    obtain ⟨p,hp⟩ := u.exists_path hs hz hz q
    rw [← u.pull_tr hs hz hz ℤ p q hp] at hq
    rw [← (u.pull hs hz ℤ).injective hq]
    exact hw.tr _

end Scene.Cart

/-! ## Test sets -/

namespace Seat

variable [StiffGeometry]
variable {z : S.plane s} {w : S.plane s}
variable (D : Seat S P s z)

/-- Coordinates of all classes obtained from the cusp. -/
def marks : Set (P.I → ℤ) :=
  {η | ∃ v, S.FromCusp s z v ∧ D.coords v = η}

/-- Spanning and flag conditions on the monodromy image and the
set of marks. -/
def Pass (P : Shape) (G : Set (GL P.I ℚ)) (M : Set (P.I → ℤ)) : Prop :=
  (∀ g ∈ G, IsGood g.val P.b.val P.b.val 1 1) ∧
  ∀ η ∈ M, fpart η ≠ 0 ∧ Submodule.span ℚ
    ((fun g => readVec (g.val *ᵥ (fun i => (η i : ℚ)))) '' G) = ⊤

lemma valid_iff : D.Valid ↔ Pass P (Set.range D.monQ) D.marks := by
  constructor
  · intro h
    constructor
    · rintro _ ⟨p,rfl⟩
      exact h.good p
    · rintro _ ⟨v, hv, rfl⟩
      rw [← Set.range_comp]
      exact ⟨(h.emits hv).ne, (h.emits hv).span⟩
  · intro h
    refine ⟨fun p => h.1 _ ⟨p, rfl⟩, fun {v} hv => ?_⟩
    have g := h.2 (D.coords v) ⟨v,hv,rfl⟩
    rw [← Set.range_comp] at g
    exact ⟨g.1,g.2⟩

lemma marks_tr (p : πpath z w) : (D.tr p).marks = D.marks := by
  ext η
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨_, hv.tr p.symm, ?_⟩
    rw [← D.coords_tr p, Scene.tr_symm, LinearEquiv.apply_symm_apply]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_, hv.tr p, D.coords_tr ..⟩

lemma monQ_tr (p : πpath z w) (q : πpath w w) :
    (D.tr p).monQ q = D.monQ ((p.trans q).trans p.symm) := by
  apply Units.ext
  ext i j
  rw [monQ_val, monQ_val, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  rw [Scene.tr_trans, Scene.tr_trans, Scene.tr_symm]
  simp [Seat.tr]

lemma mon_tr (p : πpath z w) (q : πpath w w) :
    (D.tr p).mon q = D.mon ((p.trans q).trans p.symm) := by
  rw [D.eq_mon_iff, map_mon, monQ_tr]

lemma range_monQ_tr (p : πpath z w) :
    Set.range (D.tr p).monQ = Set.range D.monQ := by
  ext m
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨_, (D.monQ_tr p q).symm⟩
  · rintro ⟨q,rfl⟩
    have := (D.tr p).monQ_tr p.symm q
    rw [← Seat.tr_trans, Path.Homotopic.Quotient.trans_symm, tr_refl] at this
    exact ⟨_, this.symm⟩

lemma valid_tr (p : πpath z w) :
    (D.tr p).Valid ↔ D.Valid := by
  rw [valid_iff, range_monQ_tr, marks_tr, ← valid_iff]

end Seat

namespace Scene.Cart

variable [StiffGeometry] [Flashes]
variable {f : A →+* A'} {c : A'ˣ}
variable (u : Cart S S' f c) (hs : s'.comp f = s)
variable {z : S.plane s} {z' : S'.plane s'}
variable (hz : s' c * z' = (z : ℂ))

lemma seat_marks (D : Seat S P s z) :
    (u.seat hs hz D).marks = D.marks := by
  ext η
  constructor
  · rintro ⟨v', hv', rfl⟩
    obtain ⟨v, rfl⟩ := (u.pull hs hz ℤ).surjective v'
    exact ⟨v, (u.fromCusp_pull_iff hs hz _).mp hv', (u.seat_coords hs hz D v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, u.fromCusp_pull hs hz hv, u.seat_coords hs hz D v⟩

lemma seat_valid (D : Seat S P s z) :
    (u.seat hs hz D).Valid ↔ D.Valid := by
  rw [Seat.valid_iff, seat_range_monQ, seat_marks, ← Seat.valid_iff]

end Scene.Cart

/-! ## Gauges (same field) -/

open Cell Groups

-- As in PairSystem's gsys_eq_of_pull (keep imports light here).
lemma gsys_eq_vert
    {k : Type} [Field k] {i : ℤ} {s : k →+* ℂ} {X Y : Cell (SchFT k)}
    {I : Type} [Fintype I] [DecidableEq I]
    (a : X.BBasis s i I) (b : Y.BBasis s i I)
    {u : Sp k ⟶ Sp k} (f : Along Y X u) (hu : u = 𝟙 _) (hs : u.pt (Sp.pt s) = Sp.pt s)
    (h : ∀ j, f.pullB ℚ i hs (a j) = b j) :
    X.gsys s i a = Y.gsys s i b := by
  subst u
  refine RSys.ext rfl (funext fun g => Units.ext ?_)
  have e := (isHom_gsys_pull s f.unvert a b).comm g
  have hm : pullMat s f.unvert a b = 1 := by
    ext x y
    rw [pullMat, LinearMap.toMatrixOver_apply, Along.pullB_unvert, h, Basis.repr_self]
    by_cases x=y
    · subst_vars; simp
    · simp [*, one_apply, Ne.symm]
  rwa [hm, one_mul, mul_one] at e

namespace Scene.Cart

variable {k : Type} [Field k] {X Y : Scene n r k}
variable {s : k →+* ℂ} {c : kˣ}
variable (u : Cart X Y (.id _) c)
variable {z : X.plane s} {z' : Y.plane s} -- fixed s
variable (D : Seat X P s z)
variable (hz : s c * z' = (z : ℂ)) {a a' : k} (ha : c.val * a' = a)
variable (e : s a = (z : ℂ)) (e' : s a' = (z' : ℂ))

include ha

lemma seat_universal :
    (u.seat rfl hz D).universal a' e' = D.universal a e :=
  (gsys_eq_vert _ _ (u.atFiber ha) Sp.map_id
    (pt_comp (f := RingHom.id k) rfl)
    (u.pull_atBasis ha rfl e e' hz D)).symm

lemma seat_univ :
    (u.seat rfl hz D).univ a' e' = D.univ a e :=
  congrArg shadowSys (u.seat_universal D hz ha e e')

lemma seat_stable :
    (u.seat rfl hz D).Stable a' e' ↔ D.Stable a e := by
  rw [Seat.Stable, Seat.Stable, u.seat_universal D hz ha e e']

end Scene.Cart

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
