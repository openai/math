module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.Wharf

/-!
# Column criterion on the piers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B V : Type} [CommRing A] [CommRing B] [CommRing V] [Algebra A V]
  {z : A} {π : A →+* B} {t : Vˣ}

/-- The displayed columns span the reduction of X. -/
def Carries (π : A →+* B) (X : Submodule A (Fin n → V)) (d : Matrix (Fin n) (Fin n) B) : Prop :=
  ∀ y : Fin n → B, y ∈ (Matrix.toLin' d).range ↔
    ∃ u, Columns.build A (1 : Mat n V) u ∈ X ∧ π ∘ u = y

lemma carries_span (inj : Function.Injective (algebraMap A V)) (surj : Function.Surjective π)
    {g : Mat n V} (D : Matrix (Fin n) (Fin n) A)
    (eq : (algebraMap A V).mapMatrix D = g.val) :
    Carries π (Columns.span A g) (π.mapMatrix D) := by
  have he (x) : Columns.build A (1 : Mat n V) (D.mulVec x) = Columns.build A g x :=
    (Columns.build_change (by rw [eq, Units.val_one, one_mul]) x).symm
  have red (x) : π ∘ D.mulVec x = (π.mapMatrix D).mulVec (π ∘ x) := funext (π.map_mulVec D x)
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    choose u hu using fun i => surj (x i)
    have : π ∘ u = x := funext hu
    subst x
    exact ⟨D.mulVec u, ⟨u, (he u).symm⟩, red u⟩
  · rintro ⟨u, ⟨x,hx⟩, rfl⟩
    have : D.mulVec x = u := Columns.build_injective _ _ inj ((he x).trans hx)
    subst u
    exact ⟨_,(red x).symm⟩

namespace Cleared

variable {x : P.VertexData A} {g : P.Vertex → Gauge n E V} {s : Gauge n E A}
    (h : Cleared a z x) (H : Leg z π) (inj : Function.Injective (algebraMap A V))
    (et : algebraMap A V z = t)
    (r : Route t x.input g) (hs : Gauge.map (algebraMap A V) s = g 0)

include r in
lemma at_vertex (v : P.Vertex) :
    g v = g 0 * (VertexData.map (algebraMap A V) x).travel (fun _ => t) v := by
  induction v using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [r i, ih, mul_assoc, mul_assoc, VertexData.travel_succ]
    rfl

include et r hs

lemma pier_matrix (b : a.Block) (v) :
    (algebraMap A V).mapMatrix
      ((s b.val.factor * h.forehead b).val * b.val.pre z x.input v)
      = (b.val.pier t g v).val := by
  induction v using Fin.induction with
  | succ i ih =>
    rw [pre_succ, ← mul_assoc, map_mul, ih, r.across b.val et]
  | zero =>
    let j := exponent P.word b.val.factor (b.val.vertex 0)
    let m := send (algebraMap A V) (s b.val.factor * h.forehead b)
    have d : dial t (fun _ => j) * m = g (b.val.vertex 0) b.val.factor := by
      rw [at_vertex r, Pi.mul_apply, ← hs, ← send_gauge]
      unfold m forehead j
      rw [map_mul, ← mul_assoc, ← dial_comm, mul_assoc, h.dial_rim _ _ _ _ _ et]
    have du : (t^j).val • m.val = (g (b.val.vertex 0) b.val.factor).val := by
      rw [← d, Units.val_mul]
      change _ = Matrix.diagonal _ * _
      rw [← Matrix.smul_one_eq_diagonal, smul_mul_assoc, one_mul]
    rw [pre_zero, mul_one, pier_val, ← du, power_zero]
    change m.val = (t ^ (-j)).val • (t^j).val • m.val
    rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

include H inj

lemma leaf (b : a.Block) (v) :
    Carries π (b.val.normPath (Inverts.of_unit et) (quay A g) v)
      ((h.song π (Gauge.map π s)).leaf b v) := by
  have c := carries_span inj H.surjective _ (h.pier_matrix et r hs b v)
  rw [map_mul, map_pre, H.zero] at c
  rw [Units.val_mul, map_mul] at c
  rw [← Route.pier_span _ et]
  exact c

omit r hs
lemma tail (i : P.Aux) (s' : Gauge n E B) :
    Carries π
      (Columns.span A ((VertexData.map (algebraMap A V) x).move (fun _ => t) (.inr i) ()))
      ((h.song π s').tail i) := by
  let u := P.step (.inr i)
  let D := (x.before (.inr i) ()).val * u.shrink z ()
  have map (C : Type) [CommRing C] (f : A →+* C) :
      f.mapMatrix D = ((VertexData.map f x).before (.inr i) ()).val * u.shrink (f z) () := by
    rw [← u.map_shrink]; exact map_mul f.mapMatrix _ _
  have : (h.song π s').tail i = π.mapMatrix D := by
    rw [map, H.zero]; rfl
  rw [this]
  apply carries_span inj H.surjective
  rw [map, et]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared
