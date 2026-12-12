module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageStiff
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Setup
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-!
# Walks between fibers

Transport of Betti classes along paths in the measuring plane,
on the fibers of a stage at points over rings equipped with
a complex point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage

open AlgebraicGeometry CategoryTheory Betti Curves

variable (S : Stage)
variable (R : Type) [Ring R]
variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]
  [Algebra ℚ k] [Algebra ℚ l] [Algebra ℚ m]
  {s : k →+* ℂ} {x : k} {z : S.base.plane}
  {t : l →+* ℂ} {y : l} {w : S.base.plane}

lemma based : algebraMap ℚ ℂ S.a = (S.base.anchor : ℂ) := rfl

def enter (hx : s x = (z : ℂ)) :
    S.atLine.HB (S.planeLine z) R S.r ≃ₗ[R] S.B s x R :=
  (S.isCart_ptLine x).pullBEquiv R S.r (S.place_pt hx)

lemma enter_apply (hx : s x = (z : ℂ)) (v) :
    S.enter R hx v = (S.ptLine x).pullB R S.r (S.place_pt hx) v := rfl

variable {R} in
lemma postS_enter {T : Type} [Ring T] (a : R →+ T) (hx : s x = (z : ℂ)) (v) :
    (S.atPt x).postS _ _ a (S.enter R hx v) =
      S.enter T hx (S.atLine.postS _ _ a v) :=
  Cell.Along.postS_pullB ..

lemma change_enter (hx : s x = (z : ℂ)) (hy : t y = (z : ℂ))
    (f : k →+* l) (h : f x = y)
    (ht : (Sp.map f).pt (Sp.pt t) = Sp.pt s)
    (v) :
    (S.change f h).pullB R S.r ht (S.enter R hx v) = S.enter R hy v := by
  rw [enter_apply, enter_apply, ← S.change_line f h, Cell.Along.pullB_comp' _ _ ht (S.place_pt hx)]

variable [StiffGeometry]

def trip (hx : s x = (z : ℂ)) (hy : t y = (w : ℂ)) (γ : πpath z w) :
    S.B s x R ≃ₗ[R] S.B t y R :=
  (S.enter R hx).symm.trans
    ((S.stiff.tr R S.r γ).trans (S.enter R hy))

lemma trip_enter (hx : s x = (z : ℂ)) (hy : t y = (w : ℂ)) (γ : πpath z w) (v) :
    S.trip R hx hy γ (S.enter R hx v) = S.enter R hy (S.stiff.tr R S.r γ v) := by
  rw [trip, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl

@[simp] lemma trip_refl (hx : s x = (z : ℂ)) :
    S.trip R hx hx (.refl z) = LinearEquiv.refl .. := by
  simp [trip]

@[simp] lemma trip_symm (hx : s x = (z : ℂ)) (hy : t y = (w : ℂ)) (γ : πpath z w) :
    S.trip R hy hx γ.symm = (S.trip R hx hy γ).symm := by
  rw [trip, trip, Cell.Stiff.tr_symm]; rfl

lemma trip_trans {u : m →+* ℂ} {q : m} {r : S.base.plane}
    (hx : s x = (z : ℂ)) (hy : t y = (w : ℂ)) (hq : u q = (r : ℂ))
    (γ : πpath z w) (δ : πpath w r) :
    S.trip R hx hq (γ.trans δ) = (S.trip R hx hy γ).trans (S.trip R hy hq δ) := by
  ext v
  obtain ⟨v, rfl⟩ := (S.enter R hx).surjective v
  rw [trip_enter, Cell.Stiff.tr_trans_apply, LinearEquiv.trans_apply, trip_enter, trip_enter]

variable {R} in
lemma postS_trip {T : Type} [Ring T] (a : R →+ T)
    (hx : s x = (z : ℂ)) (hy : t y = (w : ℂ)) (γ : πpath z w) (v) :
    (S.atPt y).postS _ _ a (S.trip R hx hy γ v) =
      S.trip T hx hy γ ((S.atPt x).postS _ _ a v) := by
  obtain ⟨v, rfl⟩ := (S.enter R hx).surjective v
  rw [trip_enter, postS_enter, postS_enter, trip_enter, Cell.Stiff.postS_tr]

lemma trip_change (hx : s x = (z : ℂ)) (hy : t y = (z : ℂ))
    (f : k →+* l) (h : f x = y)
    (ht : (Sp.map f).pt (Sp.pt t) = Sp.pt s) (v) :
    S.trip R hx hy (.refl z) v = (S.change f h).pullB R S.r ht v := by
  obtain ⟨v, rfl⟩ := (S.enter R hx).surjective v
  rw [trip_enter, Cell.Stiff.tr_refl, LinearEquiv.refl_apply]
  exact (S.change_enter ..).symm

/-- Transport from anchor fiber. -/
def walk (s : k →+* ℂ) (x : k) (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) :
    S.hereB R ≃ₗ[R] S.B s x R :=
  S.trip R S.based hx γ

lemma walk_enter (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (v) :
    S.walk R s x hx γ (S.enter R S.based v) = S.enter R hx (S.stiff.tr R S.r γ v) :=
  S.trip_enter ..

lemma walk_refl :
    S.walk R _ _ S.based (.refl _) = LinearEquiv.refl .. :=
  S.trip_refl ..

lemma walk_trans (hx : s x = (z : ℂ)) (hy : t y = (w : ℂ))
    (γ : πpath S.base.anchor z) (δ : πpath z w) :
    S.walk R t y hy (γ.trans δ) =
      (S.walk R s x hx γ).trans (S.trip R hx hy δ) :=
  S.trip_trans ..

lemma walk_loop (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (p : S.base.Loop) (v) :
    S.walk R s x hx (p.trans γ) v = S.walk R s x hx γ (S.walk R _ _ S.based p v) := by
  rw [S.walk_trans R S.based]; rfl

lemma change_walk (hx : s x = (z : ℂ)) (hy : t y = (z : ℂ))
    (f : k →+* l) (h : f x = y)
    (ht : (Sp.map f).pt (Sp.pt t) = Sp.pt s)
    (γ : πpath S.base.anchor z) (v) :
    (S.change f h).pullB R S.r ht (S.walk R s x hx γ v) =
      S.walk R t y hy γ v := by
  rw [← S.trip_change _ hx hy, ← LinearEquiv.trans_apply, ← walk_trans,
    Path.Homotopic.Quotient.trans_refl]

variable {R} in
lemma postS_walk {T : Type} [Ring T] (a : R →+ T)
    (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (v) :
    (S.atPt x).postS _ _ a (S.walk R s x hx γ v) =
      S.walk T s x hx γ ((S.atPt S.a).postS _ _ a v) :=
  S.postS_trip ..

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
