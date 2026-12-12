module

public import OAI.NumberTheory.Transcendence.Geo.Log.Prelog
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Algebra.Group.Prod

/-!
# Associated log structure

`P.assoc` is initial among maps from `P` to log structures (also for maps
over varying rings). We give the explicit equation criterion
`assoc_eq` as well as a pushout elimination principle.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Function

variable {A B : Type*} [CommRing A] [CommRing B]
variable (P : Prelog A)
variable {N : Type*} [CommMonoid N]

private def con : Con (P.M × Aˣ) where
  r p q := ∃ x y, IsUnit (P.α x) ∧ IsUnit (P.α y) ∧ p.1 * x = q.1 * y ∧
    (p.2 : A) * P.α y = (q.2 : A) * P.α x
  iseqv := {
    refl := fun _ => ⟨1, 1, by simp⟩
    symm := fun ⟨x,y,a,b,c,d⟩ => ⟨y,x,b,a,c.symm,d.symm⟩
    trans := by
      rintro p q r ⟨x,y,a,b,c,d⟩ ⟨u,v,h,k,e,s⟩
      refine ⟨x*u,y*v,by rw [map_mul]; exact a.mul h,by rw [map_mul]; exact b.mul k,?_,?_⟩
      · rw [← mul_assoc, c, mul_right_comm, e, mul_assoc, mul_comm v]
      · rw [map_mul, map_mul, ← mul_assoc, d, mul_right_comm, s, mul_assoc, mul_comm (P.α u)]
  }
  mul' := by
    rintro _ _ _ _ ⟨x,y,a,b,c,d⟩ ⟨u,v,h,k,e,s⟩
    refine ⟨x*u,y*v,by rw [map_mul]; exact a.mul h,by rw [map_mul]; exact b.mul k,?_,?_⟩
    · rw [Prod.fst_mul, Prod.fst_mul, mul_mul_mul_comm, c, e, mul_mul_mul_comm]
    · simp only [Prod.snd_mul, Units.val_mul, map_mul]
      rw [mul_mul_mul_comm, d, s, mul_mul_mul_comm]

private def liftAux (f : P.M →* N) (g : Aˣ →* N)
    (h : ∀ x (u : Aˣ), P.α x = (u : A) → f x = g u) :
    P.con.Quotient →* N :=
  P.con.lift (f.coprod g) <| by
    rintro p q ⟨x,y,a,b,c,d⟩
    change f p.1 * g p.2 = f q.1 * g q.2
    have e : p.2 * b.unit = q.2 * a.unit := Units.ext (by simpa using d)
    -- p*x = q*y, s*y=t*x.
    apply ((Group.isUnit a.unit).map g).mul_left_inj.mp
    rw [mul_right_comm, ← h x _ a.unit_spec.symm, ← map_mul, c, map_mul, mul_assoc,
      h y _ b.unit_spec.symm, ← map_mul, mul_comm _ p.2, e, map_mul,
      ← h x _ a.unit_spec.symm, mul_assoc]

/-- Logification of a pre-log structure. -/
public def assoc : Prelog A where
  M := P.con.Quotient
  α := P.liftAux P.α (Units.coeHom A) (fun _ _ h => h)

/-- The canonical map to the associated log structure. -/
public def toAssoc : P.Hom P.assoc (RingHom.id A) where
  map := P.con.mk'.comp (MonoidHom.inl ..)
  comm x := show P.α x * 1 = P.α x from mul_one _

@[simp] public lemma α_toAssoc (x) : P.assoc.α (P.toAssoc.map x) = P.α x :=
  P.toAssoc.comm x

private def uMap : Aˣ →* P.assoc.M := P.con.mk'.comp (MonoidHom.inr ..)

private lemma u_spec (u : Aˣ) : P.assoc.α (P.uMap u) = u :=
  show P.α 1 * (u : A) = u by rw [map_one, one_mul]

public lemma assoc_isLog : P.assoc.IsLog := by
  intro u
  refine ⟨P.uMap u, P.u_spec u, ?_⟩
  rintro ⟨m,v⟩ e
  change P.α m * (v : A) = u at e
  have hm : IsUnit (P.α m) := v.isUnit.mul_right_iff.mp (e.symm ▸ u.isUnit)
  change P.con.mk' (m,v) = P.con.mk' (1,u)
  exact (Con.eq _).mpr ⟨1,m,by simpa [hm, mul_comm] using e⟩

private lemma pair (m : P.M) (u : Aˣ) :
    P.toAssoc.map m * P.assoc_isLog.unit u = P.con.mk' (m,u) := by
  rw [← P.assoc_isLog.eq_unit (P.u_spec u)]
  change P.con.mk' (m,1) * P.con.mk' (1,u) = _
  rw [← map_mul]; simp

public lemma assoc_surj (x : P.assoc.M) :
    ∃ m u, x = P.toAssoc.map m * P.assoc_isLog.unit u := by
  obtain ⟨m,u⟩ := x
  exact ⟨m,u,(P.pair ..).symm⟩

public lemma assoc_eq (m n : P.M) (u v : Aˣ) :
    P.toAssoc.map m * P.assoc_isLog.unit u = P.toAssoc.map n * P.assoc_isLog.unit v ↔
    ∃ x y, IsUnit (P.α x) ∧ IsUnit (P.α y) ∧ m*x = n*y ∧
      (u : A) * P.α y = (v : A) * P.α x := by
  rw [pair, pair]
  exact Con.eq _

/-- Pushout elimination. -/
public def assocLift (f : P.M →* N) (g : Aˣ →* N)
    (h : ∀ x (u : Aˣ), P.α x = u → f x = g u) :
    P.assoc.M →* N :=
  P.liftAux f g h

@[simp] public lemma assocLift_toAssoc (f : P.M →* N) (g : Aˣ →* N) (h) (m) :
    P.assocLift f g h (P.toAssoc.map m) = f m :=
  show f m * g 1 = _ by rw [map_one, mul_one]

@[simp] public lemma assocLift_unit (f : P.M →* N) (g : Aˣ →* N) (h) (u) :
    P.assocLift f g h (P.assoc_isLog.unit u) = g u := by
  rw [← P.assoc_isLog.eq_unit (P.u_spec u)]
  change f 1 * g u = _
  rw [map_one, one_mul]

@[expose] public section

instance [IsCancelMul P.M] : IsCancelMul P.assoc.M := by
  suffices hc : ∀ x y z : P.assoc.M, x*z = y*z → x = y by
    exact {
      mul_right_cancel := by intro _ _ _ e; exact hc _ _ _ e
      mul_left_cancel := by intro z x y e; exact hc x y z ((mul_comm ..).trans (e.trans (mul_comm ..)))
    }
  intro x y z e
  obtain ⟨m,u,rfl⟩ := P.assoc_surj x
  obtain ⟨n,v,rfl⟩ := P.assoc_surj y
  obtain ⟨a,w,rfl⟩ := P.assoc_surj z
  rw [← mul_assoc, ← mul_assoc _ (P.toAssoc.map a)] at e
  replace e := ((Group.isUnit w).map P.assoc_isLog.unit).mul_left_inj.mp e
  rw [mul_right_comm, mul_right_comm _ (P.assoc_isLog.unit v), ← map_mul, ← map_mul] at e
  obtain ⟨x,y,h,k,s,t⟩ := (P.assoc_eq ..).mp e
  rw [mul_right_comm, mul_right_comm n, mul_left_inj] at s
  exact (P.assoc_eq ..).mpr ⟨x,y,h,k,s,t⟩

variable {P} {Q : Prelog B} {f : A →+* B}

namespace Hom

def liftAssoc (φ : P.Hom Q f) (hq : Q.IsLog) : P.assoc.Hom Q f where
  map := P.assocLift φ.map (hq.unit.comp (Units.map f)) fun x u e =>
    hq.eq_unit (by simp [e])
  comm x := by
    obtain ⟨m,u,rfl⟩ := P.assoc_surj x
    simp

@[simp] lemma liftAssoc_toAssoc (φ : P.Hom Q f) (hq : Q.IsLog) (m) :
    (φ.liftAssoc hq).map (P.toAssoc.map m) = φ.map m :=
  by simp [liftAssoc]

lemma assoc_ext (hq : Q.IsLog) {φ ψ : P.assoc.Hom Q f}
    (h : ∀ m, φ.map (P.toAssoc.map m) = ψ.map (P.toAssoc.map m)) : φ = ψ := by
  ext x
  obtain ⟨m,u,rfl⟩ := P.assoc_surj x
  rw [map_mul, map_mul, h, φ.map_unit _ hq, ψ.map_unit _ hq]

lemma assoc_ext' (hq : Q.IsLog) (φ ψ : P.assoc.Hom Q f)
    (h : ∀ m, φ.map (P.toAssoc.map m) = ψ.map (P.toAssoc.map m))
    (x) : φ.map x = ψ.map x := by rw [assoc_ext hq h]

def assoc (φ : P.Hom Q f) : P.assoc.Hom Q.assoc f :=
  (Q.toAssoc.comp φ).liftAssoc Q.assoc_isLog

@[simp] lemma assoc_toAssoc (φ : P.Hom Q f) (m) :
    φ.assoc.map (P.toAssoc.map m) = Q.toAssoc.map (φ.map m) :=
  liftAssoc_toAssoc ..

@[simp] lemma assoc_id (P : Prelog A) : (id P).assoc = id P.assoc :=
  assoc_ext (assoc_isLog _) (by simp)

variable {C : Type*} [CommRing C] {R : Prelog C} {g : B →+* C}

lemma assoc_comp (ψ : Q.Hom R g) (φ : P.Hom Q f) :
    (ψ.comp φ).assoc = ψ.assoc.comp φ.assoc :=
  assoc_ext (assoc_isLog _) (by simp)

end Hom

lemma IsLog.bijective_toAssoc (h : P.IsLog) : Bijective P.toAssoc.map := by
  let φ := (Hom.id P).liftAssoc h
  have a : LeftInverse φ.map P.toAssoc.map := (Hom.id P).liftAssoc_toAssoc _
  have b : P.toAssoc.comp φ = Hom.id P.assoc :=
    Hom.assoc_ext P.assoc_isLog (by simp [φ])
  have c : RightInverse φ.map P.toAssoc.map := fun x =>
    congrArg (fun ψ => Hom.map ψ x) b
  exact ⟨a.injective, c.surjective⟩

/-! ## Strict maps -/

namespace Hom

variable {C : Type*} [CommRing C] {R : Prelog C} {g : B →+* C}

def inv {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) : Q.Hom P (RingHom.id A) where
  map := (MulEquiv.ofBijective φ.map h).symm
  comm x := by
    let e := MulEquiv.ofBijective φ.map h
    change P.α (e.symm x) = Q.α x
    calc
      _ = Q.α (e (e.symm x)) := (φ.comm _).symm
      _ = _ := by rw [e.apply_symm_apply]

@[simp] lemma inv_apply {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) (m) : (φ.inv h).map (φ.map m) = m :=
  (MulEquiv.ofBijective φ.map h).symm_apply_apply m

@[simp] lemma apply_inv {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) (m) : φ.map ((φ.inv h).map m) = m :=
  (MulEquiv.ofBijective φ.map h).apply_symm_apply m

/-- Strictness: isomorphism on associated log structures after change of rings. -/
def IsStrict (φ : P.Hom Q f) : Prop := Bijective φ.push.assoc.map

def asPush (g : B →+* C) (τ : P.Hom R (g.comp f)) : (P.push f).Hom R g :=
  ⟨τ.map, τ.comm⟩

namespace IsStrict

variable {φ : P.Hom Q f}

lemma assoc_surj (h : φ.IsStrict) (x : Q.assoc.M) :
    ∃ m u, x = Q.toAssoc.map (φ.map m) * Q.assoc_isLog.unit u := by
  obtain ⟨y,rfl⟩ := h.2 x
  obtain ⟨m,u,rfl⟩ := (P.push f).assoc_surj y
  refine ⟨m,u,?_⟩
  rw [map_mul, assoc_toAssoc, map_unit _ _ Q.assoc_isLog]
  rfl

lemma surj (h : φ.IsStrict) (hq : Q.IsLog) (x : Q.M) :
    ∃ m u, x = φ.map m * hq.unit u := by
  obtain ⟨m,u,e⟩ := h.assoc_surj (Q.toAssoc.map x)
  refine ⟨m,u,hq.bijective_toAssoc.1 ?_⟩
  rw [map_mul, map_unit _ _ Q.assoc_isLog]
  exact e

lemma ext (h : φ.IsStrict) (hr : R.IsLog) {ψ τ : Q.Hom R g}
    (e : ∀ m, ψ.map (φ.map m) = τ.map (φ.map m)) : ψ = τ := by
  ext x
  rw [← ψ.liftAssoc_toAssoc hr, ← τ.liftAssoc_toAssoc hr]
  obtain ⟨m,u,t⟩ := h.assoc_surj (Q.toAssoc.map x)
  rw [t, map_mul, map_mul, liftAssoc_toAssoc, liftAssoc_toAssoc, e,
    (ψ.liftAssoc hr).map_unit _ hr, (τ.liftAssoc hr).map_unit _ hr]

/-- Descent across a strict map. -/
def desc (h : φ.IsStrict) (hr : R.IsLog) (g : B →+* C) (τ : P.Hom R (g.comp f)) : Q.Hom R g :=
  ((τ.asPush g).liftAssoc hr).comp ((φ.push.assoc.inv h).comp Q.toAssoc)

@[simp] lemma desc_apply (h : φ.IsStrict) (hr : R.IsLog)
    (g : B →+* C) (τ : P.Hom R (g.comp f)) (m) :
    (h.desc hr g τ).map (φ.map m) = τ.map m := by
  change ((τ.asPush g).liftAssoc hr).map
    ((φ.push.assoc.inv h).map (Q.toAssoc.map (φ.push.map m))) = _
  erw [← assoc_toAssoc, inv_apply, liftAssoc_toAssoc]
  rfl

lemma criterion (inv : Q.Hom (P.push f).assoc (RingHom.id B))
    (s : ∀ m, inv.map (φ.map m) = (P.push f).toAssoc.map m)
    (e : ∀ ψ τ : Q.Hom Q.assoc (RingHom.id B),
      (∀ m, ψ.map (φ.map m) = τ.map (φ.map m)) → ψ = τ) :
    φ.IsStrict := by
  let i := inv.liftAssoc (assoc_isLog _)
  have a : i.comp φ.push.assoc = .id _ := by
    apply assoc_ext (assoc_isLog _)
    intro m
    change i.map (φ.push.assoc.map _) = _
    dsimp only [i]
    rw [assoc_toAssoc, liftAssoc_toAssoc]
    exact s _
  have b : φ.push.assoc.comp inv = Q.toAssoc := by
    apply e
    intro m
    change φ.push.assoc.map (inv.map _) = _
    rw [s, assoc_toAssoc]
    rfl
  have c : φ.push.assoc.comp i = .id _ := by
    apply assoc_ext (assoc_isLog _)
    intro m
    change φ.push.assoc.map (i.map _) = _
    dsimp only [i]
    rw [liftAssoc_toAssoc]
    exact congrArg (fun x => Hom.map x m) b
  have left : LeftInverse i.map φ.push.assoc.map :=
    fun m => congrArg (fun x => Hom.map x m) a
  have right : RightInverse i.map φ.push.assoc.map :=
    fun m => congrArg (fun x => Hom.map x m) c
  exact ⟨left.injective, right.surjective⟩

lemma comp {ψ : Q.Hom R g} (k : ψ.IsStrict) (h : φ.IsStrict) :
    (ψ.comp φ).IsStrict := by
  let τ := (P.push (g.comp f)).toAssoc.comp (P.pushHom (g.comp f))
  refine criterion (k.desc (assoc_isLog _) (RingHom.id C)
    (h.desc (assoc_isLog _) g τ)) ?_ ?_
  · intro m
    rw [comp_map, MonoidHom.comp_apply, desc_apply, desc_apply]
    rfl
  · intro r s e
    have v : r.comp ψ = s.comp ψ := h.ext (assoc_isLog _) e
    exact k.ext (assoc_isLog _) (fun x => congrArg (fun y => Hom.map y x) v)

lemma of_comp {ψ : Q.Hom R g} (k : (ψ.comp φ).IsStrict) (h : φ.IsStrict) :
    ψ.IsStrict := by
  let τ := (Q.push g).toAssoc.comp (Q.pushHom g)
  let u := k.desc (assoc_isLog _) (RingHom.id C) (τ.comp φ)
  refine criterion u ?_ ?_
  · have v : u.comp ψ = τ :=
      h.ext (assoc_isLog _) (k.desc_apply _ _ _)
    intro m
    exact congrArg (fun y => Hom.map y m) v
  · intro r s e
    exact k.ext (assoc_isLog _) (fun _ => e _)

lemma of_bijective (h : Bijective φ.map) : φ.IsStrict := by
  refine criterion ((P.push f).toAssoc.comp (φ.push.inv h)) ?_ ?_
  · intro m
    change (P.push f).toAssoc.map ((φ.push.inv h).map (φ.push.map m)) = _
    erw [inv_apply]
  · intro _ _ e
    ext x
    obtain ⟨m,rfl⟩ := h.2 x
    exact e _

lemma id (P : Prelog A) : (Hom.id P).IsStrict := of_bijective bijective_id

lemma ofEq (h : φ.IsStrict) {f' : A →+* B} (e : f = f') : (φ.ofEq e).IsStrict := by
  cases e; exact h

lemma push (h : φ.IsStrict) : φ.push.IsStrict :=
  of_comp (φ := P.pushHom f) h (of_bijective bijective_id)

lemma iff_lift_bijective (hq : Q.IsLog) :
    φ.IsStrict ↔ Bijective (φ.push.liftAssoc hq).map := by
  have e : φ.push.assoc = Q.toAssoc.comp (φ.push.liftAssoc hq) :=
    assoc_ext (assoc_isLog _) (by simp)
  rw [IsStrict, e]
  exact hq.bijective_toAssoc.of_comp_iff' _

end IsStrict

end Hom

lemma toAssoc_strict (P : Prelog A) : P.toAssoc.IsStrict := by
  let τ := (P.push (RingHom.id A)).toAssoc.comp (P.pushHom _)
  exact .criterion (τ.liftAssoc (assoc_isLog _)) (τ.liftAssoc_toAssoc _) (fun _ _ =>
    Hom.assoc_ext (assoc_isLog _))

lemma pushHom_strict (P : Prelog A) (f : A →+* B) : (P.pushHom f).IsStrict :=
  .of_bijective bijective_id

namespace Hom

lemma IsStrict.of_trivial (φ : P.Hom Q f)
    (hp : ∀ x, IsUnit (f (P.α x))) (hq : ∀ y, IsUnit (Q.α y)) : φ.IsStrict := by
  refine ⟨?_,?_⟩
  · intro x y e
    apply (assoc_isLog _).inj
    · obtain ⟨m,u,rfl⟩ := (P.push f).assoc_surj x
      rw [map_mul, α_toAssoc, IsLog.α_unit]
      exact (hp m).mul u.isUnit
    · simpa using congrArg Q.assoc.α e
  · intro y
    have hy : IsUnit (Q.assoc.α y) := by
      obtain ⟨n,v,rfl⟩ := Q.assoc_surj y
      rw [map_mul, α_toAssoc, IsLog.α_unit]
      exact (hq n).mul v.isUnit
    exact ⟨(assoc_isLog _).unit hy.unit, (Q.assoc_isLog.inj hy (by simp)).symm⟩

lemma IsStrict.eq (φ : P.Hom Q f) (hq : Q.IsLog) (h : φ.IsStrict)
    (m n : P.M) (u v : Bˣ) :
    φ.map m * hq.unit u = φ.map n * hq.unit v ↔
    ∃ x y, IsUnit (f (P.α x)) ∧ IsUnit (f (P.α y)) ∧ m*x = n*y ∧
      (u : B) * f (P.α y) = (v : B) * f (P.α x) := by
  have t := (P.push f).assoc_eq m n u v
  rw [← ((IsStrict.iff_lift_bijective hq).mp h).1.eq_iff] at t
  rw [map_mul, map_mul, liftAssoc_toAssoc, liftAssoc_toAssoc, map_unit _ _ hq,
    map_unit _ _ hq] at t
  exact t

/-- Strict local map between logs realizes contraction of the source
along the map on units. Explicit equality criterion. -/
lemma IsStrict.eq_local {φ : P.Hom Q f} (h : φ.IsStrict)
    (hp : P.IsLog) (hq : Q.IsLog) (loc : ∀ a, IsUnit (f a) → IsUnit a)
    (m n : P.M) (u v : Bˣ) :
    φ.map m * hq.unit u = φ.map n * hq.unit v ↔
    ∃ a : Aˣ, m = n * hp.unit a ∧ v = u * Units.map f a := by
  constructor
  · intro e
    obtain ⟨x,y,hx,hy,t,s⟩ := (h.eq _ hq ..).mp e
    let a := (loc _ hx).unit
    let b := (loc _ hy).unit
    have ax : hp.unit a = x := hp.unit_of ..
    have by' : hp.unit b = y := hp.unit_of ..
    refine ⟨b/a,?_,?_⟩
    · apply ((Group.isUnit a).map hp.unit).mul_left_inj.mp
      rw [mul_assoc n, ← map_mul, div_mul_cancel, ax, by']
      exact t
    · rw [map_div, ← mul_div_assoc]
      apply mul_right_cancel (b := Units.map f a)
      rw [div_mul_cancel]
      exact Units.ext s.symm
  · rintro ⟨a,rfl,rfl⟩
    rw [map_mul, map_unit _ _ hq, map_mul, mul_assoc,
      mul_comm (hq.unit u)]

lemma IsStrict.iff_bijective {Q : Prelog A} {φ : P.Hom Q (RingHom.id A)}
    (hp : P.IsLog) (hq : Q.IsLog) : φ.IsStrict ↔ Bijective φ.map := by
  refine ⟨fun h => ?_, IsStrict.of_bijective⟩
  have e : φ.map = (φ.push.liftAssoc hq).map.comp (P.push (RingHom.id A)).toAssoc.map :=
    MonoidHom.ext fun _ => (liftAssoc_toAssoc ..).symm
  rw [e]
  exact ((IsStrict.iff_lift_bijective hq).mp h).comp hp.bijective_toAssoc

end Hom

lemma unitsMap_strict (f : A →+* B) : (unitsMap f).IsStrict :=
  .of_trivial _ (fun x => x.isUnit.map f) (fun y => y.isUnit)

end

end OAI.NumberTheory.Transcendence.Prelog
