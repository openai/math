module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Smoothness of the cubic

We give étale charts by the nilpotent lifting criterion on local points.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic

variable {A B : Type} [CommRing A] [CommRing B]

/-- Partial divided difference. -/
def dd (p q : A) (v w : Fin 3 → A) (k : Fin 3) : A :=
  ![p * v 2 ^ 2 - 4 * (v 0 ^ 2 + v 0 * w 0 + w 0 ^ 2),
    (v 1 + w 1) * v 2,
    v 1 ^ 2 + p * v 0 * (v 2 + w 2) + q * (v 2 ^ 2 + v 2 * w 2 + w 2 ^ 2)] k

lemma map_dd (f : A →+* B) (p q) (v w) (k) :
    f (dd p q v w k) = dd (f p) (f q) (f ∘ v) (f ∘ w) k := by
  fin_cases k <;> simp [dd,map_ofNat]

lemma sub_eq_dd (p q : A) (v w : Fin 3 → A) (k : Fin 3)
    (h : ∀ i, i ≠ k → v i = w i) :
    eqn p q v - eqn p q w = dd p q v w k * (v k - w k) := by
  fin_cases k <;> simp [eqn,dd,h] <;> ring

lemma newton (f : B →+* A)
    (hsq : RingHom.ker f ^ 2 = ⊥) (p q : B) (w : Fin 3 → B) (k)
    (h : f (eqn p q w) = 0) (hunit : IsUnit (dd p q w w k)) :
    ∃ v : Fin 3 → B, (∀ i, i ≠ k → v i = w i) ∧ f ∘ v = f ∘ w ∧ eqn p q v = 0 := by
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hunit
  let v := Function.update w k (w k - d * eqn p q w)
  have hv i (hi : i ≠ k) : v i = w i := Function.update_of_ne hi ..
  have he : f ∘ v = f ∘ w := by
    funext i
    by_cases hi : i = k
    · simp [hi,v,h]
    · simp [hv i hi]
  refine ⟨v,hv,he,?_⟩
  have h0 : (dd p q v w k - dd p q w w k) * eqn p q w = 0 := by
    rw [← Ideal.mem_bot, ← hsq, sq]
    apply Ideal.mul_mem_mul _ h
    rw [RingHom.mem_ker, map_sub, map_dd, map_dd, he, sub_self]
  have hd' := sub_eq_dd p q v w k hv
  rw [show v k = _ from Function.update_self ..] at hd'
  linear_combination hd' - d*h0 - eqn p q w * hd

variable {S : Scheme.{0}} (C : Cubic S)

/-- Partial derivative, evaluated on the i-chart. -/
def partialRaw (i k : Fin 3) : C.space.X.Raw :=
  dd (C.space.π.rawMap C.p) (C.space.π.rawMap C.q) (C.r i) (C.r i) k

lemma eval_partial [IsLocalRing A] (a : C.space.X.pt A) (i k) :
    a.eval (C.partialRaw i k) =
      dd ((C.space.π.pt a).eval C.p) ((C.space.π.pt a).eval C.q)
        (fun j => a.eval (C.r i j)) (fun j => a.eval (C.r i j)) k := by
  rw [partialRaw, map_dd, Scheme.pt.eval_pt, Scheme.pt.eval_pt]
  rfl

lemma lift_local [IsLocalRing A] [IsLocalRing B] (f : B →+* A) [IsLocalHom f]
    (hsurj : Function.Surjective f) (hsq : RingHom.ker f ^ 2 = ⊥)
    (b : S.pt B) (a : C.space.X.pt A) (he : b.map f = C.space.π.pt a)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ha : a.support ∈ C.U i) (hunit : IsUnit (C.partialRaw i k a.support))
    (t : B) (ht : f t = a.eval (C.r i j)) :
    ∃ c : C.space.X.pt B, c.map f = a ∧ C.space.π.pt c = b ∧ c.eval (C.r i j) = t := by
  let va (z) := a.eval (C.r i z)
  obtain ⟨w,hwi,hwj,hw⟩ : ∃ w, w i = 1 ∧ w j = t ∧ f ∘ w = va := by
    choose w hw using fun z => hsurj (va z)
    refine ⟨fun z => if z = i then 1 else if z = j then t else w z, by simp,
      by simp [Ne.symm ij], ?_⟩
    funext z
    simp only [Function.comp_apply]
    split_ifs with e e
    · rw [map_one, e]; exact (C.self_eval ha).symm
    · rw [e]; exact ht
    · exact hw z
  have eb (r) : f (b.eval r) = (C.space.π.pt a).eval r := by rw [← he, Scheme.pt.eval_map]
  have ew : f (eqn (b.eval C.p) (b.eval C.q) w) = 0 := by
    rw [map_eqn, eb, eb, hw, ← C.ev_p, ← C.ev_q]
    exact C.eqn_pt a (C.rep_eval ha)
  have uw : IsUnit (dd (b.eval C.p) (b.eval C.q) w w k) := by
    rw [← isUnit_map_iff f, map_dd, eb, eb, hw, ← C.eval_partial]
    exact hunit.map a.evalOs
  obtain ⟨v,vw,ev,hv⟩ := newton f hsq _ _ _ _ ew uw
  have vi : v i = 1 := (vw _ ik).trans hwi
  obtain ⟨c,ec,rc⟩ := C.exists_point b vi (by rw [C.ev_p,C.ev_q]; exact hv)
  refine ⟨c, ?_, ec, ((C.rep_local_iff vi).mp rc).2 j |>.trans ((vw _ jk).trans hwj)⟩
  refine C.unique_point ?_ ?_ (C.rep_eval ha)
  · rw [Scheme.pt.pt_map, ec, he]
  · change Rep _ va
    rw [Scheme.pt.pt_map, ← show f ∘ v = _ from ev.trans hw]
    exact rc.map f

lemma chart [IsLocallyNoetherian S] (x : C.space.X)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hx : x ∈ C.U i) (hunit : IsUnit (C.partialRaw i k x)) :
    C.space.π.Chart x (fun _ : Unit => C.r i j x) := by
  open Scheme.Hom in
    refine chart_iff.mpr ⟨.of_lift (fun _ => C.r i j) (fpAt ..) ?_,
      unramCoord_of_pt_ext (fun _ => C.r i j) ?_⟩
  · intro A B _ _ _ _ f _ surj sq r a ea he v hv
    subst x
    obtain ⟨c,h,e,g⟩ := C.lift_local f surj sq r a he i j k ij ik jk hx hunit (v ()) (hv ())
    exact ⟨c,h,e, fun _ => g⟩
  intro A B _ _ _ _ f _ _ _ a b ea eg he ej
  subst x
  have hb : b.support ∈ C.U i := by
    rwa [← b.support_map f, ← eg, a.support_map]
  let v (z) := a.eval (C.r i z)
  let w (z) := b.eval (C.r i z)
  have hv z (hz : z ≠ k) : v z = w z := by
    rcases show z = i ∨ z = j by omega with rfl|rfl
    · exact (C.self_eval hx).trans (C.self_eval hb).symm
    exact ej ()
  have ef : f ∘ w = f ∘ v := by funext z; simp [w,v, ← Scheme.pt.eval_map, eg]

  let d := C.space.π.pt a
  have hu : IsUnit (dd (d.ev C.p) (d.ev C.q) v w k) := by
    rw [← isUnit_map_iff f, map_dd, ef, ← map_dd, isUnit_map_iff, C.ev_p, C.ev_q]
    have h : IsUnit (a.eval (C.partialRaw i k)) := hunit.map a.evalOs
    rwa [eval_partial] at h
  have e : v = w := by
    funext z
    by_cases hz : z = k
    · rw [hz]
      apply sub_eq_zero.mp
      rw [← hu.mul_right_eq_zero, ← sub_eq_dd _ _ _ _ _ hv]
      have ev : eqn (d.ev C.p) (d.ev C.q) v = 0 := C.eqn_pt a (C.rep_eval hx)
      rw [ev]
      dsimp only [d]
      rw [he, C.eqn_pt b (v := w) (C.rep_eval hb), sub_self]
    exact hv z hz
  exact C.unique_point (v := v) he (C.rep_eval hx) (e.symm ▸ (C.rep_eval hb : Rep _ w))

lemma partial_aff_X (p q : A) (v : Fin 3 → A) (hv : v 2 = 1) :
    dd p q v v 0 = p - 12 * (v 0)^2 := by
  simp [dd, hv]
  ring

lemma partial_aff_Y (p q : A) (v : Fin 3 → A) (hv : v 2 = 1) :
    dd p q v v 1 = 2 * v 1 := by
  simp [dd, hv, two_mul]

lemma nonsing (p q x y : A)
    (e : y^2 = 4*x^3 - p*x - q) (hd : p^3 - 27*q^2 ≠ 0) (hy : y = 0) :
    p - 12*x^2 ≠ 0 := by
  intro h
  obtain rfl : p = _ := sub_eq_zero.mp h
  rw [hy] at e
  have eq : q = -(8*x^3) := by linear_combination e
  rw [eq] at hd
  exact hd (by ring)

/-- The tangent coordinate at infinity. -/
abbrev t := C.r 1 0

lemma inf_chart [IsLocalRing A] (b : S.pt A) :
    (C.inf.pt b).support ∈ C.U 1 ∧ (C.inf.pt b).eval C.t = 0 ∧
      IsUnit (C.partialRaw 1 2 (C.inf.pt b).support) := by
  obtain ⟨h,e⟩ := (C.rep_local_iff (i := 1) rfl).mp (C.rep_inf b)
  refine ⟨h,e 0,?_⟩
  rw [← isUnit_map_iff (C.inf.pt b).evalOs, ← Scheme.pt.eval_def, eval_partial,
    funext e]
  simp [dd]

variable [IsLocallyNoetherian S]

lemma chart_inf [IsLocalRing A] (b : S.pt A) :
    C.space.π.Chart (C.inf.pt b).support (fun _ : Unit => C.t _) :=
  C.chart _ 1 0 2 (by decide) (by decide) (by decide) (C.inf_chart b).1 (C.inf_chart b).2.2

variable {K : Type} [Field K]

lemma chart_x (a : C.space.X.pt K) (ha : a.support ∈ C.aff) (hy : a.eval C.y ≠ 0) :
    C.space.π.Chart a.support (fun _ : Unit => C.x _) := by
  apply C.chart _ 2 0 1 (by decide) (by decide) (by decide) ha
  rw [← isUnit_map_iff a.evalOs, ← Scheme.pt.eval_def, eval_partial,
      partial_aff_Y _ _ _ (C.self_eval ha)]
  exact (C.two_eval (C.space.π.pt a)).mul hy.isUnit

lemma chart_y (a : C.space.X.pt K) (ha : a.support ∈ C.aff) (hy : a.eval C.y = 0) :
    C.space.π.Chart a.support (fun _ : Unit => C.y _) := by
  apply C.chart _ 2 1 0 (by decide) (by decide) (by decide) ha
  rw [← isUnit_map_iff a.evalOs, ← Scheme.pt.eval_def, eval_partial,
      partial_aff_X _ _ _ (C.self_eval ha)]
  exact (nonsing _ _ _ _ (C.cubic_eval ha) (C.disc_eval _).ne_zero hy).isUnit

lemma exists_chart (x : C.space.X) :
    ∃ z : Unit → _, C.space.π.Chart x z := by
  let a := (C.space.X.ptOs x).map (IsLocalRing.residue _)
  have h : a.support = x := (Scheme.pt.support_map ..).trans (Scheme.pt.support_ptOs ..)
  rw [← h]
  by_cases ha : a.support ∈ C.aff
  · by_cases hy : a.eval C.y = 0
    · exact ⟨_, C.chart_y a ha hy⟩
    · exact ⟨_, C.chart_x a ha hy⟩
  · rw [C.inf_of_not_mem a ha]
    exact ⟨_, C.chart_inf _⟩

instance : Smooth C.space.π :=
  Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x => (C.exists_chart x).choose_spec.smoothAt

lemma rdim (x : C.space.X) : C.space.π.rdim x = 1 := by
  obtain ⟨_, h⟩ := C.exists_chart x
  simpa using h.rdim

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic
