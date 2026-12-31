module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halo

/-!
## Cyclic frames for full raw matrices

As travel frames after every leg, with initial frame adjusted using
the final change of coordinates. Moving some suffix to the front
transforms the sequence explicitly.
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Profile Gauge _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} (S : Shape R) {A B : R.Alg} (x : S.atlas ⊤ A) (i : R.I)

def heel : R.RatGauge A := map (R.jetRat A) (x i).last

def cyclic (j : ℕ) : R.RatGauge A :=
  if j = 0 ∧ 0 < (S.profile i).word.length then (R.ratF A (S.heel x i))⁻¹
  else if h : j < (S.profile i).word.length + 1 then
    (VertexData.map (R.jetRat A) (x i)).travel (fun _ => Laurent.pu ..) ⟨j,h⟩ else 1

lemma cyclic_zero (h : 0 < (S.profile i).word.length) :
    S.cyclic x i 0 = (R.ratF A (S.heel x i))⁻¹ := ite_eq_left ⟨rfl,h⟩

lemma cyclic_travel (j : (S.profile i).Vertex) (h : ¬ (j.val = 0 ∧ 0 < (S.profile i).word.length)) :
    S.cyclic x i j.val =
      (VertexData.map (R.jetRat A) (x i)).travel (fun _ => Laurent.pu ..) j := by
  rw [cyclic, ite_eq_right h, dite_eq_left j.isLt]

lemma cyclic_travel_succ (j : (S.profile i).Leg) :
    S.cyclic x i (j.val + 1) =
      (VertexData.map (R.jetRat A) (x i)).travel (fun _ => Laurent.pu ..) j.succ :=
  S.cyclic_travel x i j.succ (by simp)

lemma cyclic_idle (h : (S.profile i).word.length = 0) :
    S.cyclic x i 0 = 1 := S.cyclic_travel x i 0 (by omega)

lemma cyclic_trip :
    S.cyclic x i (S.profile i).word.length * S.heel x i = S.trip x i :=
  congrArg (· * _) (S.cyclic_travel x i (Fin.last _) (by simp))

def pivot (m : ℕ) := S.cyclic x i m * S.heel x i

/-- Change back to the standard lattice after advancing suffix `[m,n)`. -/
def kick (m : ℕ) := (S.pivot x i m)⁻¹ * S.trip x i

lemma kick_end : S.kick x i (S.profile i).word.length = 1 := by
  rw [kick, pivot, cyclic_trip, inv_mul_cancel]

lemma map_heel (f : A ⟶ B) :
    R.ratMap f (S.heel x i) = S.heel ((S.atlas ⊤).map f x) i :=
  congrArg (fun z => map z (x i).last) (R.map_jetRat f)

lemma map_cyclic (f : A ⟶ B) (j : ℕ) :
    R.ratMap f (S.cyclic x i j) = S.cyclic ((S.atlas ⊤).map f x) i j := by
  unfold cyclic
  split
  · rw [map_inv,R.ratMap_F,map_heel]
  split
  · rw [Ground.ratMap, VertexData.map_travel]
    congr 1
    · exact congrArg (fun z => VertexData.map z (x i)) (R.map_jetRat f)
    · exact funext fun _ => Units.ext (map_natCast (Laurent.map (p := R.p) f.hom.toRingHom) R.p)
  · rw [map_one]

lemma map_kick (f : A ⟶ B) (m : ℕ) :
    R.ratMap f (S.kick x i m) = S.kick ((S.atlas ⊤).map f x) i m := by
  rw [kick,pivot,map_mul,map_inv,map_mul,map_cyclic,map_heel,map_trip]
  rfl

def tick (j : (S.profile i).Leg) : R.RatGauge A :=
  map (R.jetRat A) ((x i).combined R.σ (R.psi ⊤ A) j) *
    ((S.profile i).step (.inl j)).diag (Laurent.pu ..)

lemma jetRat_wind (R : Roster) {A : R.Alg} (v : Gauge R.n R.E (R.Jet ⊤ A)) :
    map (R.jetRat A) (wind R.σ (R.psi ⊤ A) 1 v) =
      R.ratF A (map (R.jetRat A) v) := by
  rw [wind_one]
  exact congrArg (fun z => shiftMap R.σ z v) (R.jetRat_twist A)

lemma tick_eq (j : (S.profile i).Leg) :
    S.cyclic x i (j.val + 1) = S.cyclic x i j.val * S.tick x i j := by
  rw [cyclic_travel_succ,VertexData.travel_succ, tick,
    VertexData.combined,VertexData.carry]
  split
  case isTrue hj =>
    rw [hj,show j.castSucc = 0 from Fin.ext hj, VertexData.travel_zero,
        cyclic_zero _ _ _ (by omega),map_mul,jetRat_wind]
    simp only [heel,mul_assoc,inv_mul_cancel_left,one_mul]
    rfl
  case isFalse hj =>
    rw [one_mul,←cyclic_travel _ _ _ _ (fun h => hj h.1)]
    rfl

namespace Rotor

variable {S i} (r : S.Rotor) {u v : List (Step R.n R.E)}
    (h : (r.wheel i).Ahead u v)

lemma tick_prefix (j : (S.profile i).Leg) (hj : (r.wheel i).k j = 0) :
    r.dst.tick ((r.matrix ⊤).app x) i ((r.wheel i).e j) =
      S.tick x i j := by
  unfold tick
  rw [show (r.matrix ⊤).app x i = (r.wheel i).vertex _ (x i) from rfl,
      Wheel.combined_vertex,(r.wheel i).step_eq,hj,wind_zero,zpow_zero]
  rfl

lemma tick_suffix (j : (S.profile i).Leg) (hj : (r.wheel i).k j = 1) :
    r.dst.tick ((r.matrix ⊤).app x) i ((r.wheel i).e j) =
      R.ratF A (S.tick x i j) := by
  unfold tick
  rw [show (r.matrix ⊤).app x i = (r.wheel i).vertex _ (x i) from rfl,
      Wheel.combined_vertex,(r.wheel i).step_eq,hj,jetRat_wind,zpow_one,map_mul]
  congr 1
  rw [Ground.ratF, Step.shift_diag]
  congr 1
  exact Units.ext (map_natCast (Laurent.map (pfrob _ R.p)) R.p).symm

lemma dst_len (i) : (r.dst.profile i).word.length = (S.profile i).word.length :=
  (r.wheel i).len.symm

lemma heel_matrix (i) : r.dst.heel ((r.matrix ⊤).app x) i = S.heel x i := rfl

variable {r}
include h

lemma src_len : (S.profile i).word.length = u.length + v.length := by
  rw [h.src,List.length_append]

lemma cyclic_suffix (hp : 0 < (S.profile i).word.length) (b) (hb : b ≤ v.length) :
    r.dst.cyclic ((r.matrix ⊤).app x) i b =
      R.ratF A (S.kick x i u.length *
        ((S.trip x i)⁻¹ * S.cyclic x i (u.length + b))) := by
  induction b with
  | zero =>
    rw [cyclic_zero _ _ _ (by rwa [dst_len]),heel_matrix,
      Nat.add_zero,kick,mul_assoc,mul_inv_cancel_left,
      pivot,mul_inv_rev,inv_mul_cancel_right,map_inv]
  | succ b ih =>
    let j : (S.profile i).Leg := ⟨u.length+b,by rw [src_len h]; omega⟩
    have hj : j.val = u.length + b := rfl
    have w := h.shift j
    rw [ite_eq_right (by omega)] at w
    obtain ⟨h1,h2⟩ := w
    have h1 : ((r.wheel i).e j).val = b := by omega
    have ha := r.dst.tick_eq ((r.matrix ⊤).app x) i ((r.wheel i).e j)
    rw [h1,ih (by omega),tick_suffix _ _ _ h2,←map_mul,
      mul_assoc,mul_assoc,←hj,←tick_eq] at ha
    exact ha

lemma cyclic_prefix (a) (ha : a ≤ u.length) :
    r.dst.cyclic ((r.matrix ⊤).app x) i (v.length + a) =
      R.ratF A (S.kick x i u.length) * S.cyclic x i a := by
  induction a with
  | zero =>
    rw [Nat.add_zero]
    rcases Nat.eq_zero_or_pos (S.profile i).word.length with he|hp
    · have := src_len h
      rw [show v.length = 0 by omega, cyclic_idle _ _ _ he,cyclic_idle _ _ _ (by rwa [dst_len]),
          show u.length = (S.profile i).word.length by omega,kick_end,map_one,mul_one]
    rw [cyclic_suffix x h hp _ le_rfl,←src_len h,←cyclic_trip,mul_inv_rev,
        inv_mul_cancel_right,map_mul,map_inv,cyclic_zero _ _ _ hp]
  | succ a ih =>
    let j : (S.profile i).Leg := ⟨a,by rw [src_len h]; omega⟩
    have w := h.shift j
    rw [ite_eq_left (show j.val < u.length from ha)] at w
    have hk := r.dst.tick_eq ((r.matrix ⊤).app x) i ((r.wheel i).e j)
    rw [w.1,tick_prefix _ _ _ w.2] at hk
    exact hk.trans ((congrArg (· * _) (ih (by omega))).trans
      ((mul_assoc ..).trans (congrArg (_ * ·) (S.tick_eq x i j).symm)))

lemma trip_kick :
    r.dst.trip ((r.matrix ⊤).app x) i =
      R.ratF A (S.kick x i u.length) * S.trip x i * (S.kick x i u.length)⁻¹ := by
  rw [← r.dst.cyclic_trip,dst_len,src_len h,Nat.add_comm,
    cyclic_prefix x h _ le_rfl,heel_matrix,mul_assoc,mul_assoc]
  congr 1
  rw [kick,mul_inv_rev,inv_inv,mul_inv_cancel_left]
  rfl

/-- Where the new last leg comes from. -/
lemma penultimate (hp : 0 < (S.profile i).word.length) :
    ∃ j : (S.profile i).Leg,
      ((r.wheel i).e j).val + 1 = (r.dst.profile i).word.length ∧
      (((r.wheel i).k j = 0 ∧ j.val + 1 = u.length) ∨
       ((r.wheel i).k j = 1 ∧ j.val + 1 = (S.profile i).word.length ∧ u.length = 0)) := by
  obtain ⟨j,hj⟩ := (r.wheel i).e.surjective
    (⟨(r.dst.profile i).word.length-1,by change _ < (r.dst.profile i).word.length; rw [dst_len];omega⟩)
  have e : ((r.wheel i).e j).val + 1 = (r.dst.profile i).word.length := by
    rw [hj]; simp; rw [dst_len]; omega
  refine ⟨j,e,?_⟩
  have _ed := e.trans (r.dst_len i)
  have t := src_len h
  have w := h.shift j
  split at w
  · exact .inl ⟨w.2, by omega⟩
  · exact .inr ⟨w.2, by omega, by omega⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

/-! ## Kicks under actor and badge rotation -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Profile Gauge _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {A : R.Alg} {i : R.I}

def Actor.posts (a : S.Actor ⊤ A) (i) (j : (S.profile i).Leg) : R.RatGauge A :=
  Gauge.map (R.jetRat A) ((a i).1 (.inl j)).2

namespace Actor.Fits
variable {a : S.Actor ⊤ A} (h : a.Fits 0) (x : S.atlas ⊤ A)

private lemma post_image {n : ℕ} {E : Type} {P : Profile n E}
    {U V : Type} [CommRing U] [CommRing V] (f : U →+* V) {t : P.Panel → U}
    (z : P.Panel → Vˣ) (e : ∀ j, f (t j) = (z j).val)
    (F : Gauge n E U →* Gauge n E U)
    (F' : Gauge n E V →* Gauge n E V)
    (hF : ∀ g, Gauge.map f (F g) = F' (Gauge.map f g))
    (a : P.Actors t) (x : P.VertexData U) (j : P.Leg) :
    (VertexData.map f (a.act F x)).travel z j.succ *
        Gauge.map f (a.edge (.inl j)).val.2 =
      F' (Gauge.map f a.close) * (VertexData.map f x).travel z j.succ := by
  rw [Actors.map_act F f e F' hF]
  exact Actors.travel_act F' z (fun _ => rfl) (Actors.map f e a) _ j.succ

lemma cyclic_act (j : (S.profile i).Leg) :
    S.cyclic (h.act x) i (j.val+1) * a.posts i j =
      R.ratF A (close i a) * S.cyclic x i (j.val+1) := by
  rw [cyclic_travel_succ,cyclic_travel_succ]
  let ai := Changes.Fit.actor h i
  have e : ∀ j, R.jetRat A (S.tags ⊤ 0 ⟨i,j⟩) = (R.p : Laurent R.p A) :=
    fun _ => R.jetRat_tag_zero
  have hF : ∀ g, Gauge.map (R.jetRat A) (twist R ⊤ A g) =
      R.ratF A (Gauge.map (R.jetRat A) g) :=
    fun g => congrArg (fun z => shiftMap R.σ z g) (R.jetRat_twist A)
  exact post_image _ (fun _ => Laurent.pu ..) e _ _ hF ai (x i) j

lemma heel_act {j : (S.profile i).Leg} (hj : j.val+1 = (S.profile i).word.length) :
    S.heel (h.act x) i * close i a = a.posts i j * S.heel x i := by
  apply mul_left_cancel (a := S.cyclic (h.act x) i (j.val+1))
  conv_rhs => rw [←mul_assoc,h.cyclic_act,mul_assoc]
  rw [hj,←mul_assoc,cyclic_trip,cyclic_trip]
  exact h.trip_act ..

end Actor.Fits

namespace Rotor
open Actor (close)

variable {r : S.Rotor} {u v : List (Step R.n R.E)} (d : (r.wheel i).Ahead u v)

section Actor

variable {a : S.Actor ⊤ A} (h : a.Fits 0) (x : S.atlas ⊤ A)

lemma actor_posts (j : (S.profile i).Leg) :
    (r.actor x a).posts i ((r.wheel i).e j) =
      map (R.jetRat A)
        (wind R.σ (R.psi ⊤ A) ((r.wheel i).k j) ((a i).1 (.inl j)).2) := by
  rw [Actor.posts,
      show (r.actor x a i).1 = (r.wheel i).flank (R.psi ..) (a i).1 from rfl,
      Wheel.flank_leg]

include d

lemma pivot_act :
    S.pivot (h.act x) i u.length * close i (r.actor x a) =
      R.ratF A (close i a) * S.pivot x i u.length := by
  rcases Nat.eq_zero_or_pos (S.profile i).word.length with he|hp
  · have hw := src_len d
    have hc : close i (r.actor x a) = close i a :=
      congrArg (map (R.jetRat A)) ((r.wheel i).snd_arrow_empty _ he (x i) (a i))
    rw [show u.length = (S.profile i).word.length by omega,hc,pivot,pivot,
      cyclic_trip,cyclic_trip,h.trip_act]
  obtain ⟨j,hj,hs⟩ := penultimate d hp
  have hx := (r.zero_fits h x).heel_act ((r.matrix ⊤).app x) hj
  rw [←matrix_zero _ h,heel_matrix,heel_matrix] at hx
  rw [pivot,pivot,mul_assoc,hx,←mul_assoc,←mul_assoc]
  congr 1
  rcases hs with ⟨hk,hu⟩ | ⟨hk,hl,hu⟩
  · rw [←hu,actor_posts,hk,wind_zero]
    exact h.cyclic_act ..
  · rw [hu,cyclic_zero _ _ _ hp,cyclic_zero _ _ _ hp,actor_posts,hk,jetRat_wind]
    change _ * R.ratF A (a.posts i j) = _
    rw [inv_mul_eq_iff_eq_mul,←mul_assoc,←map_mul,h.heel_act x hl,map_mul,mul_inv_cancel_right]

lemma kick_act :
    S.kick (h.act x) i u.length * close i a =
      close i (r.actor x a) * S.kick x i u.length := by
  rw [kick,mul_assoc,h.trip_act,inv_mul_eq_iff_eq_mul,
    ←mul_assoc,pivot_act d,mul_assoc,kick,mul_inv_cancel_left]

end Actor

section Badge

variable {b : Badge S A} {c : Badge r.dst A}

lemma close_via_posts (b : Badge S A) {j : (S.profile i).Leg}
    (hj : j.val+1 = (S.profile i).word.length) :
    b.g i = b.posts i j * S.heel b.data i := by
  rw [Badge.posts,mul_assoc,←cyclic_travel_succ,hj,cyclic_trip]
  exact b.mark i

include d

lemma Halo.pivot (h : r.Halo c b) :
    c.g i = R.ratF A (b.g i) * S.pivot b.data i u.length := by
  rcases Nat.eq_zero_or_pos (S.profile i).word.length with he|hp
  · have := src_len d
    rw [h.idle i he,show u.length = (S.profile i).word.length by omega,Shape.pivot,cyclic_trip]
    exact b.mark i
  obtain ⟨j,hj,hs⟩ := penultimate d hp
  rw [close_via_posts c hj,h.matrix,heel_matrix,Shape.pivot,←mul_assoc]
  congr 1
  rcases hs with ⟨hk,hu⟩ | ⟨hk,hl,hu⟩
  · rw [← hu,h.steady _ _ hk,Badge.posts,cyclic_travel_succ]
  · rw [hu,cyclic_zero _ _ _ hp,h.turn _ _ hk,close_via_posts b hl,
      map_mul,mul_inv_cancel_right]

lemma Halo.kick (h : r.Halo c b) :
    S.kick b.data i u.length = (c.g i)⁻¹ * b.g i := by
  rw [eq_inv_mul_iff_mul_eq,h.pivot d,Shape.kick,mul_assoc,mul_inv_cancel_left]
  exact (b.mark i).symm

end Badge

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
