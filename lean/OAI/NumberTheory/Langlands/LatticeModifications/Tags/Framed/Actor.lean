module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MapFramed

/-!
# The change-of-frames group

In the faithful case the fibers of Framed → String are torsors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

open Profile
open Step.Edge (src dst)

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {D : Tags P A R}

local notation "ι" => algebraMap A R

/-- Adapted incoming frame. -/
def tail (x : D.Framed) (i : P.Panel) : Gauge (P.size i) (P.Factors i) R :=
  x.prev i * Gauge.map ι (x.data.before i)

lemma post_eq_tail (x : D.Framed) (i) :
    x.post i = x.tail i * (P.step i).diag (D.z i) := x.post_eq i

lemma string_tail (x : D.Framed) (i) :
    x.string.prev i = Coset.mk A (x.tail i) := by
  rw [string_prev,tail,Coset.mk_mul_map]

variable (a : P.Actors D.tag)

def actorMap : P.Actors D.tag →* P.Actors (fun i => (D.z i).val) :=
  Actors.map ι (fun _ => rfl)

lemma actorMap_act (v : P.VertexData A) :
    VertexData.map ι (Actors.act D.FA a v) =
      Actors.act D.F (actorMap (D := D) a) (VertexData.map ι v) :=
  Actors.map_act D.FA ι (fun i => (D.z_val i).symm) D.F (fun g => (D.F_map g).symm) a v

lemma trip_act (v : P.VertexData A) :
    D.trip (Actors.act D.FA a v) * Gauge.map ι a.close =
      D.F (Gauge.map ι a.close) * D.trip v := by
  rw [trip, actorMap_act]
  exact Actors.trip_act D.F D.z (fun _ => rfl) (actorMap a) _

/-- Left action of the vertex actor. -/
def act (a : P.Actors D.tag) (x : D.Framed) : D.Framed where
  data := Actors.act D.FA a x.data
  close := x.close * (Gauge.map ι a.close)⁻¹
  lang := by
    apply mul_right_cancel (b := Gauge.map ι a.close)
    rw [inv_mul_cancel_right, mul_assoc,trip_act,map_mul,map_inv,mul_assoc,
      inv_mul_cancel_left]
    exact x.lang

variable (x : D.Framed)

lemma data_act : (x.act a).data = Actors.act D.FA a x.data := rfl

lemma close_act : (x.act a).close * Gauge.map ι a.close = x.close :=
  inv_mul_cancel_right _ _

lemma latFrame_act (i) :
    (x.act a).latFrame i * Gauge.map ι (Actors.left D.FA i a) = x.latFrame i := by
  have h : Gauge.map ι (Actors.left D.FA i a) = Actors.left D.F i (actorMap a) :=
    Actors.map_left D.FA ι (fun i => (D.z_val i).symm) D.F (fun g => (D.F_map g).symm) a i
  rw [latFrame,h,data_act,actorMap_act,mul_assoc,Actors.travel_act D.F D.z (fun _ => rfl),
    ← mul_assoc,← map_mul]
  change D.F ((x.act a).close * Gauge.map ι a.close) * _ = _
  rw [close_act]; rfl

lemma post_act (i) :
    (x.act a).post i * Gauge.map ι (dst (a.edge i)) = x.post i := by
  cases i with
  | inl i => exact latFrame_act a x i.succ
  | inr i =>
    rw [post,auxFrame,data_act,actorMap_act]
    exact (Actors.move_act D.F D.z (fun _ => rfl) (actorMap a)
      (VertexData.map ι x.data) (.inr i)).trans (one_mul _)

lemma prev_act (i) :
    (x.act a).prev i * Gauge.map ι (Actors.prev D.FA i a) = x.prev i := by
  cases i with
  | inl i => exact latFrame_act a x i.castSucc
  | inr i => change 1 * Gauge.map ι 1 = 1; rw [map_one,mul_one]

lemma tail_act (i) :
    (x.act a).tail i * Gauge.map ι (src (a.edge i)) = x.tail i := by
  rw [tail,data_act,Actors.before_act,map_mul,map_inv,mul_assoc,inv_mul_cancel_right,
    map_mul,← mul_assoc,prev_act]; rfl

@[simp] lemma string_act : (x.act a).string = x.string := by
  apply String.ext
  · funext j
    rw [string_lat,string_lat,← latFrame_act a x j,Coset.mk_mul_map]
  · funext i
    change Coset.mk A ((x.act a).post (.inr i)) = Coset.mk A (x.post (.inr i))
    rw [← post_act a x,Coset.mk_mul_map]

@[simp] lemma act_one : x.act 1 = x :=
  Framed.ext (Actors.act_one ..)
    (by simpa using (show (x.act 1).close * Gauge.map ι 1 = x.close from close_act 1 x))

lemma act_mul (a b : P.Actors D.tag) (x : D.Framed) :
    x.act (a*b) = (x.act b).act a := by
  apply Framed.ext (Actors.act_mul ..)
  change x.close * (Gauge.map ι (a.close * b.close))⁻¹ =
    x.close * (Gauge.map ι b.close)⁻¹ * (Gauge.map ι a.close)⁻¹
  rw [map_mul,mul_inv_rev,← mul_assoc]

section

variable {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
  {D' : Tags P B S} (f : Hom D D')

lemma map_prev (i) : (map f x).prev i = Gauge.map f.ambient (x.prev i) := by
  cases i
  · exact map_latFrame ..
  · exact (map_one _).symm

lemma map_post (i) : (map f x).post i = Gauge.map f.ambient (x.post i) := by
  cases i
  · exact map_latFrame ..
  · exact map_auxFrame ..

lemma map_tail (i) : (map f x).tail i = Gauge.map f.ambient (x.tail i) := by
  rw [tail,tail,map_prev,map_data,map_mul,VertexData.before_map]
  exact congrArg (_ * ·) (Coset.shiftMap_map _ _ _ f.square _).symm

lemma map_act : map f (x.act a) = (map f x).act (Actors.map f.base f.tag a) := by
  apply Framed.ext (Actors.map_act D.FA f.base f.tag D'.FA f.FA a x.data)
  change Gauge.map f.ambient (x.close * _) =
    _ * (Gauge.map (algebraMap B S) (Gauge.map f.base a.close))⁻¹
  rw [map_mul,map_inv,map_close]
  exact congrArg (_ * ·⁻¹) (Coset.shiftMap_map _ _ _ f.square _)

end

section

variable (hf : Function.Injective (algebraMap A R))
include hf

lemma ext_post {x y : D.Framed} (hp : ∀ i, x.post i = y.post i)
    (hc : x.close = y.close) : x = y := by
  have lat (j) : x.latFrame j = y.latFrame j := by
    cases j using Fin.cases with
    | zero => rw [latFrame_zero,latFrame_zero,hc]
    | succ i => exact hp (.inl i)
  have pv (i) : x.prev i = y.prev i := by
    cases i
    · exact lat _
    · rfl
  apply Framed.ext _ hc
  apply VertexData.ext
  · intro i
    have := hp i
    rw [post_eq,post_eq,pv] at this
    exact Gauge.map_injective hf (mul_left_cancel (mul_right_cancel this))
  · rw [x.close_eq,y.close_eq,lat] at hc
    exact Gauge.map_injective hf (mul_left_cancel hc)

lemma act_injective : Function.Injective (fun a : P.Actors D.tag => x.act a) := by
  intro a b e
  change x.act a = x.act b at e
  apply Actors.ext
  · intro i
    apply Step.Edge.ext
    · apply Gauge.map_injective hf
      apply mul_left_cancel (a := (x.act a).tail i)
      rw [tail_act,e,tail_act]
    · apply Gauge.map_injective hf
      apply mul_left_cancel (a := (x.act a).post i)
      rw [post_act,e,post_act]
  · apply Gauge.map_injective hf
    apply mul_left_cancel (a := (x.act a).close)
    rw [close_act,e,close_act]

lemma exists_act {x y : D.Framed} (h : x.string = y.string) :
    ∃ a : P.Actors D.tag, x.act a = y := by
  have hc : Coset.mk A y.close = Coset.mk A x.close := by
    rw [mk_close,mk_close,← string_lat,← string_lat,h]
  obtain ⟨c,hc⟩ := Coset.mk_eq_mk.mp hc
  have hex (i) : ∃ d : (P.step i).Edge (D.tag i),
      y.post i * Gauge.map ι (dst d) = x.post i := by
    obtain ⟨p,hp⟩ := Coset.mk_eq_mk.mp
      (show Coset.mk A (y.post i) = Coset.mk A (x.post i) by
        rw [← string_post,← string_post,h])
    obtain ⟨t,ht⟩ := Coset.mk_eq_mk.mp
      (show Coset.mk A (y.tail i) = Coset.mk A (x.tail i) by
        rw [← string_tail,← string_tail,h])
    refine ⟨Step.Edge.mk t p ?_,hp⟩
    rw [Step.across_iff_diag_map hf (D.z_val i).symm]
    apply mul_left_cancel (a := y.tail i)
    rw [← mul_assoc, ht, ← mul_assoc, ← post_eq_tail, ← post_eq_tail, hp]
  choose d hd using hex
  let a : P.Actors D.tag := (d,c)
  exact ⟨a, ext_post hf (fun i => mul_right_cancel ((post_act a x i).trans (hd i).symm))
    (mul_right_cancel ((close_act a x).trans hc.symm))⟩

lemma string_eq_iff_act {x y : D.Framed} :
    x.string = y.string ↔ ∃ a : P.Actors D.tag, x.act a = y :=
  ⟨exists_act hf, by rintro ⟨a,rfl⟩; rw [string_act]⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed
