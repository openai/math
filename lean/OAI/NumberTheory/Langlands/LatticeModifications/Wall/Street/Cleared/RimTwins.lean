module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Coin
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Twins

/-!
# Boundary frames are controlled with loss of a single tag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {z : A} {y : B} {x : P.VertexData A}

namespace Cleared

variable {x' : P.VertexData A} (h : Cleared a z x) (h' : Cleared a z x')
    (p k : ℕ) (hz : z ∣ (p : A)^k)
    (hx : VertexData.map (cut p (k+k) A).pay x = VertexData.map (cut p (k+k) A).pay x')

include h h' hz hx

private lemma doubled :
    ∃ (B : Type) (_ : CommRing B) (f g : B →+* A) (y : B) (u : P.VertexData B),
      Cleared a y u ∧ f y = z ∧ g y = z ∧
      VertexData.map f u = x ∧ VertexData.map g u = x' ∧
      (cut p k A).pay.comp f = (cut p k A).pay.comp g := by
  let t := cut p k A
  let q := cut p (k+k) A
  have xy : VertexData.map t.pay x = VertexData.map t.pay x' := by
    have zero : t.pay ((p : A)^(k+k)) = 0 :=
      (t.ker _).mpr (by rw [pow_add]; exact dvd_mul_right ..)
    have comp : (q.lift t.pay zero).comp q.pay = t.pay := RingHom.ext (q.lift_pay _ zero)
    rw [← comp, vertex_comp, vertex_comp, hx]
  obtain ⟨B,_,f,g,r⟩ := twins t.pay
  obtain ⟨y,fy,gy⟩ := r.pair z z rfl
  obtain ⟨u,fu,gu⟩ := r.vertex x x' xy
  refine ⟨B,_,f,g,y,u,⟨r.reg (fy.symm ▸ h.reg) (gy.symm ▸ h.reg),?_⟩,fy,gy,fu,gu,r.square⟩
  intro b i j
  obtain ⟨l,hl⟩ := h.dvd b i j
  obtain ⟨m,hm⟩ := h'.dvd b i j
  have dif : z * (p : A)^k ∣ z*l - z*m := by
    apply dvd_trans (b := (p : A)^(k+k)) (by rw [pow_add]; exact mul_dvd_mul_right hz _)
    rw [← q.pay_eq, ← hl, ← hm]
    have e : q.pay.mapMatrix (b.val.test z x.input) = q.pay.mapMatrix (b.val.test z x'.input) := by
      rw [b.val.map_test, b.val.map_test, ← VertexData.input_map, ← VertexData.input_map, hx]
    exact congrArg (fun a => a i j) e
  have eq : t.pay l = t.pay m := by
    obtain ⟨d,hd⟩ := dif
    exact (t.pay_eq _ _).mpr ⟨d,h.reg.1 (by beta_reduce; rw [mul_sub, hd, mul_assoc])⟩
  obtain ⟨v,fv,gv⟩ := r.pair l m eq
  refine ⟨v,r.ext ?_ ?_⟩
  · change f.mapMatrix (b.val.test y u.input) i j = _
    rw [map_mul, b.val.map_test, fy, ← VertexData.input_map, fu, fv, hl]
  · change g.mapMatrix (b.val.test y u.input) i j = _
    rw [map_mul, b.val.map_test, gy, ← VertexData.input_map, gu, gv, hm]

lemma near_tally :
    Gauge.map (cut p k A).pay h.tally = Gauge.map (cut p k A).pay h'.tally := by
  obtain ⟨B,_,f,g,y,u,r,fy,gy,fu,gu,e⟩ := doubled h h' p k hz hx
  rw [← r.move_tally f h fy fu, ← r.move_tally g h' gy gu, ← Gauge.map_comp_apply, e]
  rfl

lemma near_rim (e : E) (v : P.Vertex) (hv) :
    send (cut p k A).pay (h.rim e v hv) = send (cut p k A).pay (h'.rim e v hv) := by
  obtain ⟨B,_,f,g,y,u,r,fy,gy,fu,gu,E⟩ := doubled h h' p k hz hx
  rw [← r.move_rim _ _ _ f h fy fu, ← r.move_rim _ _ _ g h' gy gu, ← send_comp, E]
  rfl

lemma near_data :
    VertexData.map (cut p k A).pay x = VertexData.map (cut p k A).pay x' := by
  obtain ⟨B,_,f,g,y,u,r,fy,gy,fu,gu,e⟩ := doubled h h' p k hz hx
  rw [← fu, ← gu, ← vertex_comp, e]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared
