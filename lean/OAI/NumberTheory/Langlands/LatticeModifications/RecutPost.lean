module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed
public import OAI.NumberTheory.Langlands.LatticeModifications.Vertex

/-! # Frames by their post coordinates

On a nonempty wheel, reconstruct framing from cyclic edge data; this
is natural under recutting. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Gauge Profile

variable {n : ℕ} {E : Type} {P : Profile n E} {θ : Equiv.Perm E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {F : A ≃+* A} {G : R ≃+* R} {D : Tags P A R}

namespace Tags

/-- Identify fixed Frobenius automorphisms on both rings. -/
structure Uses (D : Tags P A R) (θ : Equiv.Perm E) (F : A ≃+* A) (G : R ≃+* R) : Prop where
  perm : D.perm = θ
  base : D.frobA = F.toRingHom
  up : D.frob = G.toRingHom

namespace Uses

variable (h : D.Uses θ F G)
include h

lemma comm (a : A) : algebraMap A R (F a) = G (algebraMap A R a) := by
  change algebraMap A R (F.toRingHom _) = G.toRingHom _
  rw [← h.base,← h.up,D.frob_algebraMap]

lemma map_wind (k : ℤ) (x : Gauge n E A) :
    map (algebraMap A R) (wind θ F k x) =
      wind θ G k (map (algebraMap A R) x) :=
  Gauge.map_wind _ _ _ _ h.comm _ _

lemma wind_one : wind θ G 1 = D.F := by rw [Gauge.wind_one, ← h.up,← h.perm]

end Uses

namespace Framed

/-- The cyclic step recurrence. -/
def Recurs (D : Tags P A R) (θ : Equiv.Perm E) (F : A ≃+* A) (G : R ≃+* R)
    (v : P.VertexData A) (b : P.Leg → Gauge n E R) : Prop :=
  ∀ i, b i = wind θ G (wrap i) (b (rest i)) *
    map (algebraMap A R) (v.combined θ F i) *
    (P.step (.inl i)).diag (D.z (.inl i))

variable (h : D.Uses θ F G)

include h in
lemma recurs_iff (v : P.VertexData A) (l : P.Vertex → Gauge n E R) (c : Gauge n E R)
    (h0 : l 0 = D.F c) (he : c = l (Fin.last _) * map (algebraMap A R) v.last) :
    Recurs D θ F G v (fun i => l i.succ) ↔
      ∀ i : P.Leg, l i.succ = l i.castSucc * map (algebraMap A R) (v.before (.inl i)) *
      (P.step (.inl i)).diag (D.z (.inl i)) := by
  refine forall_congr' fun i => ?_
  change (l i.succ = _ * _ * _) ↔ _
  simp only [VertexData.combined,VertexData.carry,wrap]
  split
  · rename_i hi
    have ez : i.castSucc = 0 := Fin.ext hi
    rw [ez,h0,he,rest_start _ hi,map_mul,h.map_wind,h.wind_one,← mul_assoc,map_mul]
  · rename_i hi
    rw [rest_other _ hi, wind_zero,one_mul]

lemma recurs (x : D.Framed) (h : D.Uses θ F G) :
    Recurs D θ F G x.data (fun i => x.post (.inl i)) :=
  (recurs_iff h _ _ _ x.latFrame_zero x.close_eq).2 x.latFrame_succ

include h in
lemma of_recurs (hp : 0 < P.word.length) {v b} (hb : Recurs D θ F G v b) :
    ∃ x : D.Framed, x.data = v ∧ ∀ i, x.post (.inl i) = b i := by
  let j : P.Leg := ⟨P.word.length-1,by omega⟩
  have hj : j.succ = Fin.last _ := by ext; simp [j]; omega
  let c := b j * map (algebraMap A R) v.last
  let l : P.Vertex → Gauge n E R := Fin.cases (D.F c) b
  have he : c = l (Fin.last _) * map (algebraMap A R) v.last := by rw [← hj];rfl
  obtain ⟨x,ex,_,e⟩ := exists_framed v c l rfl ((recurs_iff h v l c rfl he).1 hb) he
  exact ⟨x,ex,fun i => congrFun e i.succ⟩

lemma ext_post_nonempty {x y : D.Framed} (hp : 0 < P.word.length)
    (v : x.data = y.data) (p : ∀ i, x.post (.inl i) = y.post (.inl i)) : x = y := by
  let j : P.Leg := ⟨P.word.length-1,by omega⟩
  have hj : j.succ = Fin.last _ := by ext; simp [j]; omega
  refine Framed.ext v ?_
  rw [x.close_eq,y.close_eq,v,← hj]
  rw [show x.latFrame j.succ = _ from p j]
  rfl

end Framed
end Tags

namespace Profile.Wheel

structure StepData (r : P.Wheel θ) (F : A ≃+* A) (G : R ≃+* R)
    (D : Tags P A R) (D' : Tags r.dst A R) : Prop where
  pos : 0 < P.word.length
  uses : D.Uses θ F G
  uses' : D'.Uses θ F G
  leg : ∀ i, D'.tag (.inl (r.e i)) = (F ^ r.k i) (D.tag (.inl i))
  aux : ∀ j, D'.tag (.inr j) = D.tag (.inr j)

variable {r : P.Wheel θ} {D' : Tags r.dst A R}

namespace StepData

variable (h : r.StepData F G D D')

include h

lemma pos' : 0 < r.dst.word.length := r.len ▸ h.pos

lemma symm : r.symm.StepData F G D' D :=
  ⟨h.pos',h.uses',h.uses,fun j => by
    obtain ⟨i,rfl⟩ := r.e.surjective j
    change D.tag (.inl (r.e.symm (r.e i))) =
      (F ^ (- r.k (r.e.symm (r.e i)))) (D'.tag (.inl (r.e i)))
    rw [r.e.symm_apply_apply,h.leg,zpow_neg]
    exact ((F ^ r.k i).symm_apply_apply _).symm,fun i => (h.aux i).symm⟩

lemma diag (i : P.Leg) :
    (r.dst.step (.inl (r.e i))).diag (D'.z (.inl (r.e i))) =
      wind θ G (r.k i) ((P.step (.inl i)).diag (D.z (.inl i))) := by
  have z : D'.z (.inl (r.e i)) =
      Units.map (G^r.k i).toRingHom.toMonoidHom (D.z (.inl i)) := by
    apply Units.ext
    change algebraMap A R _ = (G^r.k i) (algebraMap A R _)
    rw [h.leg]
    exact map_zpow_aux F G (algebraMap A R) h.uses.comm _ _
  rw [r.step_eq,z,wind,Step.shift_diag]

lemma hasFrame (x : D.Framed) :
    ∃ y : D'.Framed, y.data = r.vertex F x.data ∧
      ∀ i, y.post (.inl (r.e i)) = wind θ G (r.k i) (x.post (.inl i)) := by
  let b (j : r.dst.Leg) := wind θ G (r.k (r.e.symm j)) (x.post (.inl (r.e.symm j)))
  have hb i : b (r.e i) = wind θ G (r.k i) (x.post (.inl i)) := by dsimp [b]; rw [r.e.symm_apply_apply]
  have c : Tags.Framed.Recurs D' θ F G (r.vertex F x.data) b := by
    intro j
    obtain ⟨i,rfl⟩ := r.e.surjective j
    rw [hb,←r.e_rest,hb,r.combined_vertex,h.diag,h.uses.map_wind,←wind_add,
      ← r.cocycle,wind_add, ←map_mul,←map_mul]
    exact congrArg _ (x.recurs h.uses i)
  obtain ⟨y,e,hy⟩ := Tags.Framed.of_recurs h.uses' h.pos' c
  exact ⟨y,e,fun i => (hy _).trans (hb i)⟩

def framed (h : r.StepData F G D D') (x : D.Framed) := (h.hasFrame x).choose

lemma data (x) : (h.framed x).data = r.vertex F x.data := (h.hasFrame x).choose_spec.1

lemma post (x) (i) :
    (h.framed x).post (.inl (r.e i)) = wind θ G (r.k i) (x.post (.inl i)) :=
  (h.hasFrame x).choose_spec.2 _

lemma symm_post (x) (i) :
    (h.symm.framed x).post (.inl i) = wind θ G (-r.k i) (x.post (.inl (r.e i))) := by
  have e := h.symm.post x (r.e i)
  change _ = wind θ G (-r.k (r.e.symm (r.e i))) _ at e
  change (h.symm.framed x).post (.inl (r.e.symm (r.e i))) = _ at e
  rwa [r.e.symm_apply_apply] at e

lemma post_aux (x) (i) :
    (h.framed x).post (.inr i) = x.post (.inr i) := by
  have z : D'.z (.inr i) = D.z (.inr i) :=
    Units.ext (congrArg (algebraMap A R) (h.aux i))
  rw [Tags.Framed.post,Tags.Framed.post,Tags.Framed.auxFrame_eq,
    Tags.Framed.auxFrame_eq,z,h.data]
  rfl

lemma symm_post_aux (x) (i) :
    (h.symm.framed x).post (.inr i) = x.post (.inr i) := h.symm.post_aux x i

lemma left (x) : h.symm.framed (h.framed x) = x := by
  apply Tags.Framed.ext_post_nonempty h.pos
  · rw [h.symm.data,h.data]
    exact r.vertex_left ..
  · intro i
    rw [h.symm_post,h.post,wind_unwind]

lemma right (x) : h.framed (h.symm.framed x) = x := by
  apply Tags.Framed.ext_post_nonempty h.pos'
  · rw [h.data,h.symm.data]
    exact r.vertex_right ..
  · intro j
    obtain ⟨i,rfl⟩ := r.e.surjective j
    rw [h.post,h.symm_post,unwind_wind]

end StepData

end Profile.Wheel

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Gauge Profile

variable {n : ℕ} {E : Type} {P : Profile n E} {θ : Equiv.Perm E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {F : A ≃+* A} {G : R ≃+* R} {D : Tags P A R}

lemma Tags.Uses.twist_injective (h : D.Uses θ F G) : Function.Injective D.twist := by
  intro x y e
  obtain ⟨x,rfl⟩ := Coset.mk_surjective x
  obtain ⟨y,rfl⟩ := Coset.mk_surjective y
  rw [D.twist_mk,D.twist_mk,← h.wind_one,Coset.mk_eq_mk] at e
  obtain ⟨a,ha⟩ := e
  have b := congrArg (wind θ G (-1)) ha
  rw [map_mul,wind_unwind,wind_unwind,← h.map_wind] at b
  exact Coset.mk_eq_mk.mpr ⟨_,b⟩

lemma Tags.Framed.prev_of_post (x : D.Framed) (i : P.Panel) :
    x.string.prev i = Coset.mk A (x.post i * ((P.step i).diag (D.z i))⁻¹) := by
  rw [string_prev,post_eq,mul_inv_cancel_right,Coset.mk_mul_map]

namespace Profile.Wheel.StepData

variable {r : P.Wheel θ} {D' : Tags r.dst A R}
  (h : r.StepData F G D D')

open Tags.Framed

lemma steady (x) (i : P.Leg) (k : r.k i = 0) :
    (h.framed x).string.prev (.inl (r.e i)) = x.string.prev (.inl i) ∧
    (h.framed x).string.post (.inl (r.e i)) = x.string.post (.inl i) := by
  rw [prev_of_post,prev_of_post,string_post,string_post,h.post,h.diag,k,wind_zero,wind_zero]
  exact ⟨rfl,rfl⟩

lemma one (x) (i : P.Leg) (k : r.k i = 1) :
    (h.framed x).string.prev (.inl (r.e i)) = D.twist (x.string.prev (.inl i)) ∧
    (h.framed x).string.post (.inl (r.e i)) = D.twist (x.string.post (.inl i)) := by
  rw [prev_of_post,prev_of_post,string_post,string_post,h.post,h.diag,k,h.uses.wind_one,
    D.twist_mk,map_mul,map_inv]
  exact ⟨rfl,rfl⟩

end Profile.Wheel.StepData

end OAI.NumberTheory.Langlands.LatticeModifications
