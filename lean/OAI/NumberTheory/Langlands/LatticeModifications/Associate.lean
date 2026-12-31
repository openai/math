module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

/-!
# Associated tags

For two sequences of tags differing by specified unit factors,
there are canonical equivalences of strings, and of framed strings.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

section

variable {n : ℕ} {E R : Type} [CommRing R] (s : Step n E)

lemma Step.diag_mul (u v : Rˣ) :
    s.diag (u*v) = s.diag u * s.diag v := by
  unfold Step.diag
  split
  · rw [map_mul]
  · rw [mul_comm u v,map_mul,mul_inv_rev]

lemma Step.diag_inv (u : Rˣ) : s.diag u⁻¹ = (s.diag u)⁻¹ := by
  unfold Step.diag; split <;> simp

end

namespace Tags

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {D D' : Tags P A R}

/-- Unit factors relating two sequences of tags (Frobenius action fixed). -/
@[ext]
structure Associate (D D' : Tags P A R) where
  factor : P.Panel → Aˣ
  tag_eq : ∀ i, D'.tag i = D.tag i * (factor i).val
  sameF : D.F = D'.F

namespace Associate

def symm (a : Associate D D') : Associate D' D where
  factor i := (a.factor i)⁻¹
  tag_eq i := by rw [a.tag_eq, mul_assoc, Units.mul_inv, mul_one]
  sameF := a.sameF.symm

variable (a : Associate D D')

@[simp] lemma factor_symm (i) : a.symm.factor i = (a.factor i)⁻¹ := rfl

@[simp] lemma symm_symm : a.symm.symm = a := Associate.ext (by funext; simp)
include a in
lemma twist : D.twist = D'.twist := by
  funext L
  cases L
  rw [twist_mk, twist_mk, a.sameF]

lemma z (i) : D'.z i = D.z i * Units.map (algebraMap A R).toMonoidHom (a.factor i) :=
  Units.ext (by simp [a.tag_eq])

include a in
lemma modifies (i) {L M} (h : (P.step i).Modifies (A := A) (D.z i) L M) :
    (P.step i).Modifies (D'.z i) L M := by
  obtain ⟨g,rfl,rfl⟩ := h
  refine ⟨g,rfl,?_⟩
  rw [a.z, Step.diag_mul, ← Step.map_diag, ← mul_assoc, Coset.mk_mul_map]

def onString (a : Associate D D') (x : D.String) : D'.String where
  lat := x.lat
  aux := x.aux
  start := by rw [← a.twist]; exact x.start
  leg i := a.modifies _ (x.leg i)
  auxMod i := a.modifies _ (x.auxMod i)

/-- String equivalence with identical underlying cosets. -/
def stringEquiv (a : Associate D D') : D.String ≃ D'.String where
  toFun := a.onString
  invFun := a.symm.onString
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma lat (x : D.String) : (a.stringEquiv x).lat = x.lat := rfl
@[simp] lemma aux (x : D.String) : (a.stringEquiv x).aux = x.aux := rfl

@[simp] lemma stringEquiv_symm : a.stringEquiv.symm = a.symm.stringEquiv := rfl

open Profile

/-- Vertex data correction. -/
def delta (a : Associate D D') : P.VertexData A :=
  (fun i => ((P.step i).diag (a.factor i))⁻¹, 1)
lemma delta_symm : a.symm.delta = a.delta⁻¹ :=
  VertexData.ext
    (fun i => by
      change ((P.step i).diag (a.factor i)⁻¹)⁻¹ = (((P.step i).diag (a.factor i))⁻¹)⁻¹
      rw [Step.diag_inv])
    (inv_one (G := Gauge n E A)).symm

local notation "ι" => algebraMap A R

lemma move (x : P.VertexData A) (i) :
    (VertexData.map ι (x * a.delta)).move D'.z i =
      (VertexData.map ι x).move D.z i := by
  rw [VertexData.move, VertexData.move, VertexData.before_map, VertexData.before_map]
  change Gauge.map ι (x.before i * ((P.step i).diag (a.factor i))⁻¹) * _ = _
  rw [map_mul,map_inv,a.z,mul_comm (D.z _),Step.diag_mul,← Step.map_diag,
    mul_assoc,inv_mul_cancel_left]

lemma travel (x : P.VertexData A) (j) :
    (VertexData.map ι (x * a.delta)).travel D'.z j =
      (VertexData.map ι x).travel D.z j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [VertexData.travel_succ, VertexData.travel_succ, ih, move]

lemma trip (x : P.VertexData A) : D'.trip (x * a.delta) = D.trip x := by
  unfold Tags.trip VertexData.trip
  rw [travel, VertexData.last_map, VertexData.last_map,
    show (x * a.delta).last = x.last from mul_one _]

def onFramed (a : Associate D D') (x : D.Framed) : D'.Framed where
  data := x.data * a.delta
  close := x.close
  lang := by rw [← a.sameF,a.trip]; exact x.lang
/-- Associated frames with identical travel and closing solution. -/
def framedEquiv (a : Associate D D') : D.Framed ≃ D'.Framed where
  toFun := a.onFramed
  invFun := a.symm.onFramed
  left_inv x := Framed.ext (by change x.data * a.delta * a.symm.delta = _; simp [delta_symm]) rfl
  right_inv x :=
    Framed.ext (by change x.data * a.symm.delta * a.delta = _; simp [delta_symm]) rfl

@[simp] lemma framedEquiv_symm : a.framedEquiv.symm = a.symm.framedEquiv :=
  Equiv.ext (fun _ => rfl)

@[simp] lemma data (x : D.Framed) :
    (a.framedEquiv x).data = x.data * a.delta := rfl

@[simp] lemma close (x : D.Framed) : (a.framedEquiv x).close = x.close := rfl

@[simp] lemma latFrame (x : D.Framed) (j) : (a.framedEquiv x).latFrame j = x.latFrame j := by
  rw [Framed.latFrame, Framed.latFrame, data, close, travel, a.sameF]

@[simp] lemma auxFrame (x : D.Framed) (i) : (a.framedEquiv x).auxFrame i = x.auxFrame i :=
  a.move x.data _

@[simp] lemma string (x : D.Framed) :
    (a.framedEquiv x).string = a.stringEquiv x.string :=
  String.ext (by funext; simp [Framed.string_lat]) (by funext; simp [Framed.string_aux])

end Associate
end Tags
end OAI.NumberTheory.Langlands.LatticeModifications
