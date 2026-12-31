module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsString
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Vertex

/-!
# Framed strings

These are described by vertex matrices over `A` and one solution of the
closing equation in `R`. They give frames at every vertex.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

open Profile

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  (D : Tags P A R)

local notation "ι" => algebraMap A R

/-- Product of the step matrices, including the final change of frame. -/
def trip (v : P.VertexData A) : Gauge n E R :=
  (VertexData.map ι v).trip D.z

/-- Vertex matrices with closing solution. -/
@[ext] structure Framed where
  data : P.VertexData A
  close : Gauge n E R
  lang : close = D.F close * D.trip data

namespace Framed

variable {D} (x : D.Framed)

/-- Frames at vertices, before vertex changes. -/
def latFrame (j : P.Vertex) : Gauge n E R :=
  D.F x.close * (VertexData.map ι x.data).travel D.z j

@[simp] lemma latFrame_zero :
    x.latFrame 0 = D.F x.close :=
  mul_one _

lemma latFrame_succ (i : P.Leg) :
    x.latFrame i.succ =
      x.latFrame i.castSucc * Gauge.map ι (x.data.before (.inl i)) *
        (P.step (.inl i)).diag (D.z (.inl i)) := by
  rw [latFrame, VertexData.travel_succ, VertexData.move, ← mul_assoc, ← mul_assoc]
  rfl

lemma close_eq :
    x.close = x.latFrame (Fin.last _) * Gauge.map ι x.data.last := by
  rw [latFrame, mul_assoc]
  exact x.lang

/-- Output frames at auxiliary panels. -/
def auxFrame (i : P.Aux) : Gauge (P.dim i + 1) Unit R :=
  (VertexData.map ι x.data).move D.z (.inr i)

lemma auxFrame_eq (i : P.Aux) :
    x.auxFrame i =
      Gauge.map ι (x.data.before (.inr i)) *
        (P.step (.inr i)).diag (D.z (.inr i)) := rfl

def prev : (i : P.Panel) → Gauge (P.size i) (P.Factors i) R
  | .inl i => x.latFrame i.castSucc
  | .inr _ => 1

def post : (i : P.Panel) → Gauge (P.size i) (P.Factors i) R
  | .inl i => x.latFrame i.succ
  | .inr i => x.auxFrame i

lemma post_eq (i : P.Panel) :
    x.post i =
      x.prev i * Gauge.map ι (x.data.before i) * (P.step i).diag (D.z i) := by
  cases i
  · exact x.latFrame_succ _
  · rw [post, prev, one_mul]
    exact x.auxFrame_eq _

lemma mk_close :
    Coset.mk A x.close = Coset.mk A (x.latFrame (Fin.last _)) := by
  rw [x.close_eq, Coset.mk_mul_map]

/-- Forget frames. -/
def string : D.String where
  lat j := Coset.mk A (x.latFrame j)
  aux i := Coset.mk A (x.auxFrame i)
  start := by rw [latFrame_zero, ← mk_close, twist_mk]
  leg i := (Step.modifies_mk ..).mpr ⟨_, congrArg _ (x.latFrame_succ i).symm⟩
  auxMod i := (Step.modifies_mk ..).mpr ⟨_, congrArg _ (x.post_eq (.inr i)).symm⟩

lemma string_lat (j : P.Vertex) :
    x.string.lat j = Coset.mk A (x.latFrame j) := rfl

lemma string_aux (i : P.Aux) :
    x.string.aux i = Coset.mk A (x.auxFrame i) := rfl

lemma string_prev (i : P.Panel) :
    x.string.prev i = Coset.mk A (x.prev i) := by cases i <;> rfl

lemma string_post (i : P.Panel) :
    x.string.post i = Coset.mk A (x.post i) := by cases i <;> rfl

/-- Construction from frames along the path. -/
theorem exists_framed (v : P.VertexData A) (c : Gauge n E R)
    (g : P.Vertex → Gauge n E R)
    (h0 : g 0 = D.F c)
    (hstep : ∀ i : P.Leg, g i.succ =
      g i.castSucc * Gauge.map ι (v.before (.inl i)) *
        (P.step (.inl i)).diag (D.z (.inl i)))
    (hclose : c = g (Fin.last _) * Gauge.map ι v.last) :
    ∃ x : D.Framed, x.data = v ∧ x.close = c ∧ x.latFrame = g := by
  have h (j : P.Vertex) : g j = D.F c * (VertexData.map ι v).travel D.z j := by
    induction j using Fin.induction with
    | zero => rw [h0, VertexData.travel_zero, mul_one]
    | succ i ih =>
      rw [VertexData.travel_succ, VertexData.move, ← mul_assoc, ← ih,
        ← mul_assoc, VertexData.before_map]
      exact hstep _
  have hl : c = D.F c * D.trip v := by
    rw [trip, VertexData.trip, ← mul_assoc, ← h]
    exact hclose
  exact ⟨⟨v, c, hl⟩, rfl, rfl, funext (fun j => (h j).symm)⟩

/-- Lift any string to a framed string with prescribed final basis. -/
theorem exists_of_string (L : D.String) (c : Gauge n E R)
    (hc : Coset.mk A c = L.lat (Fin.last _)) :
    ∃ x : D.Framed, x.string = L ∧ x.close = c := by
  choose s h h' using L.leg
  let g : P.Vertex → Gauge n E R :=
    Fin.cases (D.F c) (fun i => s i * (P.step (.inl i)).diag (D.z (.inl i)))
  have hg (j : P.Vertex) : Coset.mk A (g j) = L.lat j := by
    cases j using Fin.cases with
    | zero => rw [L.start, ← hc]; rfl
    | succ i => exact h' i
  choose a ha using fun i : P.Leg =>
    Coset.mk_eq_mk.mp ((hg i.castSucc).trans (h i).symm)
  obtain ⟨b, hb⟩ := Coset.mk_eq_mk.mp ((hg _).trans hc.symm)
  choose d hd using fun i => (Step.modifies_mk ..).mp (L.auxMod i)
  let v : P.VertexData A := ((fun
    | .inl i => a i
    | .inr i => d i), b)
  obtain ⟨x, hv, hc', hlat⟩ :=
    exists_framed (D := D) v c g rfl
      (fun i => congrArg (· * (P.step (.inl i)).diag _) (ha i).symm)
      hb.symm
  refine ⟨x, String.ext (funext ?_) (funext ?_), hc'⟩
  · intro j
    rw [string_lat, hlat, hg]
  · intro i
    rw [string_aux, auxFrame_eq, hv]
    specialize hd i
    rw [one_mul] at hd
    exact hd

theorem string_surjective :
    Function.Surjective (string : D.Framed → D.String) := by
  intro L
  obtain ⟨c, hc⟩ := Coset.mk_surjective (L.lat (Fin.last _))
  obtain ⟨x, h, _⟩ := exists_of_string L c hc
  exact ⟨x, h⟩

end Framed
end OAI.NumberTheory.Langlands.LatticeModifications.Tags
