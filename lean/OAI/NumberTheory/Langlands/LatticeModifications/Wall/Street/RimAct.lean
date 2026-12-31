module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Rim
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Vault

/-!
# Actor law on boundary frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {z : A} {y : B} {x : P.VertexData A}

lemma related_map {w : List (Step n E)} {x y : Input w A} {g} (h : Input.Related z x y g)
    (f : A →+* B) :
    Input.Related (f z) (x.map f) (y.map f) (fun v => Gauge.map f (g v)) := by
  intro i
  obtain ⟨a,ha,he⟩ := h i
  refine ⟨Gauge.map f a, ?_, ?_⟩
  · rw [Gauge.matrix_map, Gauge.matrix_map]; exact ha.map f
  · simpa only [map_mul] using! congrArg (Gauge.map f) he

variable {x' : P.VertexData A} {g : P.Vertex → Gauge n E A}

lemma related_travel {t : Aˣ} (h : Input.Related t.val x.input x'.input g)
    (v : P.Vertex) :
    x'.travel (fun _ => t) v * g v = g 0 * x.travel (fun _ => t) v := by
  have tx := x.travel_input (fun _ => t) t (fun _ => rfl)
  have ty := x'.travel_input (fun _ => t) t (fun _ => rfl)
  induction v using Fin.induction with
  | zero => simp
  | succ i ih =>
    obtain ⟨a,ha,he⟩ := h i
    rw [Step.across_iff_diag] at ha
    rw [ty i, tx i, mul_assoc, ← ha, ← mul_assoc, mul_assoc _ (x'.input i), he,
      ← mul_assoc _ (g _), ih]
    simp only [mul_assoc]

namespace Cleared

variable (h : Cleared a z x) (h' : Cleared a z x')

lemma rim_rel (rel : Input.Related z x.input x'.input g)
    (e : E) (v : P.Vertex) (hv : a.Boundary e v) :
    h'.rim e v hv * g v e = g 0 e * h.rim e v hv := by
  obtain ⟨B, _, _, t, he, inj,_⟩ := fraction z h.reg
  have r := related_map rel (algebraMap A B)
  rw [he, ← VertexData.input_map, ← VertexData.input_map] at r
  apply send_inj _ inj
  apply mul_left_cancel (a := dial t (fun _ => exponent P.word e v))
  rw [map_mul, map_mul, ← mul_assoc, h'.dial_rim _ _ _ _ _ he,
    ← mul_assoc (dial _ _), ← dial_comm, mul_assoc, h.dial_rim _ _ _ _ _ he]
  exact congrFun (related_travel r v) e

lemma tally_rel (rel : Input.Related z x.input x'.input g)
    {c : Gauge n E A} (last : x'.last * c = g (Fin.last _) * x.last) :
    h'.tally * c = g 0 * h.tally := by
  funext e
  rw [Pi.mul_apply, Pi.mul_apply]
  unfold tally
  rw [mul_assoc, ← Pi.mul_apply, last, Pi.mul_apply, ← mul_assoc, h.rim_rel h' rel, mul_assoc]

lemma tally_act {t : P.Panel → A} (F : Gauge n E A →* Gauge n E A)
    (hz : ∀ i, t (.inl i) = z) (g : P.Actors t) (hx : x' = g.act F x) :
    h'.tally * g.close = F g.close * h.tally := by
  subst x'
  exact h.tally_rel h' (g.related_act F z hz x) (by rw [Actors.last_act]; simp)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared
