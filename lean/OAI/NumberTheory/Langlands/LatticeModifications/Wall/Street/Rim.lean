module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicTravel
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Wharf
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Coin

/-!
# The boundary register of a returned mosaic travels integrally
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {z : A} {y : B} {x : P.VertexData A}

/-- Polygon cutter vanishing mod the tag. -/
structure Cleared (a : Mosaic P.word) (z : A) (x : P.VertexData A) : Prop where
  reg : IsRegular z
  dvd (b : a.Block) (i j : Fin n) : z ∣ b.val.test z x.input i j

namespace Cleared

lemma move (h : Cleared a z x) (f : A →+* B) (e : f z = y) (r : IsRegular y) :
    Cleared a y (VertexData.map f x) where
  reg := r
  dvd b i j := by
    rw [VertexData.input_map, ← e, ← b.val.map_test]
    exact map_dvd f (h.dvd b i j)

lemma erased (h : Cleared a z x) (f : A →+* B) (e : f z = 0) (b : a.Block) :
    b.val.test 0 (x.input.map f) = 0 := by
  rw [← e, ← b.val.map_test]
  exact Matrix.ext fun i j => zero_dvd_iff.mp (e ▸ map_dvd f (h.dvd b i j))

end Cleared

lemma send_inj (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (send (n := n) f) := by
  intro x y he
  exact Units.ext (Matrix.ext fun i j => hf (congrArg (fun z => z.val i j) he))

lemma send_comp (f : A →+* B) (g : B →+* C) (x : Mat n A) :
    send (g.comp f) x = send g (send f x) := rfl

lemma send_gauge (f : A →+* B) (x : Gauge n E A) (e) :
    send f (x e) = Gauge.map f x e := rfl

lemma vertex_comp (f : A →+* B) (g : B →+* C) (x : P.VertexData A) :
    VertexData.map (g.comp f) x = VertexData.map g (VertexData.map f x) := rfl

namespace Cleared

variable (h : Cleared a z x) (e : E) (v : P.Vertex) (hv : a.Boundary e v)

include h hv in
lemma exists_rim :
    ∃ m : Mat n A, ∀ {C : Type} [CommRing C] (f : A →+* C) (u : Cˣ), f z = u →
      dial u (fun _ => exponent P.word e v) * send f m =
        (VertexData.map f x).travel (fun _ => u) v e := by
  obtain ⟨B, _, _, t, he, inj, univ⟩ := fraction z h.reg
  let y := VertexData.map (algebraMap A B) x
  let g := y.travel (fun _ => t)
  have r : Route t x.input g :=
    y.travel_input (fun _ => t) t (fun _ => rfl)
  have H : Leg z (coin z).pay := ⟨h.reg,(coin z).surj,(coin z).ker⟩
  have b := (r.boundaries_iff H inj he a).mpr (h.erased _ (coin z).cost) e v hv
  have span : Columns.span A (dial t (fun _ => exponent P.word e v)) = Columns.span A (g v e) := by
    apply Eq.trans _ b.symm
    change _ = (Inverts.of_unit he).shift _ (Columns.span A 1)
    exact Inverts.span_shift_berth _ he _ (Matrix.smul_one_eq_diagonal _).symm
  obtain ⟨m, hm⟩ := (Columns.span_eq_iff inj).mp span
  change dial t _ * send (algebraMap A B) m = y.travel _ v e at hm
  refine ⟨m,?_⟩
  intro C _ f u hf
  obtain ⟨f, rfl⟩ := univ f (hf.symm ▸ u.isUnit)
  have tu : Units.map f.toMonoidHom t = u :=
    Units.ext (show f t = u by rw [← he]; exact hf)
  replace hm := congrArg (send f) hm
  rw [map_mul, dial_map, send_gauge _ _ e, y.map_travel, tu] at hm
  exact hm

def rim : Mat n A := (h.exists_rim e v hv).choose

lemma dial_rim (f : A →+* B) (u : Bˣ) (hf : f z = u) :
    dial u (fun _ => exponent P.word e v) * send f (h.rim e v hv) =
      (VertexData.map f x).travel (fun _ => u) v e :=
  (h.exists_rim e v hv).choose_spec f u hf

variable {x' : P.VertexData B}

lemma move_rim (f : A →+* B) (h' : Cleared a y x') (hz : f z = y)
    (hx : VertexData.map f x = x') :
    send f (h.rim e v hv) = h'.rim e v hv := by
  obtain ⟨C, _, _, t, he, inj,_⟩ := fraction y h'.reg
  apply send_inj _ inj
  apply mul_left_cancel (a := dial t (fun _ => exponent P.word e v))
  rw [h'.dial_rim _ _ _ _ _ he, ← send_comp,
    h.dial_rim _ _ _ _ _ (by rw [RingHom.comp_apply,hz,he]), vertex_comp, hx]

def tally : Gauge n E A := fun e => h.rim e (Fin.last _) (a.boundary_last e) * x.last e

lemma trip (f : A →+* B) (u : Bˣ) (hf : f z = u) :
    Gauge.map f h.tally = (VertexData.map f x).trip (fun _ => u) := by
  funext e
  have hh := h.dial_rim e _ (a.boundary_last e) _ _ hf
  rw [exponent, a.balance, neg_zero, Int.zero_ediv, dial_zero, one_mul] at hh
  rw [← send_gauge, tally, map_mul, hh]
  rfl

lemma move_tally (f : A →+* B) (h' : Cleared a y x') (hz : f z = y)
    (hx : VertexData.map f x = x') :
    Gauge.map f h.tally = h'.tally := by
  subst x'
  funext e
  rw [← send_gauge]
  unfold tally
  rw [map_mul, h.move_rim _ _ _ _ h' hz rfl]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared
