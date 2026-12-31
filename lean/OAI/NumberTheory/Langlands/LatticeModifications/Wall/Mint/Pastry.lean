module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.TwinAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Brittle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Authentic

/-!
# Pastry: a total-space WK witness computing a discrepancy polynomial

See also `TwinAPI` for the simpler corollary. On the actual common model, after
a move:

* the discrepancy between matched WK representatives has the charge of a
  total-space vertical WK class (in the relevant degree), with cap supports
  built in;
* in fact this is a WK equality after sifting by Frobenius (preserves all
  prices in the relevant degree) and restricting to each of two closed
  pixels covering the model;
* the vertical witness **itself** has a global price P, a sum of vertical
  derivatives;
* P computes the difference of scripts, symbolically.

For the exact statement see `PastryAPI.pastry`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG Space

namespace Window

variable {R : Roster} {S : Shape R} {σ : Type} {Q : Counter S σ}
  {X : Node R.k} (W : Window X Q)

abbrev tin := ptMap Q.M.spIncl '' W.view.cap

def FromTotal (v : W.view.K) :=
  ∃ h : ptMap Q.M.spIncl ⁻¹' W.tin ⊆ W.view.cap,
    ∃ x : WK W.tin Q.M.gd.steps, WK.pullG Q.M.gdSp h x = v

variable [Finite σ] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

structure Filling (n : ℕ) (δ : W.view.K) (P : Q.desk.Poly) : Prop where
  vertical : P ∈ Q.desk.vertical
  serves : ∃ v : W.view.K,
    W.FromTotal v ∧
    EO.part n (EO.charge (δ - v)) = 0 ∧
    Node.Brittle R.p n (δ - v) ∧
    W.view.Match Q.H n v P

end Window

universe u

namespace City

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  {A : Type} [Preorder A] {Y : Node.Tower R.k A}
  (C : City.{u} S σ Y) [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] {a : A}

structure Bake (i : C.cells a) (n : ℕ) (x y : C.Script i)
    (v w : (Y.obj a).K) (P : (C.q i).desk.Poly) : Prop
    extends (C.win i).Filling n ((C.win i).gaze.kPull (v - w)) P where
  left : (C.win i).Matches x n v
  right : (C.win i).Matches y n w
  blend : (C.q i).desk.Blend x y 1 ((C.q i).desk.whole P)

variable {C} {i : C.cells a} {n : ℕ} {x y : C.Script i}
    {v w : (Y.obj a).K} {P : (C.q i).desk.Poly}

lemma Bake.homogeneous (h : C.Bake i n x y v w P) :
    MvPolynomial.IsHomogeneous P n :=
  let ⟨_,_,_,_,m⟩ := h.serves
  m.homogeneous

lemma Bake.cong (h : C.Bake i n x y v w P) :
    (C.q i).desk.Cong x y :=
  ⟨P,h.vertical,h.blend⟩

end City

class PastryAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] : Prop where
  pastry {S : Shape R} {σ : Type} [Finite σ]
      {A : Type} [Preorder A] {Y : Node.Tower R.k A}
      (C : City.{u} S σ Y) [C.Wealthy]
      {e} (rim : Y.Rim e) (backed : C.Backed e)
      {a} {i : C.cells a} {x y n v w}
      (hx : (C.win i).Matches x n v) (hy : (C.win i).Matches y n w)
      (he : Node.Faces (e a) n (EO.charge v) (EO.charge w)) :
    ∃ b, ∃ j : C.cells b, ∃ f : C.Move i j, ∃ P,
      C.Bake j n (f.script x) (f.script y)
        ((Y.step f.le).kPull v) ((Y.step f.le).kPull w) P

alias City.pastry := PastryAPI.pastry

lemma Node.Faces.like {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
    {X : Node k} {d : EStamp X.gd} {n} {α β α' β' : X.E}
    (h : Node.Faces d n α β)
    (e : EO.part n α' = EO.part n α) (g : EO.part n β' = EO.part n β) :
    Node.Faces d n α' β' := by
  obtain ⟨κ,j,w⟩ := h
  exact ⟨κ,j,by rw [w,map_sub,map_sub,e,g]⟩

lemma pastry_twin (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [PastryAPI.{u} R] : TwinAPI.{u} R := by
  constructor
  intro S σ _ A _ Y C _ e r g a i x y n α β hx hy h
  obtain ⟨_,v,p⟩ := hx.witness
  obtain ⟨_,w,q⟩ := hy.witness
  obtain ⟨_,_,_,_,t⟩ := C.pastry r g v w (h.like p q)
  exact ⟨_,_,_,t.cong⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
