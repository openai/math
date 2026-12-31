module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Direct sums of crossings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens

open scoped Ac
open Filter

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {X Y : B.N} {X' Y' : ∀ i, (B' i).N} (L : Lens e U e')
  {J : Type}

private lemma sum_pas {x : L.Cross X X'} {y : L.Cross Y Y'} (s : Finset J)
    {f : J → Mor X Y} {f' : ∀ i, J → Mor (X' i) (Y' i)}
    (h : ∀ j, L.Pas x y (f j) (fun i => f' i j)) :
    L.Pas x y (∑ j ∈ s, f j) (fun i => ∑ j ∈ s, f' i j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, pas_zero]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

variable [Finite J]
  {V : J → B.N} {V' : ∀ i, J → (B' i).N}

structure Direct (v : ∀ j, L.Cross (V j) (fun i => V' i j))
    (x : L.Cross (bipro V) (fun i => bipro (V' i))) : Prop where
  incl j : L.Pas (v j) x (bipro.incl V j) (fun i => bipro.incl (V' i) j)
  proj j : L.Pas x (v j) (bipro.proj V j) (fun i => bipro.proj (V' i) j)

variable {L}

lemma Closed.direct (h : L.Closed) (v : ∀ j, L.Cross (V j) (fun i => V' i j)) :
    ∃ x, L.Direct v x := by
  obtain ⟨x, hi, hp⟩ := h.sum v
  exact ⟨x, hi, hp⟩

namespace Direct

variable {v : ∀ j, L.Cross (V j) (fun i => V' i j)}
  {x : L.Cross (bipro V) (fun i => bipro (V' i))}
  (h : L.Direct v x) {y : L.Cross Y Y'}

include h

lemma lift {f : ∀ j, Mor Y (V j)} {f' : ∀ i j, Mor (Y' i) (V' i j)}
    (hf : ∀ j, L.Pas y (v j) (f j) (fun i => f' i j)) :
    L.Pas y x (bipro.lift f) (fun i => bipro.lift (f' i)) := by
  let := Fintype.ofFinite J
  simp only [bipro.lift_eq_sum]
  exact L.sum_pas _ (fun j => (hf j).seq (h.incl j))

lemma desc {f : ∀ j, Mor (V j) Y} {f' : ∀ i j, Mor (V' i j) (Y' i)}
    (hf : ∀ j, L.Pas (v j) y (f j) (fun i => f' i j)) :
    L.Pas x y (bipro.desc f) (fun i => bipro.desc (f' i)) := by
  let := Fintype.ofFinite J
  simp only [bipro.desc_eq_sum]
  exact L.sum_pas _ (fun j => (h.proj j).seq (hf j))

variable {K : Ac.{0}} [Tensor K] {W : J → K}
  {G : TFun K B.N} {G' : ∀ i, TFun K (B' i).N}
  (s : L.From G G')

omit h [Serre.Available.{0}] [Tensor K] in
private lemma down_eq {C : Ac.{0}} {Z : J → C} (F : AF K C)
    (f : ∀ j, Mor (F (W j)) (Z j)) :
    (F.biproIso W).hom ≫ₐ bipro.map f =
      bipro.lift (fun j => F.map (bipro.proj W j) ≫ₐ f j) :=
  bipro.ext_in (by simp)

omit h [Serre.Available.{0}] [Tensor K] in
private lemma up_eq {C : Ac.{0}} {Z : J → C} (F : AF K C)
    (f : ∀ j, Mor (Z j) (F (W j))) :
    bipro.map f ≫ₐ (F.biproIso W).inv =
      bipro.desc (fun j => f j ≫ₐ F.map (bipro.incl W j)) :=
  bipro.ext_out (by simp)

lemma down {f : ∀ j, Mor (G (W j)) (V j)}
    {f' : ∀ i j, Mor (G' i (W j)) (V' i j)}
    (hf : ∀ j, L.Pas (s.cross (W j)) (v j) (f j) (fun i => f' i j)) :
    L.Pas (s.cross (bipro W)) x
      ((G.biproIso W).hom ≫ₐ bipro.map f)
      (fun i => ((G' i).biproIso W).hom ≫ₐ bipro.map (f' i)) := by
  simp only [down_eq]
  exact h.lift (fun j => (s.map (bipro.proj W j)).seq (hf j))

lemma up {f : ∀ j, Mor (V j) (G (W j))}
    {f' : ∀ i j, Mor (V' i j) (G' i (W j))}
    (hf : ∀ j, L.Pas (v j) (s.cross (W j)) (f j) (fun i => f' i j)) :
    L.Pas x (s.cross (bipro W))
      (bipro.map f ≫ₐ (G.biproIso W).inv)
      (fun i => bipro.map (f' i) ≫ₐ ((G' i).biproIso W).inv) := by
  simp only [up_eq]
  exact h.desc (fun j => (hf j).seq (s.map (bipro.incl W j)))

end Direct
end OAI.NumberTheory.Langlands.LatticeModifications.Lens
