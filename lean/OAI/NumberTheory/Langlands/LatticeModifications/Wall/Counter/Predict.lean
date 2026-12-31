module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Pixel
public import OAI.NumberTheory.Langlands.AG.Stable

/-! # Predicting readings of a script locally -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG Space GD

variable {R : Roster} {S : Shape R} {σ : Type}
variable {Q : Counter S σ}

def Healthy.pixel (h : Q.Healthy) (d : Q.E) : Q.Pixel :=
  ⟨Q.extent d,
   ((Q.costs.eff d).closed h.good.toRegular).preimage (continuous_ptMap _),
   ((Q.costs.eff d).stable h.good).preimage Q.M.gdSp⟩

variable [Finite σ]

def kill (Q : Counter S σ) (z : Q.Pixel) : Ideal Q.desk.Poly :=
  Ideal.span (Q.desk.deriv '' {v | Q.value z v = 0})

namespace Battalion

variable {B : Battalion S σ} [B.Rich]

def Predict (i : B.I) (s : (B.q i).desk.Script) (z : Region i)
    (P : (B.q i).desk.Poly) : Prop :=
  ∀ ⦃d x⦄, (d,x) ∈ s → Fades i (z ∩ (B.q i).extent d) (x-P)

namespace Predict
variable {i : B.I} {s : (B.q i).desk.Script} {z z' : Region i}
  {P P' : (B.q i).desk.Poly}

lemma mono (h : Predict i s z P) (e : z' ⊆ z) : Predict i s z' P :=
  fun _ _ m => (h m).mono (Set.inter_subset_inter_left _ e)

lemma empty : Predict i s ∅ P := fun _ _ _ => by rw [Set.empty_inter]; exact Fades.empty


lemma move (h : Predict i s z P) {j} (f : B.Move i j) :
    Predict j (f.script s) (f.region z) (f.poly P) := by
  intro d x hx
  obtain ⟨e,y,m,rfl,rfl⟩ := f.hom.mem_script.mp hx
  simpa using (h m).move f

lemma congr {u : (B.q i).Pixel} (h : Predict i s u.set P)
    (e : P-P' ∈ (B.q i).kill u) : Predict i s u.set P' := by
  intro d y m
  have l : (B.q i).kill u ≤ faded i u.set := by
    rw [kill,Ideal.span_le]
    rintro _ ⟨_,e,rfl⟩
    exact fades_of_value e
  have g : Fades i u.set (P-P') := l e
  rw [← sub_add_sub_cancel y P P']
  exact (h m).add (g.mono Set.inter_subset_left)

lemma later (h : Predict i s z P) {d} (e : (B.q i).extent d ⊆ z) :
    Later i (fun j f => (B.q j).desk.Formula (f.script s) [f.depth d] (f.poly P)) := by
  have r : Later i (fun j f => ∀ p ∈ s,
      (B.q j).desk.ZeroOn [f.depth p.1,f.depth d] (f.poly (p.2-P))) := by
    refine Later.list s ?_
    rintro ⟨_,_⟩ m
    exact (h m).pair fun _ ⟨a,b⟩ => ⟨e b,a⟩
  refine r.mono fun j f g d x m => ?_
  obtain ⟨_,_,hw,rfl,rfl⟩ := f.hom.mem_script.mp m
  simpa using g _ hw


variable [FloorAPI R.k]

lemma union {u v : (B.q i).Pixel} (h : Predict i s u.set P)
    (k : Predict i s v.set P) : Predict i s (u ⊔ v).set P := by
  intro d y m
  rw [Pixel.set_sup,Set.union_inter_distrib_right]
  let a := (B.healthy i).pixel d
  exact Fades.union (s := u⊓a) (t := v⊓a) (h m) (k m)

lemma glue {α : Type*} [Finite α] (u : α → (B.q i).Pixel)
    (cover : z ⊆ ⋃ j, (u j).set) (h : ∀ j, Predict i s (u j).set P) :
    Predict i s z P := by
  cases nonempty_fintype α
  have : ∀ a : Finset α, Predict i s (a.sup u).set P := by
    classical
    intro a
    induction a using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact empty
    | insert j _ _ ih => rw [Finset.sup_insert]; exact (h j).union ih
  refine (this Finset.univ).mono (cover.trans (Set.iUnion_subset fun j => ?_))
  exact Pixel.le_iff.mp (Finset.le_sup (f:=u) (Finset.mem_univ j))

end Predict
end Battalion
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
