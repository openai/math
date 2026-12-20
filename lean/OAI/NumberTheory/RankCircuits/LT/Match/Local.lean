module
public import OAI.NumberTheory.RankCircuits.LT.Base.Dispatch
public import OAI.NumberTheory.RankCircuits.LT.Amp.Group
public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open XL.Auto

variable {K : Type} [Field K] [NumberField K] {S T : Set (Place K)}

def Rooted (S : Set (Place K)) (g : GL2 (Ade K)) : Prop :=
  ∀ v ∉ S, GL2.map v.read g = 1

namespace Rooted
variable {x y : GL2 (Ade K)}

lemma mono (h : Rooted S x) (e : S ⊆ T) : Rooted T x := fun v hv => h v (mt (@e v) hv)

lemma one (S : Set (Place K)) : Rooted S 1 := fun _ _ => map_one _

lemma mul (h : Rooted S x) (h' : Rooted S y) : Rooted S (x*y) := fun v hv => by
  rw [map_mul, h v hv, h' v hv, one_mul]

lemma inv (h : Rooted S x) : Rooted S x⁻¹ := fun v hv => by rw [map_inv, h v hv, inv_one]

lemma closed (S : Set (Place K)) : IsClosed {x | Rooted S x} := by
  simp only [Rooted, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

lemma ext (h : ∀ v : Place K, GL2.map v.read x = GL2.map v.read y) : x = y := by
  apply GL2.ext <;> apply Ade.ext_place <;> intro v
  · exact congrArg GL2.a (h v)
  · exact congrArg GL2.b (h v)
  · exact congrArg GL2.c (h v)
  · exact congrArg GL2.d (h v)

lemma commute (h : Rooted S x) (h' : Rooted T y) (d : Disjoint S T) : Commute x y := by
  apply ext
  intro v
  rw [map_mul, map_mul]
  by_cases hv : v ∈ S
  · rw [h' v (Set.disjoint_left.mp d hv), mul_one, one_mul]
  · rw [h v hv, one_mul, mul_one]

end Rooted

namespace Amp

def Local (A : Amp (GL2 (Ade K))) (S : Set (Place K)) : Prop :=
  A.Within {x | Rooted S x}

namespace Local
variable {A B : Amp (GL2 (Ade K))}

lemma within (h : A.Local S) : A.Within {x | Rooted S x} := h

lemma mono (h : A.Local S) (e : S ⊆ T) : A.Local T :=
  h.within.mono fun _ hx => Rooted.mono hx e

lemma point {x} (h : Rooted S x) : (Amp.point x).Local S :=
  (within_point x).mono (Set.singleton_subset_iff.mpr h)

lemma zero (S : Set (Place K)) : (0 : Amp (GL2 (Ade K))).Local S := within_zero _

lemma one (S : Set (Place K)) : (1 : Amp (GL2 (Ade K))).Local S := point (Rooted.one S)

lemma univ (A : Amp (GL2 (Ade K))) : A.Local Set.univ :=
  A.within_univ.mono fun _ _ v hv => (hv (Set.mem_univ v)).elim

lemma add (h : A.Local S) (h' : B.Local S) : (A+B).Local S := h.within.add h'

lemma neg (h : A.Local S) : (-A).Local S := h.within.neg

lemma sub (h : A.Local S) (h' : B.Local S) : (A-B).Local S := h.within.sub h'

lemma smul (h : A.Local S) (c : ℂ) : (c • A).Local S := h.within.smul c

lemma star (h : A.Local S) : (star A).Local S := h.within.star.mono fun _ hx => by
  simpa only [inv_inv, Set.mem_ofPred_eq] using Rooted.inv hx

lemma mul (h : A.Local S) (h' : B.Local S) : (A*B).Local S :=
  (h.within.mul h'.within).mono (by rintro _ ⟨x,hx,y,hy,rfl⟩; exact Rooted.mul hx hy)

lemma pow (h : A.Local S) (n : ℕ) : (A^n).Local S := by
  induction n with
  | zero => rw [pow_zero]; exact one S
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma list_prod {L : List (Amp (GL2 (Ade K)))} (h : ∀ A ∈ L, A.Local S) : L.prod.Local S := by
  induction L with
  | nil => exact one S
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.forall_mem_cons.mp h
    rw [List.prod_cons]
    exact ha.mul (ih hL)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Amp (GL2 (Ade K))}
    (h : ∀ i ∈ s, (f i).Local S) : (∑ i ∈ s, f i).Local S :=
  Finset.sum_induction f (·.Local S) (fun _ _ => add) (zero S) h

lemma commute (h : A.Local S) (h' : B.Local T) (d : Disjoint S T) : Commute A B :=
  h.within.commute h'.within fun _ hx _ hy => Rooted.commute hx hy d

end Local

end Amp

end OAI.NumberTheory.RankCircuits.LT
