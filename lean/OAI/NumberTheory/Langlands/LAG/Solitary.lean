module

public import OAI.NumberTheory.Langlands.LAG.SimpleEigenAPI
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import OAI.NumberTheory.Langlands.FRep.FRepDensity

/-!
# Rank-one tests for a multiplicity-free representation
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Module Set FRep

variable {k G : Type} [Field k] [Group G]
  {X S : FRep k G}

variable {V : Type} [AddCommGroup V] [Module k V]


private lemma detected (ss : X.Semisimple) :
    ∀ (L : X →ₗ[k] V) (x : X), L x ≠ 0 →
      ∃ (S : FRep k G) (i : S.Hom X) (j : X.Hom S) (y : S),
        S.Simple ∧ Function.LeftInverse j i ∧ L (i y) ≠ 0 := by
  refine ss.induction (P := fun X => ∀ (L : X →ₗ[k] V) (x : X), L x ≠ 0 →
      ∃ (S : FRep k G) (i : S.Hom X) (j : X.Hom S) (y : S),
        S.Simple ∧ Function.LeftInverse j i ∧ L (i y) ≠ 0) ?_ ?_ ?_
  · rintro Y Z ⟨e⟩ ih L x ne
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨S,i,j,u,s,left,n⟩ := ih (L ∘ₗ e.toLinearMap) y ne
    exact ⟨_, e.toIntertwiningMap.comp i,j.comp e.symm.toIntertwiningMap,u,
      s,fun t => by simpa using left t,n⟩
  · intro L x ne
    exact (ne (by rw [Subsingleton.elim x 0, map_zero])).elim
  · rintro Y Z s _ ih L ⟨x,y⟩ ne
    by_cases h : L (Y.inl Z x) = 0
    · have n' : L (Y.inr Z y) ≠ 0 := by
        rwa [← zero_add (L _), ← h, ← map_add,
          show Y.inl Z x + Y.inr Z y = (x,y) from Prod.ext (add_zero _) (zero_add _), h]
      obtain ⟨S,i,j,u,t,left,n⟩ := ih (L ∘ₗ (Y.inr Z).toLinearMap) y n'
      exact ⟨_,(Y.inr Z).comp i,j.comp (Y.snd Z),u,t,left,n⟩
    · exact ⟨_,Y.inl Z,Y.fst Z,x,s,fun _ => rfl,h⟩

private lemma paired (s : Solitary X) (t : S.Simple) (i : S.Hom X) (j : X.Hom S)
    (h : Function.LeftInverse j i) (f : X.Hom X) :
    ∃ a : k, (∀ y, f (i y) = a • i y) ∧ ∀ x, j (f x) = a • j x := by
  have := t.nontrivial
  obtain ⟨y,ny⟩ := exists_ne (0:S)
  have ni : i ≠ 0 := fun z => ny (by rw [← h y,z]; simp)
  have nj : j ≠ 0 := fun z => ny (by rw [← h y,z]; simp)
  have hi : S.homDim X = 1 :=
    (s.one S t).antisymm ((homDim_pos ..).mpr ⟨i,ni⟩)
  have hj := (s.ss.homDim_comm t.semisimple).trans hi
  obtain ⟨a, ea⟩ := (finrank_eq_one_iff_of_nonzero' i ni).mp hi (f.comp i)
  obtain ⟨b, eb⟩ := (finrank_eq_one_iff_of_nonzero' j nj).mp hj (j.comp f)
  have ha (y) : f (i y) = a • i y := DFunLike.congr_fun ea.symm y
  have hb (x) : j (f x) = b • j x := DFunLike.congr_fun eb.symm x
  have e := hb (i y)
  rw [ha,map_smul,h y] at e
  rw [← smul_left_injective k ny e] at hb
  exact ⟨_,ha,hb⟩

public lemma Solitary.pulse (s : Solitary X) (L : End k X)
    (hc : ∀ (f : X.Hom X) x, f (L x) = L (f x)) (hn : L ≠ 0) :
    ∃ (v : X) (φ : X →ₗ[k] k), φ (L v) = 1 ∧
      φ.smulRight v ∈ Submodule.span k (range X.ρ) := by
  obtain ⟨x,n⟩ : ∃ x, L x ≠ 0 := by
    by_contra! z
    exact hn (LinearMap.ext z)
  obtain ⟨S,i,j,y,t,h,n⟩ := detected s.ss L x n
  have ne : j (L (i y)) ≠ 0 := by
    intro z
    have e := hc (i.comp j) (i y)
    change i (j _) = L (i (j _)) at e
    rw [z, map_zero, h y] at e
    exact n e.symm
  obtain ⟨ψ,hψ⟩ := Projective.exists_dual_eq_one k ne
  let φ := ψ ∘ₗ j.toLinearMap
  let A := φ.smulRight (i y)
  have comm (f : X.Hom X) (x) : f (A x) = A (f x) := by
    obtain ⟨a,h₁,h₂⟩ := paired s t i j h f
    change f (ψ (j x) • i y) = ψ (j (f x)) • i y
    rw [map_smul,h₁,h₂,map_smul,smul_comm,smul_assoc]
  obtain ⟨a,ha⟩ := s.ss.density A comm
  exact ⟨_,φ,hψ,by simpa [ha] using X.alg_mem_span a⟩

public lemma solitary [IsAlgClosed k] (h : X.Simple) : Solitary X where
  dim := h.dim_pos
  ss := h.semisimple
  one S t := by
    by_cases e : S.Iso X
    · rw [e.homDim (Iso.refl _), h.homDim_self]
    · rw [t.homDim_zero h e]
      exact Nat.zero_le _

end OAI.NumberTheory.Langlands.LAG
