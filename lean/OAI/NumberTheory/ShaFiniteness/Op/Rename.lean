module
public import OAI.NumberTheory.ShaFiniteness.Op.Rat

/-! # Change of gate alphabet -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable {H : Type} [Group H] (f : G →* H)

@[simp] theorem rename_zero : rename f (0 : Op S K G) = 0 := by
  standardize; apply Matrix.ext; intro i j; exact MonoidAlgebra.mapDomain_zero _

theorem rename_add (A B : Op S K G) : rename f (A+B) = rename f A + rename f B := by
  standardize; apply Matrix.ext; intro i j; exact MonoidAlgebra.mapDomain_add ..

theorem rename_mul (A B : Op S K G) : rename f (A*B) = rename f A * rename f B := by
  standardize; exact Matrix.map_mul (f := MonoidAlgebra.mapDomainRingHom K f)

@[simp] theorem rename_ofMatrix (M : HMatrix S S K) :
    rename f (ofMatrix M) = ofMatrix M := by
  standardize
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, MonoidAlgebra.mapDomain_single, map_one]

@[simp] theorem rename_one : rename f (1 : Op S K G) = 1 := by
  rw [←ofMatrix_one, rename_ofMatrix, ofMatrix_one]

def renameHom : Op S K G →+* Op S K H where
  toFun := rename f
  map_zero' := rename_zero f
  map_one' := rename_one f
  map_add' := rename_add f
  map_mul' := rename_mul f

theorem rename_pure (f : G →* G) (h : A.Pure) : rename f A = A := by
  rw [←h.ofMatrix_matrix, rename_ofMatrix]

@[simp] theorem rename_gate (g : G) : rename f (gate g : Op S K G) = gate (f g) := by
  standardize
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split
  · exact MonoidAlgebra.mapDomain_single
  · exact MonoidAlgebra.mapDomain_zero _

@[simp] theorem rename_scalar (x : Hy K) :
    rename f (scalar x : Op S K G) = scalar x := by
  standardize
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split
  · rw [MonoidAlgebra.mapDomain_single, map_one]
  · exact MonoidAlgebra.mapDomain_zero _

theorem Supported.rename {s : Set G} (h : A.Supported s) :
    (rename f A).Supported (f '' s) := by
  standardize with h
  intro i j g hg
  classical
  change ((A i j).coeff.mapDomain f) g ≠ 0 at hg
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.mpr hg))
  exact ⟨_, h i j x (Finsupp.mem_support_iff.mp hx), rfl⟩

theorem FiniteSupport.rename (h : A.FiniteSupport) : (rename f A).FiniteSupport := by
  obtain ⟨_, hs, h⟩ := h
  exact ⟨_, hs.image f, h.rename f⟩

variable {f}

theorem coeff_rename (hf : Function.Injective f) (A : Op S K G) (i j : S) (g : Hy G) :
    (rename f A).coeff i j ★(f g) = A.coeff i j g := by
  standardize
  exact Finsupp.mapDomain_apply_of_injective hf _ _

theorem rename_from (hf : Function.Injective f) (A : Op S K G) : (rename f A).From A := by
  standardize
  intro i j g
  by_cases hg : g ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hg
    exact Or.inr ⟨i,j,x,Finsupp.mapDomain_apply_of_injective hf _ _⟩
  · exact Or.inl (Finsupp.mapDomain_of_notMem_range _ _ hg)

theorem from_rename (hf : Function.Injective f) (A : Op S K G) : A.From (rename f A) :=
  fun i j g => Or.inr ⟨_, _, _, (coeff_rename hf A i j g).symm⟩

theorem IntegralAt.rename {p : Nat.Primes} {v : FinEmb K p}
    (h : A.IntegralAt v) (hf : Function.Injective f) : (rename f A).IntegralAt v :=
  (rename_from hf A).integralAt h

variable [NumberField K] {n : ℕˢ}

theorem cost_rename (hf : Function.Injective f) (A : Op S K G) :
    (rename f A).cost n = A.cost n := by
  rw [cost, cost, (rename_from hf A).logHouse_le.antisymm (from_rename hf A).logHouse_le]

theorem Good.rename (h : A.Good n) (hf : Function.Injective f) : (rename f A).Good n :=
  (rename_from hf A).good (h.supp.rename f) h

theorem Rat.rename (h : A.Rat n) (hf : Function.Injective f) : (rename f A).Rat n := by
  obtain ⟨x, hx, hg, k⟩ := h
  exact ⟨x, hx, by simpa using hg.rename hf, by simpa [rename_mul] using k.rename hf⟩

end OAI.NumberTheory.ShaFiniteness.Op
