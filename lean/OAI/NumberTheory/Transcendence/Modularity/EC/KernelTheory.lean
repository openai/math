module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Torsion

/-!
# Interface: kernels and supersingular fibers

Internal assembly node `KernelTheory`.
-/

@[expose] public section

open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {k : Type} [Field k]

/-- No nontrivial p-torsion points. Intended over an
algebraically closed field of characteristic p. -/
def Supersingular (E : EC k) (p : ℕ) : Prop :=
  ∀ P : E.Pt, p • P = 0 → P = 0

def Ordinary (E : EC k) (p : ℕ) : Prop := ¬ E.Supersingular p

lemma ordinary_iff (E : EC k) (p : ℕ) :
    E.Ordinary p ↔ ∃ P : E.Pt, p • P = 0 ∧ P ≠ 0 := by
  simp [Ordinary,Supersingular]

/-- More isogeny theory at geometric fibers. -/
structure KernelLaw (k : Type) [Field k] : Prop where
  card_dvd {E F : EC k} (f : E.Hom F) : Nat.card f.pt.ker ∣ f.degree
  iso_of_kernel {E F G : EC k} (f : E.Hom F) (g : E.Hom G)
      (hf : f ≠ 0) (hd : f.degree = g.degree) (hk : f.pt.ker = g.pt.ker) :
    ∃ σ : F.Iso G, σ.hom.comp f = g
  etale {E F : EC k} (f : E.Hom F) (hd : (f.degree : k) ≠ 0) : Etale f.mor.hom
  divisible {E F : EC k} (f : E.Hom F) {n : ℕ} (hn : (n : k) ≠ 0)
      (h : ∀ P, n • P = 0 → f.pt P = 0) :
    ∃ g : E.Hom F, n • g = f
  ss_iff {E F : EC k} (f : E.Hom F) (hf : f ≠ 0) (p : ℕ) :
    E.Supersingular p ↔ F.Supersingular p

/-- Additional statements in positive characteristic. -/
structure CharKernelLaw (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : Prop where
  frob (E : EC k) :
    ∃ f : E.Hom (E.map (frobenius k p)), f.degree = p ∧ ∀ P, f.pt P = P.map _
  ss_j (E : EC k) (h : E.Supersingular p) : E.j ^ (p ^ 2) = E.j
  ordinary (E : EC k) (h : E.Ordinary p) (n : ℕ) :
    Nonempty (ZMod (p^n) ≃+ E.torsion (p^n))
  divisible_ss {E F : EC k} (f : E.Hom F) (h : E.Supersingular p) (hd : p^2 ∣ f.degree) :
    ∃ g : E.Hom F, p • g = f

class KernelTheory : Prop where
  law (k : Type) [Field k] [IsAlgClosed k] : KernelLaw k
  charLaw (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    CharKernelLaw k p

end OAI.NumberTheory.Transcendence.Modularity.EC
