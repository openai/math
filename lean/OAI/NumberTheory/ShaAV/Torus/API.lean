module
public import OAI.NumberTheory.ShaAV.Torus.Basic
public import OAI.NumberTheory.ShaAV.Smooth.Basic

/-!
# Interface to torus uniformization for torsion
-/

@[expose] public section
noncomputable section

namespace SAV

def AV.torsion (X : AV) (n : ℕ) : AddSubgroup X := (nsmulAddMonoidHom n).ker

theorem AV.mem_torsion (X : AV) (n : ℕ) (x : X) : x ∈ X.torsion n ↔ n • x = 0 := Iff.rfl

class TorusKit : Prop where
  torus (X : AV) : ∃ e : X ≃+ Torus X.g, @Continuous _ _ _ X.toPV.top e.symm

namespace AV

variable [hT : TorusKit] (X : AV)
include hT

theorem nsmul_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective fun x : X => n • x :=
  Torus.nsmul_surjective (TorusKit.torus X).choose n hn

theorem g_pos_iff : 0 < X.g ↔ Nontrivial X :=
  Torus.pos_iff (TorusKit.torus X).choose

def torsionEquiv (n : ℕ) (hn : 0 < n) :
    X.torsion n ≃+ (Fin (2 * X.g) → ZMod n) :=
  Torus.torsionEquiv (TorusKit.torus X).choose n hn

theorem torsion_card (n : ℕ) (hn : 0 < n) :
    Nat.card (X.torsion n) = n ^ (2 * X.g) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_congr (X.torsionEquiv n hn).toEquiv]
  simp [Nat.card_eq_fintype_card]

instance torsion_finite (n : ℕ) [NeZero n] : Finite (X.torsion n) :=
  Finite.of_equiv _ (X.torsionEquiv n (NeZero.pos n)).toEquiv.symm

theorem dense_torsion (ℓ : ℕ) (hl : 1 < ℓ) (s : Set X) (hs : X.IsClosed s)
    (ht : ∀ (m : ℕ) (x : X), (ℓ ^ m) • x = 0 → x ∈ s) :
    s = Set.univ := by
  letI := X.toPV.top
  obtain ⟨e,he⟩ := TorusKit.torus X
  have hs' : {x : Torus X.g | ∃ m : ℕ, (ℓ ^ m) • x = 0} ⊆ e.symm ⁻¹' s := by
    rintro x ⟨m,hx⟩
    exact ht m _ (by rw [← map_nsmul, hx, map_zero])
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨x,rfl⟩ := e.symm.surjective x
  exact closure_minimal hs' (hs.preimage he) (Torus.dense_torsion X.g ℓ hl x)

theorem dense_torsion' {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d)
    (h : ∀ x : X, IsOfFinAddOrder x → f x = 0) :
    f = 0 := by
  have hclose : X.IsClosed (Function.support f)ᶜ := by
    letI := X.toPV.top
    apply isOpen_compl_iff.mp
    rw [compl_compl]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨d,f,hf,rfl⟩
  have ht (m : ℕ) (x : X) (hx : (2 ^ m : ℕ) • x = 0) :
      x ∈ (Function.support f)ᶜ := by
    exact not_not.mpr (h x (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, by positivity, hx⟩))
  have he := X.dense_torsion 2 (by decide) _ hclose ht
  funext x
  exact not_not.mp (show x ∈ (Function.support f)ᶜ from he.symm ▸ Set.mem_univ _)

end AV
end SAV
