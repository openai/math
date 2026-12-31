module

public import OAI.NumberTheory.Langlands.MGL.Concrete
import OAI.NumberTheory.Langlands.MGL.WeakApprox
import OAI.NumberTheory.Langlands.MaxK

/-!
# Representatives good simultaneously at finitely many donors
-/

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

public theorem exists_representative_primes
    (d : AutoSpace n F) {M : Set Nat.Primes} (hM : M.Finite) :
    ∃ h : MGL n (Adele F), toAuto h = d ∧
      ∀ p ∈ M, primePart p h ∈ AtPrime.maxK n F p := by
  obtain ⟨g, rfl⟩ := toAuto_surjective d
  let s : Set (FinPlace F) := {v | v.p ∈ M}
  have hs : s.Finite := (hM.biUnion (fun p _ => FinPlace.finite_over F p)).subset
    fun v hv => Set.mem_biUnion hv (by exact rfl)
  have := hs.to_subtype
  let f (v : s) := Place.finite v.1
  let U := Set.pi Set.univ fun v : s => (maxK n (f v).Comp : Set (MGL n (f v).Comp))
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ
    (fun v _ => isOpen_maxK n v.1.Comp)
  let a := fun v => eval (f v) g
  have hne : ((· * a) ⁻¹' U).Nonempty := ⟨a⁻¹, by
    rw [Set.mem_preimage, inv_mul_cancel]; exact fun _ _ => Subgroup.one_mem _⟩
  obtain ⟨γ,hγ⟩ := (dense_eval_rat n f fun _ _ h => Subtype.ext (Place.finite.inj h)).exists_mem_open
    (hU.preimage (by fun_prop)) hne
  refine ⟨_,toAuto_rat_mul γ g,fun p hp => ?_⟩
  intro v _
  have hv : v.1 ∈ s := by change v.1.p ∈ M; rw [v.property]; exact hp
  change eval v.1.toPlace _ ∈ _
  rw [map_mul]
  exact hγ ⟨v.1,hv⟩ trivial

end OAI.NumberTheory.Langlands.MGL
