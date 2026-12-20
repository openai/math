module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Double

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

variable (j : Shift J) (m : ℕ)

abbrev B (σ : Gal(K/ℚ)) := P.β (j,σ)^m

lemma prod_B : ∏ σ, P.B j m σ = P.X j ^ m := by
  rw [P.X_prod, ← Finset.prod_pow]

lemma B_dvd (σ) : P.B j m σ ∣ P.X j ^ m :=
  pow_dvd_pow_of_dvd (P.beta_dvd_X (j,σ)) _

lemma clean_B (σ) : P.Clean (P.B j m σ) := (P.clean_beta _).pow _

variable {σ : Gal(K/ℚ)} {s : Finset (Gal(K/ℚ))}

lemma fork_B (h : σ ∉ s) : P.Fork (P.B j m σ) (∏ τ ∈ s, P.B j m τ) :=
  fork_prod (P.clean_B ..) (fun τ e =>
    (P.fork_beta (fun f : (j,σ) = (j,τ) => h ((show τ = σ from congrArg Prod.snd f.symm) ▸ e))).powers ..)

lemma combine_B {a b : P.F}
    (e : ∀ σ, P.atX (P.B j m σ) a = P.atX (P.B j m σ) b) :
    P.atX (P.X j ^ m) a = P.atX (P.X j ^ m) b := by
  classical
  rw [← P.prod_B]
  generalize (Finset.univ : Finset (Gal(K/ℚ))) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,P.atX_one,P.atX_one]
  | insert σ s h ih =>
    rw [Finset.prod_insert h]
    exact (P.fork_B j m h).combine (e _) ih

open Classical

def other (σ : Gal(K/ℚ)) : P.T :=
  ∏ τ ∈ Finset.univ.erase σ, P.B j m τ

def projector (σ : Gal(K/ℚ)) : P.F := P.focusOn (P.B j m σ) (P.other j m σ)

lemma fork_other (σ) : P.Fork (P.B j m σ) (P.other j m σ) :=
  P.fork_B _ _ (Finset.notMem_erase _ _)

lemma mul_other (σ) : P.B j m σ * P.other j m σ = P.X j ^ m := by
  rw [← P.prod_B]
  exact Finset.mul_prod_erase _ _ (Finset.mem_univ _)

def stitch : (Gal(K/ℚ) → P.F) →ₗ[P.F] P.F :=
  ∑ σ, P.projector j m σ • LinearMap.proj σ

lemma stitch_eq (a) :
    P.stitch j m a = ∑ σ, P.projector j m σ * a σ := by simp [stitch]

lemma stitch_at (a) (σ) :
    P.atX (P.B j m σ) (P.stitch j m a) = P.atX (P.B j m σ) (a σ) := by
  rw [P.stitch_eq, map_sum, Finset.sum_eq_single σ]
  · rw [map_mul,projector,(P.fork_other j m σ).focus.1,one_mul]
  · intro τ _ ne
    have d : P.B j m σ ∣ P.other j m τ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ _⟩)
    rw [map_mul,projector,P.atX_mono_zero d (P.fork_other j m τ).focus.2, zero_mul]
  · simp

end OAI.NumberTheory.RankCircuits.WPrism
