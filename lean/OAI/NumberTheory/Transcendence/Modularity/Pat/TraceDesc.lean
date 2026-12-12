module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Trace
public import OAI.NumberTheory.Transcendence.Modularity.TesterLocal

/-!
# Descending traces to a covering family

It is convenient internally to work with `Traces` on an oversized tester.
For applications we want testers on exactly the packets with positive
multiplicity for at least one character.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local IsLocalRing

namespace tester

variable {p : Primes} {I J : Type*} (O : Type*) [CommRing O] [Algebra O (OBar p)]
variable {r : I → GR GQ (OBar p)} {ρ : Res p} (hr : ∀ i, (r i).reduceBar = ρ.toBar)


theorem reindex_gap (f : J → I) (q : Primes) :
    reindex O r f (gap O r q) = gap O (r ∘ f) q := rfl

theorem map_tiny_le (f : J → I) :
    Ideal.map (reindex O r f) (tiny O r) ≤ tiny O (r ∘ f) :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx =>
    (mem_tiny O _).mpr fun j => (mem_tiny O _).mp hx (f j)

include hr

theorem mem_tiny_iff (x : tester O r) (i : I) :
    x ∈ tiny O r ↔ eval O r i x ∈ maximalIdeal (OBar p) := by
  rw [mem_tiny]
  refine ⟨fun h => h i, fun h j => ?_⟩
  obtain ⟨a, ha⟩ := exists_residue O hr x
  rw [← residue_eq_zero_iff, ha, ← ha i]
  rwa [residue_eq_zero_iff]

theorem map_tiny (f : J → I) :
    Ideal.map (reindex O r f) (tiny O r) = tiny O (r ∘ f) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact Subsingleton.elim ..
  refine le_antisymm (map_tiny_le O f) fun x hx => ?_
  obtain ⟨j⟩ := hJ
  obtain ⟨y,rfl⟩ := reindex_surjective O r f x
  exact Ideal.mem_map_of_mem _ ((mem_tiny_iff O hr _ (f j)).mpr
    ((mem_tiny O _).mp hx j))

theorem tiny_eq_maximalIdeal [Finite I] [Nonempty I]
    [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O (OBar p)] [IsLocalRing (tester O r)] :
    tiny O r = maximalIdeal (tester O r) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have := isLocalHom_eval O hr i
  ext x
  rw [mem_tiny_iff O hr _ i]
  change ¬IsUnit _ ↔ ¬IsUnit _
  rw [isUnit_map_iff]

end tester

namespace Pat

variable {p : Primes} {u : ℕ} {J : Type}
variable {F : CoeffField p} {L : ℕ → ℕ} {Q : Finset Primes}
variable {I I' : Type}

theorem HasTrace.descend [Finite J] {r : I → GR GQ (OBar p)}
    {μ : DChar p u J → I → ℕ} (h : HasTrace F L Q r μ) {ρ : Res p}
    (hr : ∀ i, (r i).reduceBar = ρ.toBar)
    (f : I' → I) (hf : Function.Injective f)
    (hs : ∀ χ i, i ∉ Set.range f → μ χ i = 0) :
    HasTrace F L Q (r ∘ f) (fun χ => μ χ ∘ f) := by
  obtain ⟨τ, he, hn⟩ := h
  let R := tester.reindex (integers F) r f
  have hR : Function.Surjective R := tester.reindex_surjective (integers F) r f
  have hd (χ) (x) : Lambda.eval χ (τ x) =
      ∑ᶠ i, (2 : Qpbar p) * (μ χ ∘ f) i *
        (tester.eval (integers F) (r ∘ f) i (R x) : Qpbar p) := by
    let a i := (2 : Qpbar p) * μ χ i * (tester.eval (integers F) r i x : Qpbar p)
    rw [he]
    change ∑ᶠ i, a i = ∑ᶠ i, a (f i)
    rw [← finsum_mem_range hf, finsum_mem_def]
    exact finsum_congr fun i => by
      by_cases hi : i ∈ Set.range f
      · simp [hi]
      · simp [hi, a, hs χ i hi]
  have hker : R.toLinearMap.ker ≤ τ.ker := by
    intro x hx
    change R x = 0 at hx
    exact Lambda.ext_of_eval (Qpbar p) (by intro a b h; exact Subtype.ext (Subtype.ext h))
      (fun χ => by rw [hd, hx]; simp)
  let e := R.toLinearMap.quotKerEquivOfSurjective hR
  let t := (R.toLinearMap.ker.liftQ τ hker).comp e.symm.toLinearMap
  have ht x : t (R x) = τ x := by
    change R.toLinearMap.ker.liftQ τ hker (e.symm (e (R.toLinearMap.ker.mkQ x))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨t, fun χ x => ?_, fun b n x hx => ?_⟩
  · obtain ⟨y,rfl⟩ := hR x
    rw [ht,hd]
  · rw [← tester.map_tiny _ hr, ← Ideal.map_pow] at hx
    obtain ⟨y,hy,rfl⟩ := (Ideal.mem_map_iff_of_surjective R hR).mp hx
    have hgap q : tester.gap (integers F) (r ∘ f) q =
        R (tester.gap (integers F) r q) := rfl
    simp only [hgap, ← map_prod, ← map_pow, ← map_mul, ht]
    exact hn b n y hy

/-- Descend to an attached family covering all entries of positive multiplicity. -/
theorem Traces.descend [Finite J] {ρ : Res p} {w : Finset (ℕ × ℕ)}
    {μ : DChar p u J → Entry → ℕ} (h : Traces F L Q ρ w μ)
    (hex : ∀ e : Entry, e.Residual ρ → ∃ r, e.Attached ρ r)
    {S : Set Entry}
    (hS : ∀ e ∈ S, (e.m, e.i) ∈ w ∧ e.Residual ρ)
    (hs : ∀ χ (e : Entry), e.Residual ρ → (e.m,e.i) ∈ w → 0 < μ χ e → e ∈ S)
    (r : S → GR GQ (OBar p))
    (hr : ∀ i : S, i.1.Attached ρ (r i)) :
    HasTrace F L Q r (fun χ i => μ χ i.1) := by
  classical
  let r' (i : Rows ρ) :=
    if hi : i.1 ∈ S then r ⟨i.1,hi⟩ else (hex i.1 i.2).choose
  have hr' (i : Rows ρ) : i.1.Attached ρ (r' i) := by
    unfold r'
    split
    · exact hr ⟨i.1,‹_›⟩
    · exact (hex i.1 i.2).choose_spec
  let f (i : S) : Rows ρ := ⟨i.1, (hS i.1 i.2).2⟩
  have hf : Function.Injective f :=
    fun _ _ he => Subtype.ext (congrArg (Subtype.val : Rows ρ → _) he)
  have hre : r' ∘ f = r := funext fun i => dite_eq_left i.2
  have he : (fun χ (i : S) => μ χ i.1) =
      fun χ => rowsMult ρ w (μ χ) ∘ f := by
    funext χ i
    exact (ite_eq_left (hS i.1 i.2).1).symm
  rw [he, ← hre]
  apply (RowTrace.hasTrace h r' hr').descend (fun i => (hr' i).reduce) f hf
  intro χ i hi
  unfold rowsMult
  split
  · rename_i hw
    exact Nat.eq_zero_of_not_pos (fun hg => hi ⟨⟨_,hs χ i.1 i.2 hw hg⟩,rfl⟩)
  · rfl

end Pat
end OAI.NumberTheory.Transcendence.Modularity
