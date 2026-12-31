module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting

/-!
# Paying a pose at an ordinary quay

Uniform mooring for pairs whose one string traverses a fixed positive-depth
box and whose label stays in a compact set. Here both strings of a pair
are exactly the same up to the slot order, since we use an ordinary quake.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Filter MGL TopologicalSpace

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}

lemma moored (ho : q.shape.Ordinary) {d : ℝ} (hd : 0 < d) (x : q.String s)
    {K : Set (AutoSpace S.n F)} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ y : q.Pair,
      Tags.String.Box (Tags.depth p _) (fun _ => d) (y.string s) x →
      y.label ∈ K → y.Tier n ∧ y.Anchored ((n : ℝ) + 1)⁻¹ n := by
  obtain ⟨m,hm⟩ := x.exists_bounded
  obtain ⟨k,hk⟩ := S.levels.exists_superset_of_isCompact hK
  have : SeparableSpace (Tilt p (Cp p)) := Scope.tilt_separable _
  have anchor : ∀ᶠ n in atTop, x.Anchored d n := by
    apply Eventually.and
    · refine eventually_all.mpr fun i => ?_
      obtain ⟨n,h⟩ := (x.lat i).exists_anchored d
      exact (eventually_ge_atTop n).mono fun _ => h.mono le_rfl
    · refine eventually_all.mpr fun i => ?_
      obtain ⟨n,h⟩ := (x.aux i).exists_anchored d
      exact (eventually_ge_atTop n).mono fun _ => h.mono le_rfl
  have small : ∀ᶠ n : ℕ in atTop, ((n : ℝ)+1)⁻¹ ≤ d := by
    simpa only [one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hd)
  filter_upwards [eventually_ge_atTop m.toNat, eventually_ge_atTop k, anchor, small]
    with n hmn hkn h d' y hy ky
  refine ⟨⟨S.levels.subset hkn (hk ky), ?_⟩, ?_⟩
  · intro t
    unfold Tags.String.Bounded
    rw [(ordinary_pair ho y t s).lat _ (Fin.last _) (word_length_eq q q t s)]
    exact ((hy.lat _).bounded_iff hd).mpr (hm.weaken (by omega))
  · intro t
    refine Tags.String.Anchored.mono ?_ d' le_rfl
    constructor
    · intro i
      let j := Fin.cast (congrArg Nat.succ (word_length_eq q q t s)) i
      rw [(ordinary_pair ho y t s).lat _ j rfl]
      obtain ⟨r,rn,hr⟩ := h.1 j
      exact ⟨_,rn,(hy.lat j).trans hr⟩
    · intro i
      rw [(ordinary_pair ho y t s).aux i]
      obtain ⟨r,rn,hr⟩ := h.2 i
      exact ⟨_,rn,(hy.aux i).trans hr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
