module

public import OAI.NumberTheory.ShaAV.Mark.Columns
public import OAI.NumberTheory.ShaAV.Polar.Bertini

/-! ## Generic robustness after arbitrary full-rank reparametrization -/

@[expose] public section
noncomputable section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {p : Nat.Primes}

/-- Genericity statement ready for `Mark.avoid`. The new parameters can all
be taken to be rational integers, hence fixed under all automorphisms. -/
def Robust (X : AV) (L : ℕ) (e : Pad p) : Prop :=
  ∀ (r : Fin X.g → Row X L) (T : Row X L →ₗ[ℂ] Row X L),
  Function.Surjective T →
    ∃ c : Fin X.g → Row X L,
      (∀ i j, (World.fin e).v (c i j) ≤ 1) ∧
      (∀ σ : AutC, ∀ i, σ ∘ c i = c i) ∧
      ∀ b : Fin X.g → Row X L, (∀ i j, (World.fin e).v (b i j - c i j) < 1) →
        X.Transverse L (fun i => (rowForm X L (r i + T (b i))).val)

private lemma residue_grid (e : Pad p) :
    ∃ s : Finset ℂ, s.card = p.val ∧ (∀ x ∈ s, (World.fin e).v x ≤ 1) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ (World.fin e).v (x-y)) ∧
      (∀ σ : AutC, ∀ x ∈ s, σ x = x) := by
  classical
  let s := (Finset.range p.val).image (fun n : ℕ => (n : ℂ))
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · simp [s, Finset.card_image_of_injective _ Nat.cast_injective]
  · simp only [s, Finset.mem_image, Finset.mem_range]
    rintro _ ⟨n,-,rfl⟩
    mist
  · have aux (m n : ℕ) (hm : m < p.val) (h : n < m) :
        (World.fin e).v ((m : ℂ) - n) = 1 := by
      rw [← Nat.cast_sub h.le, World.v_nat_unit]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simp only [s, Finset.mem_image, Finset.mem_range]
    rintro _ ⟨m,hm,rfl⟩ _ ⟨n,hn,rfl⟩ hne
    rcases lt_trichotomy n m with h|rfl|h
    · exact (aux m n hm h).ge
    · exact (hne rfl).elim
    · rw [(World.fin e).v.map_sub]
      exact (aux n m hn h).ge
  · simp [s]

lemma robust [BertiniTheory] (X : AV) :
    ∃ C : ℕ, ∀ L (p : Nat.Primes), (L+2)^C < p.val → ∀ e : Pad p, Robust X L e := by
  classical
  obtain ⟨C,hC⟩ := BertiniTheory.bertini X
  refine ⟨C, ?_⟩
  intro L p hp e r T hT
  obtain ⟨s,hcard,hbound,hsep,hfixed⟩ := residue_grid e
  let U := (X.forms L).subtype.comp ((rowForm X L).comp T)
  let u := fun j => U (Pi.single j 1)
  have map (a : Row X L) : U a = ∑ j, a j • u j := by
    have dec : a = ∑ j, a j • Pi.single j (1 : ℂ) := by
      funext j
      simp [Pi.single_apply]
    simpa [u] using congrArg U dec
  have basepoint x : ∃ j, u j x ≠ 0 := by
    obtain ⟨a,ha⟩ := rowForm_word X L x
    obtain ⟨b,rfl⟩ := hT a
    change U b x ≠ 0 at ha
    by_contra! h
    simp [map, h] at ha
  obtain ⟨c,hc,hgen⟩ := hC (fun i => (rowForm X L (r i)).val) u
    (fun i => (rowForm X L (r i)).property)
    (fun j => (rowForm X L (T (Pi.single j 1))).property)
    basepoint (World.fin e).v Mist.Ultra.na s hbound hsep (hcard.symm ▸ hp)
  refine ⟨c, fun i j => hbound _ (hc i j), ?_, ?_⟩
  · exact fun σ i => funext fun j => hfixed σ _ (hc i j)
  intro b hb
  have h (i) : (rowForm X L (r i + T (b i))).val =
      (rowForm X L (r i)).val + ∑ j, b i j • u j := by
    rw [← map, map_add]
    rfl
  simp only [h]
  exact hgen b hb

end SAV.Mark
