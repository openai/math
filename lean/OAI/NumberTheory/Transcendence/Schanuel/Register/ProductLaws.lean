module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Products

/-!
## Register products

Coherence recipe (arbitrary permuted product trees): `apply Growth.LimitState.eq_by_maps`,
then simp `Register.map_to_pair`, `Register.map_to_reindex`, etc. This leaves equivalence
of conjunctions over the leaves, matching when the lineup maps match.
See examples below.

The quantitative invariants, bands and order are multiplicative in the appropriate senses.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState
open scoped Alphabet unitInterval

variable {ι : Type} [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ}
variable {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

namespace Growth.LimitState

theorem eq_by_maps {x y : LimitState B Z}
    (h : ∀ z, Map (fun _ => id) z x ↔ Map (fun _ => id) z y) :
    x = y := by
  simp only [map_id_iff] at h
  exact le_antisymm ((h y).mpr le_rfl) ((h x).mp le_rfl)

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

theorem band_iff_relabel {l u} {e : ∀ i, Z i ≃ Y i} (he : B.QuasiAdditiveEquiv e) {x : LimitState B Z} :
    Band l u (relabel e x) ↔ Band l u x :=
  ⟨fun h => relabel_symm_cancel he x ▸ h.relabel he.symm, (·.relabel he)⟩

end Growth.LimitState

namespace Register

theorem map_to_conj {α : Type} [Finite α] {x : Register B n α} {z : LimitState B Z}
    {f : ∀ i, Z i → ComplexDigits (n i) α} :
    Map f z (conj x) ↔ Map (fun i p a => Line.bar _ (f i p a)) z x :=
  map_to_relabel (.addEquiv _)

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {x y : Register B n α}

variable (x y)

theorem length_reindex :
    length (reindex e x) = length x := by
  rw [reindex, length_relabel (.addEquiv _)]

theorem D_reindex :
    D (reindex e x) (reindex e y) = D x y := by
  simp only [reindex]
  rw [D_relabel (.addEquiv _)]

variable {x y}

theorem map_to_reindex {z : LimitState B Z} {f : ∀ i, Z i → ComplexDigits (n i) α'} :
    Map f z (reindex e x) ↔
      Map (fun i p a => f i p (e a)) z x :=
  map_to_relabel (.addEquiv _)

theorem reindex_le_reindex :
    reindex e x ≤ reindex e y ↔ x ≤ y := by
  simp only [reindex]
  rw [relabel_le_relabel (.addEquiv _)]

theorem reindex_mono (h : x ≤ y) :
    reindex e x ≤ reindex e y :=
  (reindex_le_reindex e).mpr h

theorem reindex_inj :
    reindex e x = reindex e y ↔ x = y := by
  simp only [le_antisymm_iff, reindex_le_reindex]

theorem reindex_anchor (t : ℝ) :
    reindex e (anchor B (fun i => ComplexDigits (n i) α) t) = anchor B (fun i => ComplexDigits (n i) α') t := by
  rw [reindex, relabel_anchor (.addEquiv _)]

theorem band_reindex {l u} :
    Band l u (reindex e x) ↔ Band l u x := by
  rw [reindex, band_iff_relabel (.addEquiv _)]

theorem represents_reindex {r : StateFamily B (fun i => ComplexDigits (n i) α)}
    (h : r.Represents x) :
    (r.run (fun _ => (ComplexDigits.reindex _ e).toEquiv)).Represents (reindex e x) :=
  h.run _

variable (x y)

theorem conj_reindex :
    conj (reindex e x) = reindex e (conj x) := by
  apply eq_by_maps
  intro z
  simp only [map_to_reindex, map_to_conj]

theorem shift_reindex (t : ℝ) :
    shift (reindex e x) t = reindex e (shift x t) := by
  unfold reindex
  rw [← relabel_shift (.addEquiv _)]

theorem geo_reindex (t : I) :
    geo (reindex e x) (reindex e y) t = reindex e (geo x y t) := by
  unfold reindex
  rw [← relabel_geo (.addEquiv _)]

theorem reindex_inf :
    reindex e (x ⊓ y) = reindex e x ⊓ reindex e y := by
  unfold reindex
  rw [relabel_inf (.addEquiv _)]

theorem reindex_sup :
    reindex e (x ⊔ y) = reindex e x ⊔ reindex e y := by
  unfold reindex
  rw [relabel_sup (.addEquiv _)]

theorem clip_reindex (l u : ℝ) :
    clip l u (reindex e x) = reindex e (clip l u x) := by
  simp only [clip, reindex_inf, reindex_sup, reindex_anchor]

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {x₁ y₁ : Register B n α₁} {x₂ y₂ : Register B n α₂}

variable (x₁ y₁ x₂ y₂)

theorem length_pair :
    length (pair x₁ x₂) = length x₁ + length x₂ := by
  rw [pair, length_relabel (.addEquiv _), length_pack]

theorem D_pair :
    D (pair x₁ x₂) (pair y₁ y₂) = D x₁ y₁ + D x₂ y₂ := by
  simp only [pair]
  rw [D_relabel (.addEquiv _), D_pack]

variable {x₁ y₁ x₂ y₂}

theorem map_to_pair {z : LimitState B Z} {f : ∀ i, Z i → ComplexDigits (n i) (α₁ ⊕ α₂)} :
    Map f z (pair x₁ x₂) ↔
      Map (fun i p a => f i p (Sum.inl a)) z x₁ ∧ Map (fun i p a => f i p (Sum.inr a)) z x₂ :=
  (map_to_relabel (.addEquiv _)).trans map_to_pack

theorem pair_le_pair :
    pair x₁ x₂ ≤ pair y₁ y₂ ↔ x₁ ≤ y₁ ∧ x₂ ≤ y₂ := by
  simp only [pair]
  rw [relabel_le_relabel (.addEquiv _), pack_le_iff]

theorem pair_mono (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    pair x₁ x₂ ≤ pair y₁ y₂ :=
  pair_le_pair.mpr ⟨h₁,h₂⟩

theorem pair_inj :
    pair x₁ x₂ = pair y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  simp only [le_antisymm_iff, pair_le_pair]
  exact and_and_and_comm

theorem pair_anchor (t : ℝ) :
    pair (anchor B (fun i => ComplexDigits (n i) α₁) t) (anchor B (fun i => ComplexDigits (n i) α₂) t) =
      anchor B (fun i => ComplexDigits (n i) (α₁ ⊕ α₂)) t := by
  rw [pair, pack_anchor, relabel_anchor (.addEquiv _)]

theorem band_pair {l u} :
    Band l u (pair x₁ x₂) ↔ Band l u x₁ ∧ Band l u x₂ := by
  rw [pair, band_iff_relabel (.addEquiv _), band_pack]

theorem represents_pair {r₁ : StateFamily B (fun i => ComplexDigits (n i) α₁)} {r₂ : StateFamily B (fun i => ComplexDigits (n i) α₂)}
    (h₁ : r₁.Represents x₁) (h₂ : r₂.Represents x₂) :
    ((StateFamily.pack r₁ r₂).run (fun _ => (ComplexDigits.binary _ α₁ α₂).symm.toEquiv)).Represents (pair x₁ x₂) :=
  (h₁.pack h₂).run _

variable (x₁ x₂ y₁ y₂)

theorem conj_pair :
    conj (pair x₁ x₂) = pair (conj x₁) (conj x₂) := by
  apply eq_by_maps
  intro z
  simp only [map_to_pair, map_to_conj]

theorem shift_pair (t : ℝ) :
    shift (pair x₁ x₂) t = pair (shift x₁ t) (shift x₂ t) := by
  unfold pair
  rw [← relabel_shift (.addEquiv _), shift_pack]

theorem geo_pair (t : I) :
    geo (pair x₁ x₂) (pair y₁ y₂) t = pair (geo x₁ y₁ t) (geo x₂ y₂ t) := by
  unfold pair
  rw [← relabel_geo (.addEquiv _), geo_pack]

theorem pair_inf :
    pair (x₁ ⊓ y₁) (x₂ ⊓ y₂) = pair x₁ x₂ ⊓ pair y₁ y₂ := by
  unfold pair
  rw [pack_inf, relabel_inf (.addEquiv _)]

theorem pair_sup :
    pair (x₁ ⊔ y₁) (x₂ ⊔ y₂) = pair x₁ x₂ ⊔ pair y₁ y₂ := by
  unfold pair
  rw [pack_sup, relabel_sup (.addEquiv _)]

theorem clip_pair (l u : ℝ) :
    clip l u (pair x₁ x₂) = pair (clip l u x₁) (clip l u x₂) := by
  simp only [clip, pair_inf, pair_sup, pair_anchor]

end

section

variable {J : Type} {α : J → Type} [∀ j, Finite (α j)]
variable {x y : ∀ j, Register B n (α j)}

variable (x y)

theorem length_deck [Fintype J] :
    length (deck x) = ∑ j, length (x j) := by
  rw [deck, length_relabel (.addEquiv _), length_packPi]

theorem D_deck [Fintype J] :
    D (deck x) (deck y) = ∑ j, D (x j) (y j) := by
  simp only [deck]
  rw [D_relabel (.addEquiv _), D_packPi]

variable {x y}
variable [Finite J]

theorem map_to_deck {z : LimitState B Z} {f : ∀ i, Z i → ComplexDigits (n i) (Sigma α)} :
    Map f z (deck x) ↔
      ∀ j, Map (fun i p a => f i p (Sigma.mk j a)) z (x j) :=
  (map_to_relabel (.addEquiv _)).trans map_to_packPi

theorem deck_le_deck :
    deck x ≤ deck y ↔ ∀ j, (x j) ≤ (y j) := by
  simp only [deck]
  rw [relabel_le_relabel (.addEquiv _), packPi_le_iff]

theorem deck_mono (h : ∀ j, x j ≤ y j) :
    deck x ≤ deck y :=
  deck_le_deck.mpr h

theorem deck_inj :
    deck x = deck y ↔ ∀ j, (x j) = (y j) := by
  simp only [le_antisymm_iff, deck_le_deck, forall_and]

theorem deck_anchor (t : ℝ) :
    deck (fun j => anchor B (fun i => ComplexDigits (n i) (α j)) t) = anchor B (fun i => ComplexDigits (n i) (Sigma α)) t := by
  rw [deck, packPi_anchor, relabel_anchor (.addEquiv _)]

theorem band_deck {l u} :
    Band l u (deck x) ↔ l ≤ u ∧ ∀ j, Band l u (x j) := by
  rw [deck, band_iff_relabel (.addEquiv _), band_packPi]

theorem represents_deck {r : ∀ j, StateFamily B (fun i => ComplexDigits (n i) (α j))}
    (h : ∀ j, (r j).Represents (x j)) :
    ((StateFamily.packPi r).run (fun _ => (ComplexDigits.sigma _ α).symm.toEquiv)).Represents (deck x) :=
  (StateFamily.Represents.packPi h).run _

variable (x y)

theorem conj_deck :
    conj (deck x) = deck (fun j => conj (x j)) := by
  apply eq_by_maps
  intro z
  simp only [map_to_deck, map_to_conj]

theorem shift_deck (t : ℝ) :
    shift (deck x) t = deck (fun j => shift (x j) t) := by
  unfold deck
  rw [← relabel_shift (.addEquiv _), shift_packPi]

theorem geo_deck (t : I) :
    geo (deck x) (deck y) t = deck (fun j => geo (x j) (y j) t) := by
  unfold deck
  rw [← relabel_geo (.addEquiv _), geo_packPi]

theorem deck_inf :
    deck (fun j => (x j) ⊓ (y j)) = deck x ⊓ deck y := by
  unfold deck
  rw [packPi_inf, relabel_inf (.addEquiv _)]

theorem deck_sup :
    deck (fun j => (x j) ⊔ (y j)) = deck x ⊔ deck y := by
  unfold deck
  rw [packPi_sup, relabel_sup (.addEquiv _)]

theorem clip_deck (l u : ℝ) :
    clip l u (deck x) = deck (fun j => clip l u (x j)) := by
  simp only [clip, deck_inf, deck_sup, deck_anchor]

end

section

variable {J : Type}
variable {x y : J → Register B n Unit}

variable (x y)

theorem length_lineup [Fintype J] :
    length (lineup x) = ∑ j, length (x j) := by
  rw [lineup, length_relabel (.addEquiv _), length_packPi]

theorem D_lineup [Fintype J] :
    D (lineup x) (lineup y) = ∑ j, D (x j) (y j) := by
  simp only [lineup]
  rw [D_relabel (.addEquiv _), D_packPi]

variable {x y}
variable [Finite J]

theorem map_to_lineup {z : LimitState B Z} {f : ∀ i, Z i → ComplexDigits (n i) J} :
    Map f z (lineup x) ↔
      ∀ j, Map (fun i p _ => f i p j) z (x j) :=
  (map_to_relabel (.addEquiv _)).trans map_to_packPi

theorem lineup_le_lineup :
    lineup x ≤ lineup y ↔ ∀ j, (x j) ≤ (y j) := by
  simp only [lineup]
  rw [relabel_le_relabel (.addEquiv _), packPi_le_iff]

theorem lineup_mono (h : ∀ j, x j ≤ y j) :
    lineup x ≤ lineup y :=
  lineup_le_lineup.mpr h

theorem lineup_inj :
    lineup x = lineup y ↔ ∀ j, (x j) = (y j) := by
  simp only [le_antisymm_iff, lineup_le_lineup, forall_and]

theorem lineup_anchor (t : ℝ) :
    lineup (fun _ => anchor B (fun i => ComplexDigits (n i) Unit) t) = anchor B (fun i => ComplexDigits (n i) J) t := by
  rw [lineup, packPi_anchor, relabel_anchor (.addEquiv _)]

theorem band_lineup {l u} :
    Band l u (lineup x) ↔ l ≤ u ∧ ∀ j, Band l u (x j) := by
  rw [lineup, band_iff_relabel (.addEquiv _), band_packPi]

theorem represents_lineup {r : J → StateFamily B (fun i => ComplexDigits (n i) Unit)}
    (h : ∀ j, (r j).Represents (x j)) :
    ((StateFamily.packPi r).run (fun _ => (ComplexDigits.singles _ J).symm.toEquiv)).Represents (lineup x) :=
  (StateFamily.Represents.packPi h).run _

variable (x y)

theorem conj_lineup :
    conj (lineup x) = lineup (fun j => conj (x j)) := by
  apply eq_by_maps
  intro z
  simp only [map_to_lineup, map_to_conj]

theorem shift_lineup (t : ℝ) :
    shift (lineup x) t = lineup (fun j => shift (x j) t) := by
  unfold lineup
  rw [← relabel_shift (.addEquiv _), shift_packPi]

theorem geo_lineup (t : I) :
    geo (lineup x) (lineup y) t = lineup (fun j => geo (x j) (y j) t) := by
  unfold lineup
  rw [← relabel_geo (.addEquiv _), geo_packPi]

theorem lineup_inf :
    lineup (fun j => (x j) ⊓ (y j)) = lineup x ⊓ lineup y := by
  unfold lineup
  rw [packPi_inf, relabel_inf (.addEquiv _)]

theorem lineup_sup :
    lineup (fun j => (x j) ⊔ (y j)) = lineup x ⊔ lineup y := by
  unfold lineup
  rw [packPi_sup, relabel_sup (.addEquiv _)]

theorem clip_lineup (l u : ℝ) :
    clip l u (lineup x) = lineup (fun j => clip l u (x j)) := by
  simp only [clip, lineup_inf, lineup_sup, lineup_anchor]

end

/-! ### Coherence -/

variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

@[simp] theorem reindex_refl (x : Register B n α) : reindex (Equiv.refl α) x = x :=
  relabel_refl _

theorem reindex_trans (e : α ≃ β) (d : β ≃ γ) (x : Register B n α) :
    reindex (e.trans d) x = reindex d (reindex e x) := by
  apply eq_by_maps
  intro z
  simp only [map_to_reindex, Equiv.trans_apply]

@[simp] theorem reindex_symm_cancel (e : α ≃ β) (x : Register B n α) :
    reindex e.symm (reindex e x) = x := by rw [← reindex_trans]; simp

@[simp] theorem reindex_symm_cancel' (e : α ≃ β) (x : Register B n β) :
    reindex e (reindex e.symm x) = x := reindex_symm_cancel e.symm x

@[simp] theorem lineup_unit (x : Unit → Register B n Unit) : lineup x = x () := by
  apply eq_by_maps
  intro z
  rw [map_to_lineup]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem reindex_lineup (e : α ≃ β) (x : α → Register B n Unit) :
    reindex e (lineup x) = lineup (fun j => x (e.symm j)) := by
  apply eq_by_maps
  intro z
  simp only [map_to_reindex, map_to_lineup]
  exact e.forall_congr (fun a => by rw [e.symm_apply_apply])

theorem lineup_sum (x : α ⊕ β → Register B n Unit) :
    lineup x = pair (lineup (fun a => x (.inl a))) (lineup (fun b => x (.inr b))) := by
  apply eq_by_maps
  intro z
  simp only [map_to_lineup, map_to_pair, Sum.forall]

theorem lineup_sigma {β : α → Type} [∀ a, Finite (β a)] (x : Sigma β → Register B n Unit) :
    lineup x = deck (fun a => lineup (fun b => x ⟨a,b⟩)) := by
  apply eq_by_maps
  intro z
  simp only [map_to_lineup, map_to_deck, Sigma.forall]

theorem reindex_swap (x : Register B n α) (y : Register B n β) :
    reindex (Equiv.sumComm α β) (pair x y) = pair y x := by
  apply eq_by_maps
  intro z
  simp only [map_to_pair, map_to_reindex]
  exact and_comm

theorem reindex_assoc (x : Register B n α) (y : Register B n β) (z : Register B n γ) :
    reindex (Equiv.sumAssoc α β γ) (pair (pair x y) z) = pair x (pair y z) := by
  apply eq_by_maps
  intro w
  simp only [map_to_pair, map_to_reindex]
  exact and_assoc

theorem reindex_pair {α' β' : Type} [Finite α'] [Finite β']
    (e : α ≃ α') (d : β ≃ β') (x : Register B n α) (y : Register B n β) :
    reindex (e.sumCongr d) (pair x y) = pair (reindex e x) (reindex d y) := by
  apply eq_by_maps
  intro z
  simp only [map_to_pair, map_to_reindex]
  rfl

end Register
end OAI.NumberTheory.Transcendence.Schanuel
