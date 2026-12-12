module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Syntax

/-!
# Products of wires

Syntax for the common input and some bookkeeping for dimensions and temperatures.
References and credits as in `Syntax`; also using ideas of
`OAI.NumberTheory.Transcendence.Schanuel.{Cal.Cost,Can.Lay}` (size and layout control).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Filter OAI.NumberTheory.Transcendence.Schanuel.Presentation PeriodBounds Tensor

variable {ι : Type}

/-- Log-dimension control on the signal scale in either paper.
`step` is the cloud placement unit, `k` the outer scale, `R` the signal unit, `N` a bound.
Through cloud, the condition is eventual with respect to the specified filter. -/
def Crew (step : ι → ℝ) (ℓ : Filter ι) (k R N : ℝ) (X : Reg ι) : Prop :=
  ∀ᶠ i in ℓ, (step i)^2 * Real.log (Fintype.card (X i)) ≤ N * (R / k)^2

namespace Crew

variable {step : ι → ℝ} {ℓ : Filter ι} {k R N M : ℝ} {X Y : Reg ι}

lemma mono (hx : Crew step ℓ k R N X) (h : N ≤ M) : Crew step ℓ k R M X :=
  Filter.Eventually.mono hx fun _ hx => hx.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

lemma narrow (hx : Crew step ℓ k R N X) {ℓ' : Filter ι} (h : ℓ' ≤ ℓ) :
    Crew step ℓ' k R N X := h hx

lemma of_card (hx : Crew step ℓ k R N X)
    (h : ∀ᶠ i in ℓ, Fintype.card (Y i) ≤ Fintype.card (X i)) : Crew step ℓ k R N Y := by
  filter_upwards [hx, h] with i hx h
  refine le_trans ?_ hx
  gcongr

lemma perm (hx : Crew step ℓ k R N X) (e : ∀ i, X i ≃ Y i) : Crew step ℓ k R N Y :=
  hx.of_card (.of_forall fun i => (Fintype.card_congr (e i)).ge)

lemma prod (hx : Crew step ℓ k R N X) (hy : Crew step ℓ k R M Y) :
    Crew step ℓ k R (N + M) (X.prod Y) := by
  filter_upwards [hx, hy] with i hx hy
  change _ * Real.log (Fintype.card (X i × Y i)) ≤ _
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    mul_add, add_mul]
  exact add_le_add hx hy

lemma fst (h : Crew step ℓ k R N (X.prod Y)) : Crew step ℓ k R N X :=
  h.of_card (.of_forall fun _ => Fintype.card_le_of_surjective Prod.fst Prod.fst_surjective)

lemma snd (h : Crew step ℓ k R N (X.prod Y)) : Crew step ℓ k R N Y :=
  h.of_card (.of_forall fun _ => Fintype.card_le_of_surjective Prod.snd Prod.snd_surjective)

end Crew

/-- A through-index product of wires, on a specified register.
We allow explicit permutations in the syntax itself for ease of constructing
the product on a prescribed register. They can be considered part of matching
the factor labels to register coordinates. -/
inductive Cable : Reg ι → Type 1
  | O (X) : Cable X
  | wire (X) (t : ι → ℝ) : Cable X
  | tensor {X Y} (b : Cable X) (c : Cable Y) : Cable (X.prod Y)
  | perm {X Y : Reg ι} (e : ∀ i, X i ≃ Y i) (b : Cable X) : Cable Y

namespace Cable

@[simp] def depth : {X : Reg ι} → Cable X → ℕ
  | _, .O .. => 0
  | _, .wire .. => 0
  | _, .tensor b c => max b.depth c.depth + 1
  | _, .perm _ b => b.depth + 1

/-- Power dimensions on all wire factors, absolute temperature bound. -/
@[simp] def Format (L : ℕ) (T : ℝ) : {X : Reg ι} → Cable X → Prop
  | _, .O .. => True
  | _, .wire X t => Powered L X ∧ ∀ i, |t i| ≤ T
  | _, .tensor b c => b.Format L T ∧ c.Format L T
  | _, .perm _ b => b.Format L T

/-- Cloud layout for a cable at a given index, using the specified placement units. -/
@[simp] def layout :
    {X : Reg ι} → Cable X → (ι → ℝ) → (i : ι) → Layout ℝ (X i)
  | _, .O .., _, _ => .atom 0 _
  | _, .wire _ t, step, i => .atom (step i * t i) _
  | _, .tensor b c, step, i => (b.layout step i).prod (c.layout step i)
  | _, .perm e b, step, i => (b.layout step i).comap (e i).symm

variable {X : Reg ι}

/-- Bundle as a modem with the register as port. -/
abbrev modem (b : Cable X) (step : ι → ℝ) (i : ι) : PortLayout where
  port := X i
  net := b.layout step i

variable {L : ℕ} {T T' : ℝ}

lemma Format.mono {b : Cable X} (h : b.Format L T) (hle : T ≤ T') : b.Format L T' := by
  induction b with
  | O => trivial
  | wire => exact ⟨h.1, fun _ => (h.2 _).trans hle⟩
  | tensor _ _ i j => exact ⟨i h.1, j h.2⟩
  | perm _ _ i => exact i h

lemma Format.rad_le {b : Cable X} (h : b.Format L T) (hT : 0 ≤ T)
    (step : ι → ℝ) (i : ι) (hs : 0 ≤ step i) :
    (b.modem step i).rad ≤ step i * T := by
  induction b with
  | O X =>
    refine (PortLayout.rad_atom_le 0 (X i)).trans ?_
    rw [abs_zero]
    exact mul_nonneg hs hT
  | wire X t =>
    refine (PortLayout.rad_atom_le (step i * t i) (X i)).trans ?_
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (h.2 i) hs
  | tensor b c ih jh =>
    exact (PortLayout.rad_prod_le (b.modem step i) (c.modem step i)).trans
      (max_le (ih h.1) (jh h.2))
  | perm e b ih =>
    refine (PortLayout.rad_le_iff ..).mpr fun y hy => ((PortLayout.le_rad (b.modem step i)) ?_).trans (ih h)
    simpa only [modem, PortLayout.mem_sites, layout, Layout.supp_comap] using hy

lemma ncard_supp_le (b : Cable X) (step : ι → ℝ) (i : ι) :
    (b.layout step i).supp.ncard ≤ 2^b.depth := by
  induction b with
  | O X =>
    simpa [layout] using Set.ncard_le_ncard (Layout.supp_atom (0:ℝ) (X i))
  | wire X t =>
    simpa [layout] using Set.ncard_le_ncard (Layout.supp_atom (step i * t i) (X i))
  | tensor b c ih jh =>
    rw [layout, depth, pow_succ, mul_two]
    refine (Set.ncard_le_ncard (Layout.supp_prod ..)
      (Set.Finite.union (Layout.finite_supp ..) (Layout.finite_supp ..))).trans
        ((Set.ncard_union_le ..).trans ((add_le_add ih jh).trans ?_))
    exact add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left ..))
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  | perm e b ih =>
    rw [layout, Layout.supp_comap, depth]
    exact ih.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

lemma sites_card_le (b : Cable X) (step : ι → ℝ) (i : ι) :
    (b.modem step i).sites.card ≤ 2^b.depth + 1 := by
  unfold PortLayout.sites
  refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
  rw [← Set.ncard_eq_toFinset_card (hs := Layout.finite_supp _)]
  exact b.ncard_supp_le step i

end Cable
end OAI.NumberTheory.Transcendence.VolumeComparison
