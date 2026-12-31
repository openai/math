module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Rack

/-!
# Passing between layer formulations of tightness
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open Filter
open scoped Ac Topology

variable {C : Ac} [Abel C] [Measured C]
  {M : Type*} [GeneralizedBooleanAlgebra M] {Ω : M} {A : C}

/-- The mask costs are genuine limits. -/
def Settles (Ω : M) (K : M → Sb A) : Prop :=
  ∀ U, Tendsto (fun p : Finpartition Ω => ∑ a ∈ p.parts, gap U (K a))
    atBot (𝓝 (maskCost Ω K U))

theorem Fans.cost {I : Type*} [Finite I] {X : I → C} {r : Rack A X}
    {K : M → Sb A} {L : ∀ i, M → Sb (X i)} {U : Sb A} {V : ∀ i, Sb (X i)}
    (cut : Fans r U V) (ker : ∀ m, Fans r (K m) (fun i => L i m))
    (settles : ∀ i, Settles Ω (L i)) :
    maskCost Ω K U = ∑ᶠ i, maskCost Ω (L i) (V i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  apply Tendsto.limUnder_eq
  refine (tendsto_finsetSum _ fun i _ => settles i (V i)).congr fun p => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cut.gap_sum (ker a), finsum_eq_sum_of_fintype]

theorem cost_iso {B : C} (e : IsoA A B) {K : M → Sb A} {L : M → Sb B}
    {U : Sb A} {V : Sb B} (ker : ∀ m, e.hom.push (K m) = L m)
    (cut : e.hom.push U = V) :
    maskCost Ω K U = maskCost Ω L V := by
  subst V
  simp only [maskCost, ← ker, Mor.gap_gc, e.hom_monic.pull_push]

variable {Y : ℕ → C} {K : ∀ k, M → Sb (Y k)} {U : ∀ k, Sb (Y k)}
  {δ : ∀ k, Mor (Y k) (Y (k+1))}

theorem funded_iso {Z : ℕ → C} (e : ∀ k, IsoA (Y k) (Z k))
    {L : ∀ k, M → Sb (Z k)} {V : ∀ k, Sb (Z k)}
    {d : ∀ k, Mor (Z k) (Z (k+1))}
    (ker : ∀ k m, (e k).hom.push (K k m) = L k m)
    (cut : ∀ k, (e k).hom.push (U k) = V k)
    (map : ∀ k, δ k ≫ₐ (e (k+1)).hom = (e k).hom ≫ₐ d k) :
    Funded Ω K U δ ↔ Funded Ω L V d := by
  unfold Funded
  apply iff_of_eq
  refine congrArg₂ Saturates (funext fun k => cost_iso (e k) (ker k) (cut k))
    (funext fun k => cost_iso _ (ker (k+1)) ?_)
  rw [← Mor.seq_push, map, Mor.seq_push, cut]

theorem spin {I : ℕ → Type*} [∀ k, Finite (I k)] {X : ∀ k, I k → C}
    (r : ∀ k, Rack (Y k) (X k))
    {L : ∀ k i, M → Sb (X k i)} {V : ∀ k i, Sb (X k i)}
    {d : ∀ k j i, Mor (X k i) (X (k+1) j)}
    (ker : ∀ k m, Fans (r k) (K k m) (fun i => L k i m))
    (cut : ∀ k, Fans (r k) (U k) (V k))
    (map : ∀ k j i, entry (r k) (r (k+1)) (δ k) j i = d k j i) :
    Funded Ω K U δ ↔ Tight Ω L V d := by
  refine funded_iso (fun k => (r k).iso) (fun k m => (ker k m).iso)
    (fun k => (cut k).iso) (fun k => ?_)
  rw [← show entry _ _ _ = d k from funext fun j => funext fun i => map k j i]
  exact turn ..

private theorem mix_saturates {I : Type*} [Finite I]
    {m q : ℕ → ℝ} {n p : I → ℕ → ℝ}
    (hm : ∀ k, m k = ∑ᶠ i, n i k) (hq : ∀ k, q k = ∑ᶠ i, p i k)
    (s : ∀ i, Saturates (n i) (p i)) : Saturates m q := by
  let := Fintype.ofFinite I
  constructor
  · simp only [hm,hq,finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun i _ => (s i).zero
  · intro k
    simp only [hm,hq,finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (s i).succ k

theorem mix {I : Type*} [Finite I] {X : I → ℕ → C}
    (r : ∀ k, Rack (Y k) (fun i => X i k))
    {L : ∀ i k, M → Sb (X i k)} {V : ∀ i k, Sb (X i k)}
    {d : ∀ i k, Mor (X i k) (X i (k+1))}
    (ker : ∀ k m, Fans (r k) (K k m) (fun i => L i k m))
    (cut : ∀ k, Fans (r k) (U k) (fun i => V i k))
    (map : ∀ k, Lines (r k) (r (k+1)) (δ k) (fun i => d i k))
    (settles : ∀ k i, Settles Ω (L i k))
    (fund : ∀ i, Funded Ω (L i) (V i) (d i)) :
    Funded Ω K U δ :=
  mix_saturates (fun k => (cut k).cost (ker k) (settles k))
    (fun k => ((map k).push (cut k)).cost (ker (k+1)) (settles (k+1)))
    fund

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
