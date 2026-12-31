module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AbelBipro
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
import OAI.Topology.Langlands.LatticeFiniteLimit

/-!
# Observation-independent kernel estimate for a generating family

For detection (see DetectAPI), the algebraic step passing from finite presentations
to the family. The key input is quantitative: compare view `μ` with a reference view
`V`, for a pair of maps f,g such that Vg factors through Vf. For a in the kernel of f
(i.e., a;f=0), the rank of μ(a;g) must be bounded in terms of the colength of
im(Vf). Then in a generating family fᵢ with common factor Vgᵢ=d∘Vfᵢ, actually
μ(a;gᵢ)=0 for each i and a with a;fᵢ=0. The proof takes the finite direct sum,
uses the estimate and passes to the limit.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect

open Topology.Langlands

open scoped Ac RankMetric _root_.Topology
open Filter

variable {C E S : Ac} [Abel E] [Measured E]
variable (μ V : AF C E) (w : AF S C) (B : C)
  (d : Mor (V B) (V B))

@[expose]
def Estimate (D : ℝ) : Prop :=
  ∀ (X : S) (U : C) (a : Mor U (w X)) (f g : Mor (w X) B),
    a ≫ₐ f = 0 → V.map f ≫ₐ d = V.map g →
    (len E).rk (μ.map (a ≫ₐ g)) ≤ D * (len E (V B) - (len E).rk (V.map f))

variable {μ V w B d} {D : ℝ}
variable (hD : 0 ≤ D) (e : Estimate μ V w B d D)
variable {M : Type*} {Y : S}
  (f g : M → Mor (w Y) B)
  (fac : ∀ i, V.map (f i) ≫ₐ d = V.map (g i))
variable (i : M) {U : C} (a : Mor U (w Y)) (z : a ≫ₐ f i = 0)

include hD e fac z

private theorem finite_bound
    (s : Finset M) (hi : i ∈ s) :
    (len E).rk (μ.map (a ≫ₐ g i)) ≤
      D * (len E (V B) - rk (s.sup (fun j => (V.map (f j)).range))) := by
  let copies : s → S := fun _ => Y
  let A := w (bipro copies)
  let leg (j : s) : Mor (w Y) A := w.map (bipro.incl copies j)
  let desc (k : M → Mor (w Y) B) : Mor A B :=
    (w.biproIso copies).hom ≫ₐ bipro.desc (fun j : s => k j)
  have on_leg k j : leg j ≫ₐ desc k = k j := by
    dsimp only [leg, desc]
    rw [w.incl_biproIso_hom_seq, bipro.incl_desc]
  have hfac : V.map (desc f) ≫ₐ d = V.map (desc g) := by
    apply (V.mapBipro (w.mapBipro (biproData copies))).ext_out
    intro j
    change V.map (leg j) ≫ₐ _ = V.map (leg j) ≫ₐ _
    rw [← Mor.seq_assoc, ← V.map_seq, on_leg, fac, ← V.map_seq, on_leg]
  let k : s := ⟨i, hi⟩
  have hz : (a ≫ₐ leg k) ≫ₐ desc f = 0 := by rw [Mor.seq_assoc, on_leg]; exact z
  have r := e _ _ _ _ _ hz hfac
  rw [Mor.seq_assoc, on_leg] at r
  apply le_trans r
  apply mul_le_mul_of_nonneg_left _ hD
  exact sub_le_sub_left ((len E).sb_mono (Finset.sup_le fun j hj => by
    rw [← on_leg f ⟨j, hj⟩, V.map_seq]
    exact Mor.range_seq_le ..)) _

theorem detects_zero [LengthComplete E]
    (gen : ⨆ i, (V.map (f i)).range = ⊤) :
    μ.map (a ≫ₐ g i) = 0 := by
  classical
  apply (len_faithful E).rk_eq_zero.mp
  apply le_antisymm _ ((len E).rk_nonneg _)
  have lim := (((continuous_rk.tendsto _).comp
    (tendsto_finset_sup fun i => (V.map (f i)).range)).const_sub
      (len E (V B))).const_mul D
  rw [gen, Sb.rk_top, sub_self, mul_zero] at lim
  apply ge_of_tendsto lim
  refine (eventually_ge_atTop ({i} : Finset M)).mono fun s hs => ?_
  exact finite_bound hD e f g fac i a z s (Finset.singleton_subset_iff.mp hs)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect
