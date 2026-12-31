module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermState
public import OAI.NumberTheory.Langlands.BZ.LengthTheory
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.AutoApprox
public import OAI.NumberTheory.Langlands.Flath
import OAI.NumberTheory.Langlands.BZ.LowerBasic
import OAI.NumberTheory.Langlands.AdelicIwasawa
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermSlice
import OAI.NumberTheory.Langlands.SmRep.JordanHolder
import OAI.NumberTheory.Langlands.RealizationBasic

/-!
# Diagonalization at one finite place

Get a simultaneous eigenvector for one more translation (a suffix
scaling by a local scalar). On a finite slice, this translation acts
by the central suffix scalar on a lower Jacquet module when paired
with any invariant distribution. Thus it satisfies a polynomial,
uniform over slices. Take differences according to the factors of
this polynomial. The last nonzero distribution is an eigenvector;
annihilation is detected across slices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL _root_.Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

open Polynomial

variable [NeZero n] [HaveAutoGrowth] [HaveAutoApprox] [HasFlath] [HasNonarchAdmissibility]
  {σ : HilbDual (MGL n (Adele F))}
  {S : Set (ι → Bool)}

public theorem uniform_eigen (v : FinPlace F) [BZ.LengthTheory v.Comp]
    (u : v.Compˣ) {L} (h : State σ.rep s S L) (hne : L ≠ 0)
    (r : ι → Bool) (hr : Monotone r) :
    ∃ L', State σ.rep s S L' ∧ L' ≠ 0 ∧ ∃ c : ℂ, ∀ w,
      L' (σ.rep.aρ (suffix s r (Idele.single v u)) w) = c * L' w := by
  obtain ⟨a, b, e, hle, ee⟩ := binary (F := F) s r hr
  obtain ⟨p, pm, hp⟩ := BZ.exists_aeval_lower a b e (σ.loc v).sm_irred.finiteLength u
  let t := block₂ a b e (1, scalar _ u)
  let V := (σ.loc v).rep.sm
  let kill (q : ℂ[X]) (T : σ.rep.ASmooth →ₗ[ℂ] ℂ) : Prop :=
    ∀ j : V →ₗ[ℂ] σ.rep.ASmooth,
      (∀ g x, j (V.ρ g x) = σ.rep.aρ (single v g) (j x)) →
      ∀ x, T (j (aeval (V.ρ t) q x)) = 0
  have hk : kill p L := by
    intro j hj x
    refine hp (L.comp j) ?_ x
    intro g hg w
    change L (j _) = _
    rw [hj, h.inv.unip _ (hle ((Blocks.single_mem_lowerUnipotent _ _ _).mpr hg))]
    rfl
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic pm] at hk
  generalize p.roots = R at hk
  induction R using Multiset.induction_on generalizing L with
  | empty =>
    exfalso
    obtain ⟨_, _, _, hs⟩ := h.inv.bound
    obtain ⟨j, hj, y, hy⟩ := slice_finite L (fun _ => hs.continuous) hne v
    exact hy (by simpa using hk j hj y)
  | @cons c R ih =>
    obtain ⟨T, hT, eT⟩ := h.change σ.unitary r (Idele.single v u) c
    by_cases hz : T = 0
    · exact ⟨L, h, hne, c, fun w => sub_eq_zero.mp (by rw [← eT, hz]; rfl)⟩
    refine ih hT hz ?_
    intro j hj x
    have hsm (w : V) : algebraMap ℂ (Module.End ℂ V) c w = c • w := rfl
    have he := hk j hj x
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C,
      Module.End.mul_apply, LinearMap.sub_apply, hsm, map_sub, map_smul,
      map_sub, map_smul, hj] at he
    rw [eT, ee]
    exact he

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
