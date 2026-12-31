module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Scale
public import OAI.NumberTheory.Langlands.Revenue
public import OAI.NumberTheory.Langlands.AF.SubFrame
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.RevenueAcross

/-!
# Sampling of receipt (minted assembly)

Given a heart coefficient map to a step of hearts over a sample.
Assume revenue kernels go to revenue kernels, respecting a Clasp
for the source, and total predicted length continuous. Then the
assembly also goes to the row assemblies via some Clasp; i.e.,
all the arms transport simultaneously with one identification
of target. After minting, this gives a solution of the mooring
problem with prescribed Moor at source.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Filter Topology

set_option autoImplicit false

open scoped Ac

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

structure Credit (G : Heart) (Ω : M) (r : Row M G.C)
    (k : M → Sb r.src) (μ : M → ℝ) : Prop where
  complete : LengthComplete G.C
  rev : Revenue k μ
  asm : Assembly Ω k μ r.cash

variable [Serre.Available.{0}] {L : Type} {W : UFrame L} {G : Heart} {H : L → Heart}
variable {E : AF G.C (Heart.step W H).C}
variable {r : Row M G.C} {k : M → Sb r.src} {μ : M → ℝ}
variable {rs : ∀ i, Row M (H i).C} {ks : ∀ i, M → Sb (rs i).src} {ν : L → M → ℝ}

variable (a : Heart.Clasp E r.src (fun i => (rs i).src))
variable (wet : ∀ᶠ i in W.f, Credit (H i) Ω (rs i) (ks i) (ν i))

local notation "P" => Heart.plan W H

include wet

/-- Rows also assemble in the limit provided we have revenue there
and the predicted length at Ω is correct. -/
private lemma packed (ok : (Heart.plan W H).ok (fun i => (rs i).tgt))
    (len_eq : len (P).cat ((P).obj _ ok) = μ Ω)
    (rev : Revenue (fun x => (P).sub a.obj (fun i => ks i x)) μ) :
    Assembly Ω (fun x => (P).sub a.obj (fun i => ks i x)) μ
      (fun x => (P).map a.obj ((P).obj _ ok) (fun i => (rs i).cash x)) := by
  let y := (P).obj _ ok
  refine rev.assembly ⟨⟨?_,?_⟩,?_,?_⟩ ?_ ?_ len_eq
  · rw [← (P).map_zero]
    exact (P).map_congr_ae _ _ (wet.mono fun _ h => h.asm.add.bot)
  · intro x z d
    rw [← (P).map_add]
    exact (P).map_congr_ae _ _ (wet.mono fun _ h => h.asm.add.add d)
  · exact fun x => (P).map_congr_ae _ _ (wet.mono fun _ h => h.asm.supp x)
  · intro x
    rw [← (P).sub_ker]
    exact (P).sub_mono_ae _ (wet.mono fun _ h => h.asm.kill x)
  · intro x hx
    rw [← (P).sub_ker]
    apply le_of_eq
    apply (P).sub_congr_ae
    filter_upwards [wet] with i h
    have := h.complete
    exact (h.rev.ker_eq h.asm x).trans (congrArg (ks i) (inf_eq_right.mpr hx))
  · refine fun x => ⟨(P).map y y (fun i => projector (rs i).cash x), fun z => ?_⟩
    rw [← (P).map_seq]
    exact (P).map_congr_ae _ _ (wet.mono fun i h => letI := h.complete; h.asm.seq_projector x z)

variable [W.CI]
variable (dry : Credit G Ω r k μ)
    (fee : Tendsto (fun i => ν i Ω) W.f (𝓝 (μ Ω)))
    (sc : E.Scales 1)
    (cut : ∀ x, E.atSub a.iso (k x) =
      (Heart.plan W H).sub a.obj (fun i => ks i x))

include dry fee sc cut

theorem Credit.clasp :
    ∃ b : Heart.Clasp E r.tgt (fun i => (rs i).tgt),
      ∀ x, a.Rel b (r.cash x) (fun i => (rs i).cash x) := by
  have lim : Tendsto (fun i => len (H i).C (rs i).tgt) W.f (𝓝 (μ Ω)) :=
    fee.congr' (wet.mono fun _ h => h.asm.attains.symm)
  have ok : (P).ok (fun i => (rs i).tgt) :=
    ⟨_,lim.eventually (ge_mem_nhds (lt_add_one _))⟩
  have len_eq := tendsto_nhds_unique (W.ranked_transfers _ ((P).obj _ ok)) lim
  have asm := packed a wet ok len_eq ((revenue_across sc a.iso cut).mp dry.rev)
  have := dry.complete
  obtain ⟨iso,h⟩ := dry.asm.iso_across asm sc a.iso cut
  exact ⟨⟨ok,iso⟩,fun x => (h x).symm⟩

theorem Credit.buoyed (s : Scale W H) :
    Buoyed (r.map (s.flat E).up) (fun i _ => (rs i).map (s.row i).up) (s.moor a) := by
  obtain ⟨b,h⟩ := Credit.clasp a wet dry fee sc cut
  refine ⟨s.moor b,fun x => ?_⟩
  obtain ⟨t,ht⟩ := s.haul a b _ _ (h x)
  exact ⟨t,.of_forall fun i _ => ht i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
