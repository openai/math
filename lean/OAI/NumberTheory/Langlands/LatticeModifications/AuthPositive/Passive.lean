module

public import OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive.Witness
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.RegisterOps
import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.Revenue
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Passive contact arrows
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive

open Pair
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {d : Deal x y M} {bank : Bank S}

/-- Passive assembles at the chosen masks. -/
@[expose] def Assembles (r : Atlas d) : Prop :=
  ∀ i j Ω, Assembly Ω (d.ker i j) (d.mass i j) (r.cell i j Ω).β

variable (hd : d.Good bank)
include hd

private theorem revenue (i j) : Revenue (d.ker i j) (d.mass i j) where
  bot := hd.bot ..
  sup := hd.sup i j
  anti a b ab := by
    rw [← inf_eq_right, ← hd.sup, sup_eq_right.mpr ab]
  mass := by
    obtain ⟨_,h⟩ := hd.lifts j ⊥
    exact (h.assembly i).mass
  bound a := by
    obtain ⟨_,h⟩ := hd.lifts j a
    rw [← Deal.Good.sub_price hd.left.scale]
    exact (h.assembly i).bound _
  attain Ω ε he := by
    obtain ⟨p,h⟩ := ((hd.tendsto_deficit (Ω := Ω) i j).eventually (gt_mem_nhds he)).exists
    refine ⟨p, ?_⟩
    change d.deficit i j p < ε at h
    exact sub_le_comm.mp h.le

variable [LengthComplete S]

theorem passive (climb : Climb (len S) (fun _ => True)) :
    ∃ r : Atlas d, Assembles r := by
  choose T β h using fun i j Ω => ((revenue hd i j).captures Ω).exists_assembly climb
    (fun _ => trivial)
  exact ⟨⟨fun i j Ω => ⟨T i j Ω, β i j Ω⟩⟩, h⟩

variable {r : Atlas d} (ok : Assembles r)
include ok

theorem accounts : Accounts r bank := by
  have ker i j Ω : (r.cell i j Ω).f.ker = d.ker i j Ω :=
    (ok i j Ω).ker_eq (revenue hd i j).toResolves le_rfl
  exact {
    kernel := ker
    credit := hd.credit
    length i j Ω := (ok i j Ω).attains
    split i j := splits (ok i j)
    universal i j Ω := {
      contrib := (ok i j Ω).toContrib
      extend h m hm := by
        have b := (ok i j Ω).extend (h.pre m hm)
        exact ⟨_,b,fun t e => (ok i j Ω).ext fun a => (e a).trans (b a).symm⟩
      ext := (ok i j Ω).ext
    }
    cokers i j Ω p := by
      rw [Deal.deficit, ← ((ok i j Ω).mass.sum_parts p), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have : (len S).rk (r.cell i j a).f + len S (r.cell i j a).f.range.quot =
          d.mass i j a :=
        ((len S).sb_add_quot _).trans (ok i j a).attains
      rw [Length.rk_eq_quot_ker, ker] at this
      exact eq_sub_of_add_eq' this
    exhaust i j _ := hd.tendsto_deficit i j
    register i j Ω p := ⟨hd.mask_bank .., by
      rw [d.mask_codim]; exact sub_nonneg.mp (hd.deficit_nonneg ..)⟩
  }

end OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive
