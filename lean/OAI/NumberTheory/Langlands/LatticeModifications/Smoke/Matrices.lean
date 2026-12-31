module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Trace

/-! Matrix simulations -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A
local notation "S" => e.z.act
local notation "Δ" => U.rankedDiagT f.H

variable {X Y Z : (U.ranked (fun _ => f.W.C)).cat}

variable {e} (w : Window e X) (v : Window e Y)

open bip

abbrev Window.pair : Window e (bip X Y) :=
  ⟨bip w.x v.x, (bip.iso w.slot v.slot).trans ((F).bipIso ..).symm⟩

lemma trace_fst : Trace (w.pair v) w fst (fun _ => fst) := by
  change _ = (map _ _ ≫ₐ ((F).bipIso ..).inv) ≫ₐ (F).map fst
  rw [Mor.seq_assoc,AF.bipIso_inv_fst,map_fst]

lemma trace_inl : Trace w (w.pair v) inl (fun _ => inl) := by
  change inl ≫ₐ map _ _ ≫ₐ ((F).bipIso ..).inv = _ ≫ₐ (F).map inl
  rw [raₐ% inl_map,AF.bipIso_inl_inv]

lemma trace_snd : Trace (w.pair v) v snd (fun _ => snd) := by
  change _ = (map _ _ ≫ₐ ((F).bipIso ..).inv) ≫ₐ (F).map snd
  rw [Mor.seq_assoc,AF.bipIso_inv_snd,map_snd]

lemma trace_inr : Trace v (w.pair v) inr (fun _ => inr) := by
  change inr ≫ₐ map _ _ ≫ₐ ((F).bipIso ..).inv = _ ≫ₐ (F).map inr
  rw [raₐ% inr_map,AF.bipIso_inr_inv]

lemma simultaneous {J : Type} [Finite J]
    {X Y : J → (Q).cat} {w : ∀ j, Window e (X j)} {v : ∀ j, Window e (Y j)}
    {g : ∀ j, Mor (X j) (Y j)} {r : ∀ j, PYear (w j).x (v j).x}
    (t : ∀ j, Trace (w j) (v j) (g j) (r j))
    (ε : ℝ) (h : 0 < ε) :
    ∃ i, ∀ j, |(len _).rk (r j i) - (len _).rk (g j)| < ε := by
  refine Eventually.exists (f := U.f) (eventually_all.mpr fun j => ?_)
  exact ((t j).tendsto.eventually (Metric.eventually_nhds_iff.mpr ⟨ε,h,
    fun _ hx => by rwa [Real.dist_eq] at hx⟩))

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
