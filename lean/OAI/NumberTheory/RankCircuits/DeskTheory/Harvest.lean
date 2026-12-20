module

public import OAI.NumberTheory.RankCircuits.DeskTheory.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory

open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene}

/-- A profile entry, specifying tags at a given color, band, and order. -/
structure Entry (K : Type) [Field K] [NumberField K] where
  color : K ≃ₐ[ℚ] K
  band : Band
  order : ℕ

variable {P : Setup K S} {α I J : Type}

/-- Tag specified by the entry. -/
def Desk.Tagged (x : Desk P α) (e : Entry K) (f : α → 𝓞 K) : Prop :=
  ∀ (v : FinPlace K) (F : Frame S) (j : Band), j.Inside e.band →
    (x.world v).Tag F (F.slab j) (v.2.comp e.color.toAlgHom.toRingHom) e.order f

/-- Subfield version. -/
def Desk.SubTagged {L : Type} [Field L] [NumberField L]
    (x : Desk P α) (ι : L →+* K) (e : Entry L) (f : α → 𝓞 L) : Prop :=
  ∀ (v : FinPlace K) (F : Frame S) (j : Band), j.Inside e.band →
    (x.world v).Tag F (F.slab j) ((v.2.comp ι).comp e.color.toAlgHom.toRingHom) e.order f

def Separate (e : I → Entry K) : Prop :=
  Pairwise fun i j => (e i).color = (e j).color →
    Disjoint (e i).band.region (e j).band.region

variable [Fintype I]

def breadth (e : I → Entry K) : ℝ :=
  wt K * ∑ i, ((e i).order:ℝ)

def ell (e : I → Entry K) : ℝ :=
  wt K * ∑ i, (e i).order * (e i).band.ell

def mu (e : I → Entry K) : ℝ :=
  wt K * ∑ i, (e i).order * (e i).band.mu

/-- Harvesting bounds. We aim to fully derive these from the pressure package
and PNT. Intended for Galois K. -/
class Harvest (P : Setup K S) : Prop where
  high {I J α : Type} [Fintype I] [Fintype J] (x : Desk P α)
    (e : I → Entry K) (sep : Separate e) (f : α → J → 𝓞 K)
    (tag : ∀ i j, x.Tagged (e i) fun a => f a j) :
    mu e * x.H f ≤ x.ht
  highSub {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {I J α : Type} [Fintype I] [Fintype J] (x : Desk P α)
    (ι : L →+* K) (e : I → Entry L) (sep : Separate e) (f : α → J → 𝓞 L)
    (tag : ∀ i j, x.SubTagged ι (e i) fun a => f a j) :
    mu e * x.H f ≤ x.ht
  low {I J α : Type} [Fintype I] [Fintype J] (x : Desk P α)
    (e : I → Entry K) (sep : Separate e) (f : α → J → 𝓞 K)
    (tag : ∀ i j, x.Tagged (e i) fun a => f a j)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ j, Width (fun a => f a j) B) :
    wt K * x.H f ≤ Fintype.card J *
      (max 0 (B - ell e) + 100 * Real.log (4 + B + breadth e + ell e))

end OAI.NumberTheory.RankCircuits.DeskTheory
