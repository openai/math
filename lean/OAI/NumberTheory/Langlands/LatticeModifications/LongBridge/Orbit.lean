module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Glimmer
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-! PB reachability in a limiting season. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Rees
variable {V : Type} {E : V → V → Type} {C D : Ac.{0}}

variable [Abel C] [Measured C] [Serre.Available.{0}] {I : Type}

variable {J : Type} (U : UFrame I) (δ : J → Track E C)

structure Leashed (j : J) (X : I → Track E C) : Prop where
  bound (i v) : len C ((X i).obj v) ≤ len C ((δ j).obj v)

variable {U δ} {j : J} {X Y Z : I → Track E C}

omit [Serre.Available] in
lemma Leashed.fits (h : Leashed δ j X) : Track.Fits U X :=
  fun v => ⟨_,Filter.Eventually.of_forall fun i => h.bound i v⟩

variable (U δ)

structure Focus (j : J) (X : I → Track E C) : Prop extends Leashed δ j X where
  iso : Nonempty ((Track.limit U X toLeashed.fits).Iso ((δ j).diag U))

structure Orbit (j : J) (X : I → Track E C) : Prop extends Leashed δ j X where
  path : PBPath (fun k => (δ k).diag U) ((δ j).diag U) (Track.limit U X toLeashed.fits)

variable {U δ}

lemma Focus.orbit (h : Focus U δ j X) : Orbit U δ j X where
  toLeashed := h.toLeashed
  path := .single (.inl (h.iso.map backIso))

namespace Orbit

lemma twist (h : Orbit U δ j X) (e : ∀ i, (X i).Iso (Y i)) : Orbit U δ j Y where
  bound i v := ((len C).iso ((e i).app v)).ge.trans (h.bound i v)
  path := .tail h.path (.inl ⟨Glimmer.switch _ _ _ e⟩)

lemma glint (h : Orbit U δ j X) {k} (g : Focus U δ k Z)
    (q : ∀ i, Glint (X i) (Y i) (Z i) (Z i)) :
    Orbit U δ j Y := by
  have l : Leashed δ j Y := ⟨fun i v => ((q i).length v).le.trans (h.bound i v)⟩
  refine ⟨l,.tail h.path (.inr ⟨k,?_⟩)⟩
  have move := Glimmer.limit U h.toLeashed.fits l.fits g.toLeashed.fits g.toLeashed.fits q
  obtain ⟨i⟩ := g.iso
  exact (move.replace i i).bounce

end Orbit

open Filter
open scoped Topology

lemma Leashed.bounded (h : Leashed δ j X) (v) :
    len _ ((Track.limit U X h.fits).obj v) ≤ len _ ((δ j).obj v) :=
  le_of_tendsto (U.ranked_transfers (fun _ => C) _) (Eventually.of_forall fun i => h.bound i v)

lemma Leashed.focus (h : Leashed δ j X) (f : ∀ i, (X i).Hom (δ j))
    (high : ∀ v, Tendsto (fun i => (len C).rk ((f i).app v))
      U.f (𝓝 (len C ((δ j).obj v)))) : Focus U δ j X := by
  let l : Leashed δ j (fun _ : I => δ j) := ⟨fun _ _ => le_rfl⟩
  let g := Glimmer.horn U h.fits l.fits f
  refine ⟨h, ⟨TrackIsoOf g (fun v => ?_)⟩⟩
  have eq : (len _).rk (g.app v) = len C ((δ j).obj v) := tendsto_nhds_unique
    ((U.ranked_transfers _).rk ((Track.limit U X h.fits).obj v) (((δ j).diag U).obj v)
      (fun i => (f i).app v))
    (high v)
  rw [Mor.isIso_iff, Measured.faithful.monic_iff, Measured.faithful.epic_iff]
  exact ⟨le_antisymm (Length.rk_le_src ..) ((h.bounded _).trans eq.ge),
    le_antisymm (Length.rk_le_tgt ..) ((l.bounded _).trans eq.ge)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
