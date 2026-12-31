module

public import OAI.NumberTheory.Langlands.LatticeModifications.Order
public import OAI.NumberTheory.Langlands.LatticeModifications.Chain

/-! # Distance bounds along chains -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {u v w : List (Step n E)} {X : Space k}

namespace Path

variable {S V : Type} [PartialOrder V] [ShrinkAction V] {R : S → V → V → Prop}
    {z : List S} (x : Path R z) (h : ∀ s u v, R s u v → Within 1 u v)

include h

lemma within_v (i : ℕ) : Within i x.src (x.v i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    apply ih.trans
    by_cases hi : i < z.length
    · exact h _ _ _ (x.edge i hi)
    rw [x.v_last i (by omega), x.v_last _ (by omega)]

lemma within : Within z.length x.src x.tgt := by
  simpa using x.within_v h z.length

end Path

lemma Step.Rel.within {V : Type} [PartialOrder V] [ShrinkAction V] {D : ℕ → V → V → Prop}
    {s : Step n E} {x y : E → V} (h : Step.Rel D s x y)
    (hD : ∀ r a b, D r a b → Within 1 a b) : Within 1 x y := by
  apply Within.pi
  intro i
  by_cases hi : i = s.factor
  · subst i
    cases hs : s.down
    · exact (hD _ _ _ (h.up hs)).symm
    · exact hD _ _ _ (h.down hs)
  · rw [h.inactive _ hi]


section
variable {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]

lemma Lat.Down.within {L M : Lat p n R} {r} (h : Lat.Down r L M) :
    Within 1 L M := by
  refine ⟨(shrink_le ..).mpr ?_, (shrinkBy_one_le M).trans h.le⟩
  intro x hx
  rw [Nat.cast_one, scale_one]
  exact h.smul_mem hx

lemma Lats.Edge.near {s : Step n E} {L M : Lats p n E R} (h : Lats.Edge s L M) :
    Within 1 L M :=
  Step.Rel.within h fun _ _ _ => Lat.Down.within

lemma Chain.near (x : Chain p w R) : Within w.length x.src x.tgt :=
  x.within fun _ _ _ => Lats.Edge.near

end

namespace lat

lemma within_local {L M : lat p k n A} {i : ℕ}
    (h : ZLocal A fun φ => Within i ((lat p k n).map φ L) ((lat p k n).map φ M)) :
    Within i L M := by
  constructor
  · exact le_local (h.mono fun φ h => by rw [(shrinkHom_map φ).shrink]; exact h.forward)
  · exact le_local (h.mono fun φ h => by rw [(shrinkHom_map φ).shrink]; exact h.backward)

lemma Down.within {L M : lat p k n A} {r} (h : Down r L M) : Within 1 L M := by
  apply within_local
  apply h.mono
  rintro B φ ⟨C, _, ψ, ⟨x, y⟩, e, L', M', h', hx, hy⟩
  have t := (h'.within.map Lat.shrinkHom_pt).map (shrinkHom_map ψ)
  cases hx; cases hy
  obtain ⟨a, b⟩ := Prod.mk.inj e
  rw [← a, ← b]
  exact t

end lat

namespace latSpace

lemma within_local {L M : latSpace p k n E A} {i : ℕ}
    (h : ZLocal A fun φ => Within i ((latSpace p k n E).map φ L)
      ((latSpace p k n E).map φ M)) : Within i L M :=
  Within.pi fun e => lat.within_local <| h.mono fun _ h => h.apply e

lemma Edge.near {s : Step n E} {L M : latSpace p k n E A} (h : Edge s L M) :
    Within 1 L M :=
  Step.Rel.within h fun _ _ _ => lat.Down.within

end latSpace

lemma chain.near (x : chain p k w A) : Within w.length x.src x.tgt :=
  x.within fun _ _ _ => latSpace.Edge.near

end OAI.NumberTheory.Langlands.LatticeModifications
