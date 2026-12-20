module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Pushforward

/-!
# Closed immersions between smooth projectives
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

namespace Weak

variable [CycleIntersection] (w : H.Weak c)
include w

lemma emb_sum (hx : SP X) {r} (dx : SmoothOfRelativeDimension (d+r) X.π)
    (dy : SmoothOfRelativeDimension d Y.π) [Fintype (MaxPt Y)]
    (i : Y ⟶ X) [IsClosedImmersion i.hom] :
    H.emb c i r = ∑ y : MaxPt Y, H.prime c X (i.hom y.val) := by
  rw [emb, ← w.fundamental hx _ _ (codim_ker dx dy i), incl_cycle, fundamental_ker dx dy i,
    map_sum]
  exact Finset.sum_congr rfl fun _ _ => H.totalCycle_prime ..

lemma max_sum [ChernIdentities.{u}] (hx : SP X) (dx : SmoothOfRelativeDimension d X.π)
    [Fintype (MaxPt X)] :
    ∑ x : MaxPt X, H.prime c X x.val = 1 := by
  change ∑ x : MaxPt X, H.prime c X ((𝟙 X : X ⟶ X).hom x.val) = _
  rw [← w.emb_sum hx (r := 0) dx dx, emb, Scheme.Hom.ker_eq_bot_of_isIso,
    hx.prime.regular.closed_bot, w.splitting.power.ch_zero_line hx]
  rfl

end Weak

namespace Core

lemma emb_push [ChernIdentities.{u}] [CycleIntersection] (r : H.Core c t)
    (hx : SP X) (hy : SP Y) {s}
    (dx : SmoothOfRelativeDimension (d+s) X.π) (dy : SmoothOfRelativeDimension d Y.π)
    (i : Y ⟶ X) [IsClosedImmersion i.hom] :
    H.emb c i s = H.push t i 1 := by
  let := Fintype.ofFinite (MaxPt Y)
  rw [r.emb_sum hx dx dy, ← r.max_sum hy dy, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [r.push_prime hy hx, i.hom.residueDegree_of_preimmersion, one_smul]

end Core

lemma zero_dim_closed (dx : SmoothOfRelativeDimension 0 X.π) (x : X.X) :
    ClosedPt x :=
  (cod_eq dx x).mp (Nat.eq_zero_of_le_zero (cod_le dx x))

lemma max_zero_dim (dx : SmoothOfRelativeDimension 0 X.π) (x : X.X) : IsMax x := by
  exact Order.coheight_eq_zero.mp (closed_cod dx (zero_dim_closed dx x))

lemma Tracing.trace_dim_zero [CycleIntersection] (r : H.Tracing c t)
    (hx : SP X) (dx : SmoothOfRelativeDimension d X.π)
    (dy : SmoothOfRelativeDimension 0 Y.π)
    (i : Y ⟶ X) [IsClosedImmersion i.hom] :
    t X (H.emb c i d) = Nat.card Y.X := by
  let := Fintype.ofFinite (MaxPt Y)
  rw [r.emb_sum hx (by simpa using dx) dy, map_sum,
    ← Nat.card_congr (Equiv.subtypeUnivEquiv (max_zero_dim dy)),
    Nat.card_eq_fintype_card]
  have e (y : Y.X) := r.trace_prime hx _ ((closed_iff_of_immersion i y).mpr (zero_dim_closed dy y))
  simp [e]

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
