module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Tide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Strict
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# A stacking criterion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast

open Supply PIT Course Filter
open scoped Ac Topology

variable {D : Ac} [Abel D]

lemma short_defect {X : D} (τ : AT (AF.id D) (AF.id D)) {V U : Sb X}
    (q : (τ.app X).push V ≤ U) : τ.app (V.defect U) = 0 := by
  have z : U.proj.push ((τ.app X).push V) = ⊥ := by
    rw [← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, U.ker_proj]
    exact q
  have a (f : Mor X U.quot) : f ≫ₐ τ.app U.quot = τ.app X ≫ₐ f := τ.natural f
  rw [← Mor.seq_push, ← a, Mor.seq_push] at z
  let T := U.proj.push V
  have b : T.incl ≫ₐ τ.app U.quot = τ.app T.obj ≫ₐ T.incl := τ.natural T.incl
  change τ.app T.obj = 0
  apply T.incl_monic.cancel.mp
  rw [Mor.zero_seq, ← b, ← Mor.range_le_ker_iff, Sb.range_incl,
      ← Mor.pull_bot, ← Mor.push_le_iff, le_bot_iff]
  exact z

variable {I : Type} {M : Machine I} {p : Lamps M} {s : Station I} {J : UFrame ℕ}
variable [Serre.Available.{0}]

variable {K : Type} {g : Fog K}

lemma same_top {X : g.world} {U V W : Sb X}
    (a : U ≤ V) (b : V ≤ W) (q : (g.depth X).push W ≤ U)
    (fin : g.Finite (W.defect U))
    (e : g.ν (W.defect U) ≤ g.ν (V.defect U)) :
    V = W := by
  have z := g.eq_of_ν (U.proj.push_mono b) (short_defect g.τ q) fin e
  simpa only [Mor.pull_push, U.ker_proj, sup_eq_left.mpr a, sup_eq_left.mpr (a.trans b)] using
    congrArg U.proj.pull z

variable {X : ∀ i, g.C i}

/-- Annual transport test for the stacking lemma. -/
structure Crest (J : UFrame ℕ) (s : Station I) (x : Qty)
    (f : (ℕ → Plate p) → ∀ i, Sb (X i)) (price : ℝ → ℝ) : Prop where
  le {P Q} : (∀ᶠ j in J.f, OrdLE s x (P j) (Q j)) → g.fuse.cut (f P) ≤ g.fuse.cut (f Q)
  sup (P Q) :
    g.fuse.cut (f (fun j => P j ⊔ Q j)) = g.fuse.cut (fun i => f P i ⊔ f Q i)
  inf (P Q) :
    g.fuse.cut (f (fun j => P j ⊓ Q j)) = g.fuse.cut (fun i => f P i ⊓ f Q i)
  depth (P) :
    g.fuse.cut (f (fun j => (P j).push p.τ)) =
      g.fuse.cut (fun i => ((g.p i).depth _).push (f P i))
  fee {P Q d} :
    Floats J s x P Q d →
    Tendsto (g.cost (fun i => (f P i).defect (f Q i))) g.U.f (𝓝 (price d))

namespace Crest

variable {x : Qty} {f : (ℕ → Plate p) → ∀ i, Sb (X i)} {price}
    (h : Crest J s x f price)
include h

lemma bill {P Q d} (l : Floats J s x P Q d) :
    g.ν ((g.fuse.cut (f P)).defect (g.fuse.cut (f Q))) = ENNReal.ofReal (price d) := by
  rw [← g.ν_iso (g.fuse.defect_iso (f P) (f Q)).some]
  exact tendsto_nhds_unique (g.tendsto_cost _) (ENNReal.tendsto_ofReal (h.fee l))

lemma tide : Tide J s x (fun P => g.fuse.cut (f P)) where
  le := h.le
  sup P Q := (h.sup P Q).trans (g.fuse.cut_sup ..)
  inf P Q := (h.inf P Q).trans (g.fuse.cut_inf ..)
  eq {P Q R S d} p r kill e a b := by
    apply same_top (U := g.fuse.cut (f S)) (e ▸ a) b
    · refine le_trans ?_ (h.le kill)
      rw [h.depth]
      exact (g.fuse.cut_push ..).ge
    · rw [Fog.Finite, h.bill r]; exact ENNReal.ofReal_ne_top
    · rw [h.bill r, ← e, h.bill p]

end Crest

end OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast
