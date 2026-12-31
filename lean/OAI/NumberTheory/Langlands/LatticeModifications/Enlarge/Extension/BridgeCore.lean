module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Strict coefficient extensions

Lightweight signature for enlarging an annual coefficient stock on the same
wire category, with evaluation literally postcomposition with `push`.
Used to select the raw arrows of an enlarged graph and ensure coherence
of these choices with lifted spectator actions after passage to an
ultraproduct of such stocks.

Cf. MS `presentations`:34–44 and `pairing`:313–331.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
open scoped Ac

variable {M : Ac} [Tensor M] {S : Store}

/-- An extension of a stock with a designation of raw seed regions.
Use at a **marked** old region pair `r,s` (disjoint): we want support preservation
from `r` to `seed r` *and* from `s` to the complement of `seed r`.
This avoids asking for an entire map of stores. (Choose
`seed _ = ⊤` on other regions if desired.)
Soundness of the new stock is a separate condition. -/
structure Extension (W : Stock M S) where
  T : Store.{0}
  seed : S.Region → T.Region
  H : Heart
  push : AF W.C H.C
  scales : push.Scales 1
  port : Porthole (W.F.seq push)
  ctrl : port.ten.Controller T
  whisker {X Y : M} (f : W.arr X Y) (Z : M) :
    push.map (W.A.wr f Z) = port.active.wr (push.map f) Z
  supports {X Y : M} {r : S.Region} {f : W.arr X Y} :
    W.stored.Supports r f → ctrl.stored.Supports (seed r) (push.map f)

namespace Extension
variable {W : Stock M S} (e : Extension W)

@[implicit_reducible]
def V : Stock M e.T where
  C := e.H.C
  F := W.F.seq e.push
  port := e.port
  ctrl := e.ctrl

theorem scale [Abel M] [Measured M] (h : W.F.Scales 1) : e.V.F.Scales 1 :=
  h.seq_one e.scales

def Marked (r s : S.Region) : Prop :=
  Disjoint r s → ∀ ⦃X Y : M⦄ ⦃f : W.arr X Y⦄, W.stored.Supports s f →
    e.V.stored.Supports (e.seed r)ᶜ (e.push.map f)

variable {X Y : M}

theorem push_wr (f : W.arr X Y) (Z : M) :
    e.push.map (W.A.wr f Z) = e.V.A.wr (e.push.map f) Z :=
  e.whisker f Z

theorem push_wl (Z : M) (f : W.arr X Y) :
    e.push.map (W.A.wl Z f) = e.V.A.wl Z (e.push.map f) := by
  rw [Active.wl, e.push.map_seq, e.push.map_seq, e.push_wr]
  rfl

theorem supports_seed {r : S.Region} {f : W.arr X Y} (h : W.stored.Supports r f) :
    e.V.stored.Supports (e.seed r) (e.push.map f) :=
  e.supports h

/-- Permitted arrows for the Boost input: use this definition even
at unmarked regions to supply the Boost there. -/
def Permits (r s : S.Region) (f : e.V.arr X Y) : Prop :=
  e.V.stored.Supports (e.seed r) f ∧
  ∀ ⦃A B : M⦄ ⦃g : W.arr A B⦄, Disjoint r s → W.stored.Supports s g → e.V.A.Commute f (e.push.map g)

theorem permits_old {r s : S.Region} {f : W.arr X Y} (hf : W.stored.Supports r f) :
    e.Permits r s (e.push.map f) := by
  refine ⟨e.supports hf, ?_⟩
  intro A B g d hg
  have h := congrArg e.push.map (hf.commute hg d)
  rw [e.push.map_seq, e.push.map_seq, e.push_wr, e.push_wr, e.push_wl, e.push_wl] at h
  exact h

theorem permits_iff {r s : S.Region} (h : e.Marked r s) (f : e.V.arr X Y) :
    e.Permits r s f ↔ e.V.stored.Supports (e.seed r) f :=
  ⟨And.left, fun hf => ⟨hf, fun _ _ _ d hg => hf.commute (h d hg) disjoint_compl_right⟩⟩

end Extension
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
