module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Recorded
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Cut

/-!
# Enlarging the deletion to cover a gate
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]
variable {L : T.Level}

variable {P : Permission L.ground.Z} {s : ListOn P}

lemma standard_le [L.ground.Top] (s : ListOn P) :
    ∃ t, s ≤ t ∧ Standard t := by
  let O := MulAction.orbit L.ground.Z (α := L.ground.Pt)
  have ex (i) : ∃ q : Finset L.ground.Pt,
      ((s (.unary i)).val : Set L.ground.Pt) ⊆ ⋃ p ∈ q, O p :=
    IsCompact.elim_finite_subcover (s (.unary i)).val.isCompact O
      L.ground.open_orbit
      (fun x _ => Set.mem_iUnion.mpr ⟨x,MulAction.mem_orbit_self x⟩)
  choose q hq using ex
  have hc (i) : IsCompact (⋃ p ∈ q i, O p) :=
    (q i).isCompact_biUnion (fun p _ => L.ground.compact_orbit p)
  let t : ListOn P
    | .unary i => ⟨⟨_, hc i⟩,Set.subset_univ _⟩
    | .graph j => s (.graph j)
  refine ⟨t, ?_, fun i => ⟨q i,fun p _ => L.ground.compact_orbit p, rfl⟩⟩
  intro m
  cases m with
  | unary i => exact hq i
  | graph => exact le_rfl

abbrev patch (s : ListOn P) := ((orders P).patch s).on (board P)

abbrev on (s : ListOn P) := (orders P).O s (board P)

def Soft (s : ListOn P)
    (D : Trop B.k (Screen L P.n)) (u : (on s)ˣ) (b : ℝ) : Prop :=
  ∀ (p : ℕ → Poses L P.n) (j : (sequence ratio view p).Sees (B := (board P).base.unop) (patch s)),
    ((sequence ratio view p).see (B := (board P).base.unop) (U := patch s) j).beta L.transverseFee
      |Trop.map (toOpen s) D - Trop.prin B.k u| < b

/-- We can turn test units into quiet fractions after a fixed enlargement. -/
def Muting (P : Permission L.ground.Z) : Prop :=
  ∀ s : ListOn P, ∃ t, s ≤ t ∧ Standard t ∧
    ∀ {N h e u D b}, (orders P).Test s (board P) N h e u → Soft s D u b →
      ∃ x y, Passes t N h e x y ∧ Quiet t D x y b

open Sites PrimeSpectrum Orders

theorem muting [L.ground.Top] [L.TransversePrices] [(meter L).Regular]
    [(orders P).Law] (gates : (orders P).Gates) (sees : L.game.SeesCurve L.score)
    (ok : ∀ p : ℕ → Poses L P.n, (sequence ratio view p).OK (meter L)) :
    Muting P := by
  intro s
  obtain ⟨g,d,small⟩ := gates.del s (board P)
  obtain ⟨t₀,large⟩ := d.exists_support
  obtain ⟨t,le,st⟩ := standard_le (P := P) (s ⊔ t₀)
  have hst : s ≤ t := le_sup_left.trans le
  have big : patch t ≤ basicOpen g :=
    ((orders P).patch_anti (le_sup_right.trans le) _).trans large
  refine ⟨t,hst,st,?_⟩
  intro N h e u D b test soft
  obtain ⟨x,y,c⟩ := cut_basic g (unitsMap (Reg.resO small) u)
  refine ⟨x,y,?_,?_⟩
  · obtain ⟨v,w,e,hv,hw⟩ := Cut.res₂ small c big
    exact ⟨v,w,e ▸ test.res hst,hv,hw⟩
  · intro p hp
    have := L.carries_transverseFee
    exact Cut.hushed small c (ok p)
      (sees_basic (fun i => (sees.powerVisible false true P (hp i)).unit big))
      (soft p)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
