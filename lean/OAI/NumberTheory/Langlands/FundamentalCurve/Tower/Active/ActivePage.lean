module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveFrame
public import OAI.NumberTheory.Langlands.PairMoves
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Descending unary jet packets to the product

For a lower bounded input every unary jet cut comes from the product:
* at wide widths by the generation identity
* at all fitting widths by radix pullback

Thus for general inputs by density.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Active

attribute [local instance] Active.tower_valid Realization.atlas_valid
variable (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid]

variable {w u : NNReal} {f : Profile T.K}
open Ledger WireSys


abbrev pairJet (w) (f) (x : (T.prod J).pred X) :=
  ((e.overTape A).page f).jet w (e.liftUnary x)

omit [T.Valid] in
theorem all_used (p) : p ∈ (e.atlas A).tape.uses := by
  rw [(e.atlas A).uses]; trivial

theorem lift_den (w : NNReal) (f : Profile T.K) (X) :
    e.liftUnary.pair X ((A.ledger y).T w)
      ((T.prod J).ten.lcyl X (A.kernel y w.property f)) =
    ((e.overTape A).page f).den w (e.port X) := by
  rw [EmbOver.pair_lcyl, lift_kernel]
  rfl

private theorem descend_lower (hf : f.mass ≤ w) {x : (T.prod J).pred X}
    {k} (hx : (A.ledger y).lower x k) :
    e.pairJet A w f x ∈ Set.range (e.liftUnary.pair X ((A.ledger y).T w)) := by
  obtain ⟨u,hu,hk⟩ : ∃ u : NNReal, w ≤ u ∧ f.mass ≤ u + k :=
    ⟨⟨_,w.property.trans (le_max_left _ (f.mass-k))⟩,
     NNReal.coe_le_coe.mp (le_max_left ..), sub_le_iff_le_add.mp (le_max_right ..)⟩
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨(T.prod J).pre (X ◁ₐ (A.ledger y).rad p w u)
    ((A.ledger y).sections u x ⊔ (T.prod J).ten.lcyl X (A.kernel y u.property f)), ?_⟩
  rw [EmbOver.pair_pre_l, e.lift_rad, SupHomClass.map_sup, e.lift_sections, e.lift_den,
    ← ((e.overTape A).holds_page f).generated_eq (hf.trans hu)
      ((e.lift_lower ..).mp hx) hk]
  exact (e.overTape A).travels_page f (e.all_used A p) hf hu (e.liftUnary x)

theorem descend (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    e.pairJet A w f x ∈ Set.range (e.liftUnary.pair X ((A.ledger y).T w)) := by
  obtain ⟨x',t,h⟩ := (A.ledgerOK y).dense x
  have t₂ := (isometry_iff_dist_eq.mpr (e.liftUnary.dist_app (X := X))).continuous
  refine (e.liftUnary.pair_iso X ((A.ledger y).T w)).isClosedEmbedding.isClosed_range.mem_of_tendsto
    ((((e.overTape A).holds_page f).continuous hf).comp t₂ |>.continuousAt |>.tendsto |>.comp t)
    (Eventually.of_forall fun n => ?_)
  obtain ⟨k,hk⟩ := h n
  exact e.descend_lower A hf hk

open Classical in
def leaf (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid] (f : Profile T.K) : (A.ledger y).Page where
  K w := A.kernel y w.property f
  jet w _ x := if h : f.mass ≤ w then (e.descend A h x).choose else ⊥

theorem lift_leaf_den (w f X) :
    e.liftUnary.pair X ((A.ledger y).T w) ((e.leaf A f).den w X) =
    ((e.overTape A).page f).den w (e.port X) :=
  e.lift_den ..

theorem lift_leaf (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    e.liftUnary.pair X ((A.ledger y).T w) ((e.leaf A f).jet w x) =
    ((e.overTape A).page f).jet w (e.liftUnary x) := by
  dsimp only [leaf]
  rw [dite_eq_left hf]
  exact (e.descend A hf x).choose_spec

theorem travel_leaf (f p) : (e.leaf A f).Travels f.mass id p := by
  intro w u hw hu X x
  simp only [id_eq]
  apply e.liftUnary.pair_inj
  rw [EmbOver.pair_pre_l, lift_rad, lift_leaf _ _ hw, lift_leaf _ _ (hw.trans hu)]
  exact (e.overTape A).travels_page f (e.all_used A p) hw hu (e.liftUnary x)

theorem holds_leaf (f) : (e.leaf A f).Holds f.mass := by
  have h := (e.overTape A).holds_page f
  exact {
    toOK := A.ledgerOK y
    nonneg := f.mass_nonneg
    rk_K {w} hw := by
      change rk (A.kernel y w.property f) = _
      rw [← e.liftUnary.rk_app, lift_kernel]
      exact h.rk_K hw
    bot hw X := by
      apply e.liftUnary.pair_inj
      rw [e.lift_leaf A hw, e.liftUnary.app_bot, h.bot hw, lift_leaf_den]
    rank hw X x := by
      rw [← e.liftUnary.pair_rk, lift_leaf _ _ hw, h.rank hw, ← lift_leaf_den,
        EmbOver.pair_rk, e.liftUnary.rk_app]
      rfl
    inc hw _ _ g x z xz := by
      rw [← e.liftUnary.pair_le, EmbOver.pair_map_r, lift_leaf _ _ hw, lift_leaf _ _ hw]
      apply h.inc hw
      rwa [← e.liftUnary.app_map, e.liftUnary.app_le_app]
    lcyl {w} hw Y X x := by
      apply (e.liftUnary.triple Y X ((A.ledger y).T w)).injective (by simp)
      rw [EmbOver.triple_lcyl, lift_leaf _ _ hw, ← h.lcyl hw]
      apply EmbOver.triple_via_pair
      rw [lift_leaf _ _ hw, e.liftUnary.app_lcyl]
      exact h.jet_iso hw _ _
    carry hw hu p _ _ x :=
      (T.prod _).map_le_iff.mpr (e.travel_leaf A f p hw hu x).ge
    sections_le hw _ x := by
      rw [← e.liftUnary.pair_le, lift_sections, lift_leaf _ _ hw]
      exact h.sections_le hw _
    generated := by
      intro w hw X x k hx hk
      simp only [id_eq]
      apply e.liftUnary.pair_inj
      rw [lift_leaf _ _ hw, SupHomClass.map_sup, lift_sections, lift_leaf_den]
      exact h.generated_eq hw ((e.lift_lower ..).mp hx) hk }

theorem restrict_leaf {g} (h : g ≤ f) (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    (e.leaf A f).jet w x ⊔ (e.leaf A g).den w X = (e.leaf A g).jet w x := by
  apply e.liftUnary.pair_inj
  rw [SupHomClass.map_sup, lift_leaf _ _ hf, lift_leaf _ _ ((Profile.mass_le_mass h).trans hf),
    lift_leaf_den]
  exact (e.overTape A).page_restrict h hf (e.liftUnary x)

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
