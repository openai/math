module

public import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan
public import OAI.NumberTheory.Langlands.LatticeModifications.Altitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Letter
public import OAI.NumberTheory.Langlands.LatticeModifications.Mates
public import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeRecut

/-!
# More on prices

In particular, use `plain_eq` to apply the Altitude lemmas directly
to an ordinary pose: there's no difference.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Altitude
open Wall AG Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Lander Custodian Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V} {b : Album x U}
  (a : b.Snap) (j : ℕ) (f : Face)
  {g : Rise l Unit} {D : Diadem g} (k : Crown D) (z : g.Tags)
  (X : D.Rig)

local notation "pose" => a.joint j f (k.table z)
local notation "Q" => Author.Album.Snap.Photo.counter pose X

theorem plain_eq (ho : g.Ordinary) :
    a.plain j f (k.table z) = pose := by
  have : (k.table z).plain f (a.t.sched.paint f) =
      (k.table z).joint f (a.t.sched.paint f) :=
    congrArg ((k.table z).stage f _) (k.chamber ho z _ _).symm
  exact congrArg _ this

theorem polarization (hx : (pose).stage.book.ok X) (w : f → ℝ) :
    (Q).L w = k.price X hx (g.split (g.one (a.t.sched.paint f w))) :=
  k.table_price z f _ X hx _

omit [GenericKit]

/- Ordinary: price is simply horizontal and level ≥1
(for `Farm.hrz_eq`). Strings too are the same. -/

include k in
theorem level : (1 : ℕ∞) ≤ X.O.level := by
  exact_mod_cast k.epoch.body.high.trans X.high

theorem ordinary (ho : g.Ordinary) (hx : k.on X) (w) :
    k.price X hx w =
      X.farm.hrz (g.width g.base (w false)) +
      X.farm.hrz (g.width g.base (w true)) := by
  rw [Crown.price, Rise.Dye.price_def, g.sumPair_apply, map_add, map_add,
    (k.valid X hx).zero ho, LinearMap.zero_apply, map_zero, add_zero]

theorem ident (ho : g.Ordinary) (P₀ : (g.solo z).Pair) :
    FieldSetup.Scope.Quake.Ident (P₀.string false) (P₀.string true) :=
  ⟨fun i j e => P₀.compat.2 _ _ (by
    have eqn : (g.solo z).shape.order false = (g.solo z).shape.order true := ho ()
    rw [e, eqn]), P₀.compat.1⟩

/- Joint: supply the exact premises for W at this pair. -/

local notation "r" => D.rattle k.opens

theorem joint (t : D.Header k.opens) (h : k.Aligned t)
    (hx : k.on X) (w) :
    k.price X hx w =
      X.farm.hrz (g.width g.base (w false)) +
      t.right X.cell ((h.active X).mp hx)
        (g.width g.top (w true) ∘ (r).perm) := by
  have key : g.width g.top (w true) ∘ (r).perm = g.width g.base (w true) := by
    ext j
    erw [Function.comp_apply, Rise.width_apply, Rise.width_apply, D.rattle_perm]
  rw [Crown.price, Rise.Dye.price_def, g.sumPair_apply, map_add, map_add,
    add_assoc, h.color, key]
  rfl

theorem meets (hz : D.Fits z) (P₀ : (g.solo z).Pair)
    (v : Frames z) (hv : Basis z P₀ v) :
    D.A.Active (g.scene g.base z) D.stamp.t ∧
      (r).Agrees (g.scene g.base z) (g.scene g.top z) ∧
      (r).Tied v.strings (Rise.strings g.top (pilots z P₀)) :=
  ⟨D.stamp.active _ _ _ _ hz, fun j => (D.rattle_tag k.opens z j).symm,
    hv.symm ▸ D.rattle_tied k.opens _⟩

open AG Space

theorem letters [ChartedAPI (l.roster Unit).k]
    {o : (r).Spark D.A} (fire : (r).Bonfire o) (h : k.Aligned fire.f.toHdr)
    (hx : k.on X) (hi : max 4 ((l.roster Unit).n + 3) ≤ X.O.level) :
    Nonempty ((fire.roll (D.rattle_match k.opens)
      (show 1 ≤ 1 from le_rfl)
      (show 1 + 3 ≤ X.O.level from (le_max_left ..).trans hi)).Letter
        (f := fire.f) ((h.active X).mp hx)) :=
  fire.letter k.epoch.body _ _ _ ((le_max_right ..).trans hi) le_rfl _

/- Clock amounts, at each side literally through wallWidth at the corresponding
arrangement. Can feed either side's bill into a common arrangement, e.g. when
ordinary. -/

theorem slot (d e : Bool) (u : S.clock.Pigment → ℝ) :
    (g.shape (fun _ => d)).widthPrice
      (g.width (fun _ => d) (g.split (g.one u) e)) =
    (g.shape (fun _ => d)).slotPrice ()
      (((g.y ()).arr d).wallWidth (fun j => u (e, j))) := by
  change (∑ i : Unit, (g.shape (fun _ => d)).slotPrice i
    (fun j => g.width (fun _ => d) (g.split (g.one u) e) ⟨i, j⟩)) = _
  rw [Fintype.sum_unique]
  rfl

open _root_.Filter _root_.Topology

set_option backward.isDefEq.respectTransparency.types false in
theorem prices (c : Schedule S.clock)
    {G : Face} (h : f ⊆ G)
    (w : f → ℝ) :
    c.paint f w = ∑ b ∈ G, S.clock.stain (c.side b)
      (f.extend w b • S.clock.len (c.color b)) := by
  rw [← Finset.sum_subset h]
  · rw [← f.sum_attach]
    simp [Schedule.paint, ClockData.tint_apply, ClockData.ink]
  · intro b _ hb
    rw [f.supports_extend w b hb, zero_smul, map_zero]

/-- If tracking actual charges through annual amounts for each color, even
on a larger palette, their totals really give the inputs to `slot`. -/
theorem track (c : Schedule S.clock)
    {G : Face} (h : f ⊆ G)
    (w : f → ℝ) (actual : I → Col → S.clock.Jump → ℝ)
    (t : ∀ b ∈ G, Tendsto (fun i => actual i b)
      U.f (𝓝 (f.extend w b • S.clock.len (c.color b)))) :
    Tendsto (fun i => ∑ b ∈ G, S.clock.stain (c.side b) (actual i b))
      U.f (𝓝 (c.paint f w)) := by
  rw [prices f c h]
  exact tendsto_finsetSum _ (fun b hb =>
    ((S.clock.stain (c.side b)).continuous_of_finiteDimensional.tendsto _).comp (t b hb))

end OAI.NumberTheory.Langlands.LatticeModifications.Altitude
