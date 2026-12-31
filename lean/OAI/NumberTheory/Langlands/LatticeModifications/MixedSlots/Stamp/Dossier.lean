module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Polar
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Globe.Lamp
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plate

/-!
# One header at the mixed model

Static (limit-scene) information needed on each rig.
Passage to the slate, including the menus on actual prices for every trial.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open AG Wall

open Campaign
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

namespace Stamp

variable (d : Stamp w) (H : d.Header) (e : d.A.Epoch)

abbrev rules (X : d.Rig) :=
  w.globe.lamp X.M X.r d.t (w.sheet w.base) (d.crop X e.ledger)

abbrev post (X : d.Rig) :=
  X.M.post X.r d.t (w.sheet w.base)

/-- The dossier: sales (+price tests) at base and sticker transport to any face. -/
structure Dossier : Prop where
  fit : d.Fits w.tags
  valid : H.Valid
  proper (X) : (d.rules e X).Proper
  pass (X hx) : (d.rules e X).pass (d.polar H X hx) (w.lens w.base)
  auction (X) : Statute.Auction X (d.rules e X)
  oriented (X : d.Rig) (hx : H.On X.cell) (s) (g : VDivR X.farm.param) :
    (∃ c, (w.lens s).Steady c) ∧
    ∃ h : w.Label s,
      (∃ c, h.Regular (w.sheet s).ball c) ∧
      (w.lens s).Trap h ∧
      ∀ b y, h b (w.strings s y) = d.post X g b (w.strings w.base y)

abbrev slate (X : d.Rig) (hx : H.On X.cell) (a : Trial w) : Slate a X.farm :=
  ⟨d.rules e X, d.polar H X hx, d.costs X a⟩

include e in
lemma bounded (X : d.Rig) (g) : ∃ K, ∀ z, ∀ y : w.Sites z, |d.height X g y| ≤ K := by
  obtain ⟨rows⟩ := (e.armed.policy.day X).rows
  obtain ⟨c, hc⟩ := rows.bounded_gauges d.depth g
  obtain ⟨n, hn⟩ := rows.bounded_gauges d.depth (-g)
  refine ⟨max c n, fun z x => abs_le.mpr ⟨?_, ?_⟩⟩
  · unfold height measure
    rw [neg_le, ← map_neg]
    exact le_max_of_le_right (hn _ (e.measure_gauge d.positive _ _ X))
  · exact le_max_of_le_left (hc _ (e.measure_gauge d.positive _ _ X))

namespace Dossier

variable {d H e} (v : d.Dossier H e) (X : d.Rig)
include v

lemma calibrated : X.M.Calibrated X.r d.t (w.sheet w.base) :=
  e.cal (d.active _ _ v.fit) X

variable (a : Trial w)

/-- Uniform price identification at chosen orientation, for all sites.
Backtracking uses a representative at the limiting tags for this orientation;
completion echoes in the base orientation. -/
lemma identifies (s g) (h : w.Label s)
    (eq : ∀ b y, h b (w.strings s y) = d.post X g b (w.strings w.base y)) :
    ∀ᶠ i in a.U.f, ∀ (x : w.Sites (a.tags i)) (f : (w.scene w.base (a.tags i)).Framed),
      f.strings = w.strings w.base x →
      d.measure X x f g = h (w.stone x) (w.back s x) := by
  obtain ⟨r, reg⟩ := (v.proper X).regular g
  filter_upwards [a.near w.base r, a.echoes s r] with i near echo x f hf
  obtain ⟨y, hy⟩ := w.strings_surjective s (w.back s x)
  rw [← hy, eq]
  refine (v.calibrated X).plate g near.symm _ _
    (fun _ hz => reg.plateau _ le_rfl _ _ _ hz) _ ?_
  rw [hf]
  exact (echo x y hy.symm w.base).symm

lemma repr (g) :
    ∀ᶠ i in a.U.f, ∀ (x : w.Sites (a.tags i)) (f : (w.scene w.base (a.tags i)).Framed),
      f.strings = w.strings w.base x → d.height X g x = d.measure X x f g := by
  filter_upwards [v.identifies X a _ g (d.post X g) (fun _ _ => rfl)] with i hi x f hf
  exact (hi _ _ (Scene.costume_strings ..)).trans (hi x f hf).symm

lemma sync (s g) (h : w.Label s)
    (eq : ∀ b y, h b (w.strings s y) = d.post X g b (w.strings w.base y)) :
    ∀ᶠ i in a.U.f, ∀ x, d.costs X a g ⟨i, x⟩ = a.quote h ⟨i, x⟩ :=
  (v.identifies X a s g h eq).mono fun _ hi _ => hi _ _ (Scene.costume_strings ..)

lemma licensed (hx : H.On X.cell) :
    (d.slate H e X hx a).Licensed where
  proper := v.proper X
  pass := v.pass X hx
  weak := d.weak H X hx e v.valid
  claim i j cl := by
    refine v.auction X (.refl _) _ i j (.seen ?_)
    rw [cl, sub_zero]
    exact fun _ _ => Farm.mild_of_weak (d.weak H X hx e v.valid) _
  bounded g := (d.bounded e X g).imp fun _ bound _ => bound _ _
  sync g := v.sync X a _ g (d.post X g) (fun _ _ => rfl)
  oriented g s := by
    obtain ⟨st, h, reg, trap, eq⟩ := v.oriented X hx s g
    exact ⟨h, st, reg, trap, v.sync X a s g h eq⟩

end Dossier
end Stamp
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
