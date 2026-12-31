module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.WireSys.Preamp
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.Wheel
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpControl
import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpLever

/-!
# Coefficients with battery packs

We distinguish passive and active coefficients (cf. Paper IV, pairing:282 and probes:supports).

* `Packed`: stock (active coefficients) with an amplifier,
  i.e. able to use all passive battery presentations.
* `Amplified`: the positions are the stock's own, and amplification is full.
* Dictionary: `feed` passive presentations to obtain active arrows;
  for `Amplified`, get all active arrows this way.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  {S T : Store.{0}} {B : ChartBook S} {K : PackOn B N}

/-- Active coefficients admitting battery amplification. The store for the
batteries need not be the stock's whole store. -/
structure Packed (K : PackOn B N) (σ : S.Hom T) where
  w : Stock N T
  amp : (WireSys.ofCategory N).Amplifier K w.sys
  dances : amp.Dances σ w.ctrl.storage
  unit : w.port.W = 1

/-- Full amplification, using the stock's own store. -/
structure Amplified (K : PackOn B N) extends Packed K (.id S) where
  full : amp.Full

/-- Equal lengths match after battery amplification.
This is a condition just on the input category and battery supply. -/
def Matches (K : PackOn B N) : Prop :=
  ∀ ⦃X Y⦄, len N X = len N Y →
    ∃ i, Nonempty (IsoA (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y))

/-- Two charts can be enlarged to a common chart (use `feed_install`). -/
theorem union_chart (i j : B.Chart) :
    ∃ k, B.loc k = B.loc i ⊔ B.loc j ∧ (∃ a, B.Split a i k) ∧ ∃ b, B.Split b j k := by
  obtain ⟨k, h⟩ := B.exists_loc ((B.tiny i).sup (B.tiny j))
  exact ⟨k, h, B.exists_prefix (h.symm ▸ le_sup_left), B.exists_prefix (h.symm ▸ le_sup_right)⟩

namespace Packed

variable {σ : S.Hom T} (U : Packed K σ)

include U in
theorem small : K.Small (len N) :=
  fun i => (WireSys.mass_ofCategory ..).symm.trans (U.amp.small i)

theorem rank (X : N) : U.w.rank X = len N X := by
  exact (U.w.port.mass_eq X).symm.trans
    ((U.amp.base.mass_eq X).symm.trans (WireSys.mass_ofCategory ..))

theorem length (X : N) : len _ (U.w.F X) = len N X := by
  rw [U.w.port.len_val, U.unit, one_mul]
  exact U.rank X

theorem base_range {X Y} (f : Mor X Y) : U.amp.base f.range = (U.w.F.map f).range := by
  rw [← Mor.push_top, ← Mor.push_top]
  exact (U.amp.base.app_map f _).trans (congrArg _ U.amp.base.app_top)

theorem base_sub {X} (p : Sb X) : U.amp.base p = U.w.F.sub p :=
  (congrArg _ p.range_incl.symm).trans (U.base_range _)

/-- The functor from the passive category (as for `Stock.Console`). -/
theorem scales : U.w.F.Scales 1 := by
  refine AF.scales_one_iff_rk.mpr fun X Y f => ?_
  have h := U.amp.base.rk_app (X := Y) f.range
  rw [U.base_range] at h
  change (len _).sb _ / U.w.port.W = _ at h
  rwa [U.unit, div_one] at h

theorem allLengths [U.w.Sound] : AllLengths N where
  exists_len r hr := by
    obtain ⟨X, h⟩ := Stock.Sound.avail (W := U.w) r hr
    exact ⟨X, (U.rank _).symm.trans h⟩

/-! ## Rewrite as a porthole amplifier -/

variable (N)

/-- Passive port. The normalized rank has an extra division by 1,
compared to `WireSys.ofCategory`. -/
@[implicit_reducible] def passive : Porthole (AF.id N) where
  ten := (WireSys.ofCategory N).ten
  W := 1
  unit := len_tUnit N
  pos := zero_lt_one
  sz {X} a Y := by
    rw [div_one]
    change _ = _ * len N Y
    rw [← WireSys.mass_ofCategory N Y]
    exact (WireSys.ofCategory N).len_cyl _ a

def unscale : (passive N).sys.Emb (WireSys.ofCategory N) where
  toHom := .id _
  app_cyl _ _ _ := rfl
  rk_app _ := (div_one _).symm

variable {N}

/-- Same amplifier between portholes. -/
abbrev asAmp : (passive N).sys.Amplifier K U.w.sys := U.amp.pre (unscale N)

theorem asAmp_dances : U.asAmp.Dances σ U.w.ctrl.storage :=
  U.dances.pre _

/-! ## Arrow dictionary -/

variable (i : B.Chart) {X Y : N}

/-- Use a physical arrow in storage. -/
abbrev feed (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) : U.w.arr X Y :=
  U.asAmp.tick i f

theorem graph_feed (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    U.w.F.graphSb (U.feed i f) =
      U.amp.close i ((tLeft _).graphSb f) :=
  ((U.asAmp.socket i).graph _).symm

theorem feed_injective : Function.Injective (U.feed (X := X) (Y := Y) i) := by
  intro f g e
  have h := congrArg U.w.F.graphSb e
  rw [U.graph_feed, U.graph_feed] at h
  exact (tLeft _).graphSb_inj.mp (U.amp.close_injective i h)

theorem rank_feed (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    (len _).rk (U.feed i f) = (len _).rk f := by
  have h : (U.feed i f).range = U.amp.close i f.range := by
    rw [← Mor.push_top, ← Mor.push_top]
    exact (congrArg _ (U.amp.close_top i).symm).trans (U.asAmp.tick_push i f _)
  rw [Length.rk, h]
  have r := U.amp.rk_close i (X := Y) f.range
  change (len _).sb _ / U.w.port.W = _ at r
  rwa [U.unit, div_one] at r

theorem feed_passive (f : Mor X Y) : U.feed i (_ ◁ₐ f) = U.w.F.map f :=
  U.asAmp.tick_passive i f

theorem feed_id : U.feed (X := X) i (aid _) = aid _ :=
  U.asAmp.tick_id i

section

variable (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y))

theorem feed_seq {Z} (g : Mor (K.bat i ⊗ₒ Y) (K.bat i ⊗ₒ Z)) :
    U.feed i (f ≫ₐ g) = U.feed i f ≫ₐ U.feed i g :=
  U.asAmp.tick_seq i f g

theorem feed_add (g : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    U.feed i (f + g) = U.feed i f + U.feed i g :=
  (U.asAmp.socket i).hom.mapWire_add f g

theorem wr_feed (Z : N) :
    U.w.A.wr (U.feed i f) Z =
      U.feed i ((tAssoc ..).inv ≫ₐ f ▷ₐ Z ≫ₐ (tAssoc ..).hom) :=
  U.asAmp.tick_wr i f Z

theorem supports_feed : U.w.stored.Supports (σ.region (B.loc i)) (U.feed i f) := by
  apply (U.w.ctrl.supports_graph_iff ..).mp
  rw [U.graph_feed]
  exact U.dances.support _ _

/-- Insert a spectator. -/
theorem feed_install {j k} (h : B.Split j i k) :
    U.feed k (K.installCmd h f) = U.feed i f :=
  U.asAmp.tick_install j h f

theorem move_feed {m j} (h : B.Sends m i j) :
    U.w.stored.move (σ.move m) (U.feed i f) = U.feed j (K.renameCmd h f) := by
  apply U.w.F.graphSb_inj.mp
  rw [← U.w.ctrl.move_graph, feed, feed, U.asAmp.tick_graph,
    U.asAmp.tick_graph, ← K.relocate_fork]
  exact U.asAmp_dances.equiv h _

end

/-! ## Matching -/

/-- Equal-length wires match in storage. -/
def MatchesWires : Prop :=
  ∀ ⦃X Y⦄, len N X = len N Y → Nonempty (IsoA (U.w.F X) (U.w.F Y))

theorem matchesWires_of_matches (m : Matches K) : U.MatchesWires := by
  intro X Y h
  obtain ⟨i, ⟨e⟩⟩ := m h
  exact ⟨U.asAmp.tickIso i e⟩

theorem matchesWires_of_sound [U.w.Sound] : U.MatchesWires :=
  fun _ _ h => Stock.Sound.rich (by rw [U.length, U.length, h])

variable {U}

theorem MatchesWires.bank (m : U.MatchesWires)
    {b} (hb : T.Bank b) {X Y} (h : len N X = len N Y) :
    ∃ e : IsoA (U.w.F X) (U.w.F Y), U.w.stored.Supports b e.hom := by
  obtain ⟨e⟩ := m h
  exact U.w.stored.exists_iso hb e

end Packed

/-! ## With full amplification -/

namespace Amplified

variable (U : Amplified K) {X Y : N}

theorem asAmp_full : U.asAmp.Full := fun _ q => U.full q

theorem exists_feed (f : U.w.arr X Y) : ∃ i g, U.feed i g = f :=
  U.asAmp_full.spin_exists f

/-- Arrows supported on a bank are exactly those with presentations there. -/
theorem supports_bank_iff {b} (hb : S.Bank b) (f : U.w.arr X Y) :
    U.w.stored.Supports b f ↔ ∃ i, B.loc i ≤ b ∧ ∃ g, U.feed i g = f := by
  constructor
  · intro h
    obtain ⟨i, le, a⟩ := U.asAmp_dances.common_chart U.asAmp_full hb
      (fun _ : Unit => U.w.F.graphSb f)
      (fun _ => (U.w.ctrl.supports_graph_iff ..).mpr h)
    obtain ⟨p, e⟩ := a ()
    exact ⟨i, le, U.asAmp.reflect_spin i p f e⟩
  · rintro ⟨i, hi, g, rfl⟩
    exact (U.supports_feed i g).mono hi

end Amplified

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
