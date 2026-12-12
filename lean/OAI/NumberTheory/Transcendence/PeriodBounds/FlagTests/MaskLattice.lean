module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.MaskConvexity
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdSwitches
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdMaskPrice
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.SwitchBound

/-!
# Lattice identification for masks

Here we also bridge snowbanks to the (legacy) clouds
of Conjecture.Template. In particular we invoke there the
lemma on scalar resources. The argument for passing from
finite-level coupling to equality in the lattice is an
adaptation of `frosted_of_cover` and other material in
GHZ.Close.PeriodDetection.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel GHZ Circuit Presentation ShiftedLattice Tensor Tensor.Flat
open Filter Topology

section finite
variable {X : Type} [Fintype X] {g : AddCommGroup X}
variable {Y : Type} [Fintype Y] {k : AddCommGroup Y}
variable {n : ℕ} {f : ValuationType}

lemma gleam_panes (g : AddCommGroup X) (h : f.Allows (Fintype.card X)) (p : Pos n) :
    Gleam f (panes g p) := by
  induction n with
  | zero => rw [panes]; exact gleam_curtain _ le_rfl
  | succ n ih =>
    cases n with
    | zero => rw [panes]; exact (gleam_pane g h _ _).rows _
    | succ n => rw [panes]; exact ((gleam_pane g h _ _).prod (ih _)).rows _

lemma Plan.gleam (q : Plan g k n) (h : f.Allows (Fintype.card X)) (p : Pos n) :
    Gleam f (q.tile p) :=
  (gleam_panes _ h _).rows _

private abbrev place (p : Pos n) (h : ℝ) : Pos n :=
  (fun i => p.1 i * h, fun i => p.2 i * h)

private lemma rent_place (X : Type) [Fintype X] (p : Pos n) (h M : ℝ) :
    rent X (M*h) (place p h) = -SupportedAction.cost X h M p := by
  simp only [rent_eq, SupportedAction.cost, PhaseCost.size, place, ← Finset.sum_mul]
  ring

private lemma mask_form (c : Chart g k n) (h M : ℝ) (p : Pos n) :
    SupportedAction.Form c h M p (c.mask (M*h) (place p h)) := by
  refine ⟨c.mat_surj, ?_⟩
  rw [← rent_place]; rfl

lemma SupportedAction.exact_price (v : Profile) (ht : v.Tight) (hc : OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic v) :
    Exact v := by
  intro n X Y _ _ g k c k' p h M h0 hp
  refine ⟨_, mask_form .., c.field_mat _, fun s => ?_⟩
  have e : place p h = h • p := by ext <;> exact mul_comm ..
  have hz := k'.income_eq ht hc
    (show ‖place p h‖ ≤ M*h by
      rw [e,norm_smul,Real.norm_of_nonneg h0,mul_comm]
      exact mul_le_mul_of_nonneg_right hp h0) s
  change (c.mask _ _).gen.coldVolume .. + rent X (M*h) (place p h) = 0 at hz
  rwa [rent_place, ← sub_eq_add_neg, sub_eq_zero] at hz

end finite

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m} {n : ℕ}

lemma Deck.Pick.gleam {p : Course m n} {d : Deck X Y n} (e : d.Pick p)
    (f : ValuationType) (i) (h : f.Allows (Fintype.card (X i))) :
    Gleam f (e.track.tile i) := by
  rw [tile_track]; exact Plan.gleam _ h _

lemma Deck.Pick.lit {p : Course m n} {d : Deck X Y n} (e : d.Pick p)
    (h : ∀ i, m.fire.Allows (Fintype.card (X i))) : e.track.NormalizedTrack :=
  fun i => e.gleam _ _ (h i)

abbrev Track.beside (x : Track X) (w : Track (unitR : Safe m)) : Track X :=
  (x.prod w).relabel (fun _ => .prodPUnit _)

namespace ColdModel
variable (b : ColdModel m)

@[implicit_reducible] def season : Season ι where
  U := m.U
  eps := m.step
  eps_pos := m.step_pos
  eps_zero := m.step_zero
  side := b.side

@[implicit_reducible] def model : Model b.season where
  κ := b.screen.κ
  W := b.burn.env _ b.price
  ix := b.screen.atIndex
  eps _ := rfl
  side _ := rfl
  follows := b.follows

abbrev post (X : Safe m) : ThermalReg b.season.thermalScale := { idx := X.idx }

@[implicit_reducible]
def series (x : Track X) : Series b.season (b.post X) :=
  ⟨x.tile, Cap.mild x.rad⟩

variable [Hot]
open scoped Matrix.Norms.L2Operator

/-- Definitionally, this is `b.showCold x`. -/
abbrev legacy (x : Track X) := (b.series x).lat b.model

omit [Hot] in
lemma legacy_eq (x : Track X) : b.legacy x = b.showCold x := rfl

lemma show_le {x y : Track X} (h : ∀ᶠ i in m.U, (x.tile i).Made (y.tile i)) :
    b.showCold x ≤ b.showCold y := by
  classical
  let W := b.model.W
  change b.legacy _ ≤ b.legacy _
  refine Series.lat_le_of_routes _ (c := W.eps) ?_ (b.eventually_iff.mpr ?_)
  · change W.Mild (fun j => W.eps j / W.eps j)
    simpa [div_self (W.eps_pos _).ne'] using W.mild_const 1
  filter_upwards [h] with i hi
  obtain ⟨hp,E,hE,hm⟩ := hi
  have he := (b.zero i).const_mul ‖E‖
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds (m.step_pos i))] with k hk
  have hn := (m.step_pos i).le
  exact Tile.play_routes hp ⟨E, ⟨hn, hE.mono hn, (ThermalPrice.op_iff ..).mpr <|
    le_trans ((le_div_iff₀ (W.t_pos _)).mpr hk)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩, hm⟩

lemma show_beside (x : Track X) {w : Track (unitR : Safe m)}
    (h : vol (b.showCold w) = 0) :
    b.showCold (x.beside w) = b.showCold x := by
  have hw : b.legacy w = (Series.wire unitR 0).lat b.model := by
    rw [Series.lat_wire_zero]
    exact Series.lat_scalar _ (b.series w) h
  exact (Series.relabel_lat_congr _ (Series.prod_lat_congr (p := b.series x) rfl hw)
    (Y := b.post X) (fun _ => .prodPUnit ..)).trans (Series.lat_unit_right ..)

variable [PresentationLaws] {v : ι → Profile}

lemma vol_pick {d : Deck X Y n} {p} (e : d.Pick p) :
    vol (b.showCold e.track) = 0 :=
  Track.NormalizedTrack.vol_lat b.C (x := b.screen.play _) (fun _ => e.gleam .arch _ Fintype.card_pos)

lemma vol_onDeck (d : Deck X Y n) (p : Course m n) : vol (b.onDeck d p) = 0 :=
  b.vol_pick (d.pick p)

namespace RealizesProfiles
variable {b} (hb : b.RealizesProfiles v)

include hb in
lemma vol_spot {x : Track Y} {a : ι → Finset ℝ} (h : ∀ i, Spot (v i) (a i) (x.tile i)) :
    vol (b.showCold x) = 0 := by
  rw [hb.vol_show (fun i => (h i).field)]
  change OAI.Analysis.trim b.U (fun j => PhaseCost.income ..) = _
  simp [(h _).zero]

/-- Lattice representation including volume; the (z)'s are
mask tracks. We'll also use them to establish convexity. -/
lemma mask (hb : b.RealizesProfiles v) (d : Deck X Y n) (p : Course m n)
    (M : ι → ℝ) (hp : ∀ i, ‖p.seq i‖ ≤ M i) (hM : Cap m.U M) :
    ∃ z : Track Y,
      (∀ i, z.tile i = (d.c i).mask (M i * m.step i) (p.loc i)) ∧
      ∀ (e : d.Pick p), b.showCold z = b.showCold e.track := by
  let R (i) := M i * m.step i
  have hloc (i) : ‖p.loc i‖ ≤ R i := by
    rw [p.norm_loc]; exact mul_le_mul_of_nonneg_right (hp i) (m.step_pos i).le
  let a (i) := (p.loc i).palette (R i)
  have si {Y : Safe m} {f : ∀ i, Tile (Y i)} (h : ∀ i, Spot (v i) (a i) (f i)) (i) :
      (f i).gen.portLayout.sites ⊆ a i := by
    have s := (h i).sites
    rwa [Finset.insert_eq_of_mem ((p.loc i).zero_mem _)] at s
  let mk {Y : Safe m} (f : ∀ i, Tile (Y i)) (h : ∀ i, Spot (v i) (a i) (f i)) : Track Y := {
    tile := f
    rad := hM.of_le fun i => (div_le_iff₀ (m.step_pos _)).mpr <|
      (PortLayout.rad_le_iff ..).mpr fun _ hx =>
        Pos.palette_abs _ _ (hloc i) (si h _ hx)
    sites := (Cap.const (2*n+3)).of_le fun i =>
      (Finset.card_le_card (si h i)).trans (Pos.card_palette ..)
    field i x y := (bot_le : ⊥ ≤ m.K) ((h i).field x y)
  }
  let g (i) := (d.c i).mask (R i) (p.loc i)
  have hg (i) : Spot (v i) (a i) (g i) :=
    (d.clear i).mask_spot (hb.tight i) (hb.conic i) (hloc i)
  refine ⟨mk g hg, fun _ => rfl, fun e => ?_⟩
  have hc (i) : Couples (v i) (a i) (e.track.tile i) (g i) := by
    rw [Deck.Pick.tile_track]
    exact Chart.couples_mask (e.fits_loc i) (hb.tight i) (hloc i)
  choose w r hw hr he hz using hc
  let u : Track (unitR : Safe m) := mk w hw
  trans b.showCold (mk r hr)
  · exact eq_of_le_of_vol (b.show_le (.of_forall hz))
      (by rw [hb.vol_spot hr,hb.vol_spot hg])
  · symm
    refine eq_of_le_of_vol ?_ (by rw [vol_pick,hb.vol_spot hr])
    rw [← b.show_beside _ (w := u) (hb.vol_spot hw)]
    exact b.show_le (.of_forall he)

include hb

lemma mask_form (d : Deck X Y n) (p : Course m n)
    (M : ι → ℝ) (hp : ∀ i, ‖p.seq i‖ ≤ M i) (hM : Cap m.U M) :
    ∃ z : Track Y,
      (∀ i, SupportedAction.Form (d.c i) (m.step i) (M i) (p.seq i) (z.tile i)) ∧
      b.showCold z = b.onDeck d p := by
  obtain ⟨z,hz,h⟩ := hb.mask d p M hp hM
  refine ⟨z, fun i => ?_, h _⟩
  rw [hz]; exact FlagTests.mask_form ..

lemma eq_pick {d : Deck X Y n} {p : Course m n} (e : d.Pick p) :
    b.showCold e.track = b.onDeck d p :=
  let ⟨_,_,h⟩ := hb.mask d p _ (fun _ => le_rfl) p.cap
  (h e).symm.trans (h (d.pick p))

end RealizesProfiles
end ColdModel
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
