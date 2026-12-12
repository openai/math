module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplatePresentations
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdMetric

/-!
# Compatibility

DigitWindows independence: in the cold lattice a one-way routing with
same volume; then paired prices transfer it. This also handles
reversed intervals and even mixture through the sequence.
Uses Schanuel, OperatorBounds; credits in dependencies.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice
open GHZ (Tile)
open Tensor.Flat Filter Matrix

variable {ι : Type}

namespace PairingV
open VaryingThermalComparison

variable [ColdSwitchLaws] [Slate] {C : PriceSystem ι} {b : ColdModel C.mood} {v : ι → Profile}
variable (h : PairingV C b v)
include h

lemma persist {X : Safe C.mood} {x y : Track X} (p : x.NormalizedTrack) (q : y.NormalizedTrack)
    (e : b.showCold x = b.showCold y) : x.lat C = y.lat C := by
  have k := ((Sail.ofLit h.thermalComparison p).shadow (Sail.ofLit h.thermalComparison q)).persist
  rw [Sail.ofLit_cold,Sail.ofLit_cold,Sail.ofLit_warm,Sail.ofLit_warm] at k
  exact k e

lemma taps (X : Safe C.mood) {a t : ι → ℝ} (p : ∀ i, Taps (a i) (t i)) (ha ht hp) :
    (Track.shared X p ha ht hp).lat C = (Track.curtain X a t ha ht).lat C := by
  have l := Track.lit_curtain X (fun i => (p i).le) ha ht
  have r := Track.lit_shared X p ha ht hp
  symm
  apply h.persist l r
  refine eq_of_le_of_vol (b.show_le (.of_forall fun i => (Taps.prints_curtain ..).made)) ?_
  exact ((l.vol_showOn b.screen).trans (r.vol_showOn b.screen).symm).ge

end PairingV

open scoped Matrix.Norms.L2Operator in
private lemma neg_on {f : ValuationType} {X : Type} [Fintype X] {M : Matrix X X ℂ}
    (h : f.On M 1) : f.On (-M) 1 := by
  classical
  cases f
  · rw [ValuationType.on_arch] at *
    rwa [norm_neg]
  · exact ⟨h.1,fun i j => by rw [Matrix.neg_apply,AbsoluteValue.map_neg]; exact h.2 i j⟩

private lemma unit_pair {f : ValuationType} {X : Type} [Fintype X] [DecidableEq X]
    (hf : f.Armed) (d : f.Allows (Fintype.card X)) {g : AddCommGroup X} (F : Table g)
    {M : Matrix X X ℂ} (h : M = F.wing ∨ M = -F.wing) :
    M * Mᴴ = 1 ∧ InMat f.K M ∧ InMat f.K Mᴴ ∧ f.On M 1 ∧ f.On Mᴴ 1 := by
  have p : InMat f.K F.wingᴴ := by rw [← F.wing_dual]; exact F.dual.inMat_wing hf
  have q : f.On F.wingᴴ 1 := by rw [← F.wing_dual]; exact F.dual.on_wing d
  rcases h with rfl|rfl
  · exact ⟨F.mul_conjTranspose,F.inMat_wing hf,p,F.on_wing d,q⟩
  · rw [conjTranspose_neg]
    exact ⟨by simp,(F.inMat_wing hf).neg,p.neg,neg_on (F.on_wing d),neg_on q⟩

private lemma move_sign [Hot] (C : PriceSystem ι) {X : Safe C.mood} (g k : Twist X X)
    (e : ∀ i, g.mat i = k.mat i ∨ g.mat i = -(k.mat i)) (x : Ground C X) :
    g.move C x = k.move C x := by
  rw [Twist.move,Twist.move,AmbientLattice.rescale_self]
  rcases (C.U).eventually_or.mp (.of_forall e) with eq|eq
  · exact x.push_congr eq
  · exact le_antisymm
      (AmbientLattice.push_le.mpr ((x.arrow_push ..).neg.congr (eq.mono fun _ hi => hi.symm)))
      (AmbientLattice.push_le.mpr ((x.arrow_push ..).neg.congr (eq.mono fun i hi =>
        show -(g.mat i) = _ by rw [hi,neg_neg])))

lemma lat_turn_sign [Hot] (C : PriceSystem ι) (hf : C.fire.Armed) {X : Safe C.mood}
    (h : ∀ i, C.fire.Allows (Fintype.card (X i)))
    {g : ∀ i, AddCommGroup (X i)} (F : ∀ i, Table (g i))
    (M : Mats X.toFrame X) (hm : ∀ i, M i = (F i).wing ∨ M i = -(F i).wing) :
    ∃ k : AdmissibleGate X X, k.mat = M ∧
      ∀ b t : Drop C.mood, k.twist.move C ((pennant X (fun i => (F i).freq) b t).lat C) =
        (pennant X g t b).lat C := by
  have fit (N : Mats X.toFrame X) (p : ∀ i, N i = (F i).wing ∨ N i = -(F i).wing) :
      ∃ k : AdmissibleGate X X, k.mat = N := by
    have u := fun i => unit_pair hf (h i) (F i) (p i)
    exact ⟨⟨N,_,.tight (fun i => (u i).1) (fun i => mul_eq_one_comm.mp (u i).1)
      (.of_on (.of_forall fun i => (u i).2.2.2.1)) (.of_on (.of_forall fun i => (u i).2.2.2.2)),
      fun i => (u i).2.1,fun i => (u i).2.2.1⟩,rfl⟩
  obtain ⟨k,rfl⟩ := fit M hm
  obtain ⟨a,ea⟩ := fit (fun i => (F i).wing) (fun _ => Or.inl rfl)
  refine ⟨k,rfl,fun b t => ?_⟩
  rw [move_sign C _ a.twist (by simpa [AdmissibleGate.twist,ea] using hm), ← Track.lat_drive]
  apply Track.lat_dub
  refine .of_forall fun i => ?_
  change TileEquivalent _ _ ((pane _ _ _).push (a.mat i) _) (pane _ _ _)
  simp only [ea]
  exact TileEquivalent.turn (F i) (h i) _ _ _

@[implicit_reducible]
def Track.either {m : ValuedScale ι} {X : Safe m} (p : ι → Prop) [DecidablePred p] (x y : Track X) :
    Track X where
  tile i := if p i then x.tile i else y.tile i
  rad := (x.rad.max y.rad).of_le fun i => by
    split
    · exact le_max_left ..
    · exact le_max_right ..
  sites := (x.sites.max y.sites).of_le fun i => by
    split
    · exact le_max_left ..
    · exact le_max_right ..
  field i := by
    have k (t : Tile (X i)) (h : t = if p i then x.tile i else y.tile i) :
        InMat m.K t.gen.mat := by
      split at h
      · subst t; exact x.field i
      · subst t; exact y.field i
    exact k _ rfl

lemma Track.lat_either [Hot] {C : PriceSystem ι} {X : Safe C.mood}
    (p : ι → Prop) [DecidablePred p] (x y : Track X) (a : Ground C X)
    (hx : (∀ᶠ i in C.U, p i) → x.lat C = a) (hy : (∀ᶠ i in C.U, ¬p i) → y.lat C = a) :
    (either p x y).lat C = a := by
  rcases C.U.eventually_or.mp (.of_forall fun i => em (p i)) with k|k
  · rw [← hx k]; exact lat_dub _ (k.mono fun i hi => by simp [either,hi,TileEquivalent.refl])
  · rw [← hy k]; exact lat_dub _ (k.mono fun i hi => by simp [either,hi,TileEquivalent.refl])

namespace PairingV
variable [ColdSwitchLaws] [Slate] {C : PriceSystem ι} {b : ColdModel C.mood} {v : ι → Profile}
variable (h : PairingV C b v) {X Y : Safe C.mood}
variable (allow : ∀ i, C.fire.Allows (Fintype.card (X i)))
variable {g : ∀ i, AddCommGroup (X i)}
include h allow

lemma swatch {u t} (s : Swatch X g u t) (σ : ι → (ℂ →+* ℂ)) :
    ∃ z : Track X, (∀ i, z.tile i = voyage (σ i) (s.tile i)) ∧
      z.lat C = (pennant X g u t).lat C := by
  choose F hm using fun i => (s.insertBit i).F.voyage_wing (σ i)
  obtain ⟨k,em,hk⟩ := lat_turn_sign C h.armed allow F _ hm
  let p := fun i => (s.insertBit i).taps
  let hu := Cap.of_tendsto (u.tends.min t.tends).abs
  let ht := Cap.of_tendsto (u.tends.max t.tends).abs
  let x := Track.shared X p hu ht s.bounded
  refine ⟨Track.either (fun i => (s.insertBit i).wire) (u.wire X)
    (Track.either (fun i => u.seq i ≤ t.seq i) x (x.drive k.twist)), fun i => ?_,?_⟩
  · have v : voyage (σ i) (x.tile i) = x.tile i :=
      voyage_rat _ (Taps.field _ _ _)
    simp only [Track.either,Swatch.tile,SignedTileData.tile]
    split
    · exact (voyage_rat _ ((Track.lit_wire X u.seq u.cap i).rat)).symm
    split
    · exact v.symm
    · change (x.tile i).push (k.mat i) _ = voyage _ ((x.tile i).push _ _)
      simp only [voyage_push, v, em]
  apply Track.lat_either
  · intro k'
    apply Track.lat_dub
    filter_upwards [k'] with i hi
    simp only [pennant,Track.signed,(s.insertBit i).tie hi,Drop.wire,Track.wire,pane_of_le _ le_rfl]
    exact (TileEquivalent.diag _).symm
  intro _
  apply Track.lat_either
  · intro branch
    rw [show x.lat C = _ from h.taps X p hu ht s.bounded]
    apply Track.lat_dub
    filter_upwards [branch] with i hi
    simp only [pennant,Track.signed,Track.curtain,min_eq_left hi,max_eq_right hi,
      pane_of_le _ (mul_le_mul_of_nonneg_right hi (C.step_pos i).le)]
    exact TileEquivalent.refl _
  · intro branch
    rw [Track.lat_drive,show x.lat C = _ from h.taps X p hu ht s.bounded,← hk]
    congr 1
    apply Track.lat_dub
    filter_upwards [branch] with i hn
    have hi := le_of_not_ge hn
    simp only [pennant,Track.signed,Track.curtain,min_eq_right hi,max_eq_left hi,
      pane_of_le _ (mul_le_mul_of_nonneg_right hi (C.step_pos i).le)]
    exact TileEquivalent.refl _

lemma swatches {n : ℕ} (p : Course C.mood n) (s : ∀ j, Swatch X g (p.b j) (p.t j))
    (σ : ι → (ℂ →+* ℂ)) :
    ∃ z : Track (axes X n),
      (∀ i, z.tile i = voyage (σ i) (bunch (X i) (fun j => (s j).tile i))) ∧
      z.lat C = (Track.board X g p).lat C := by
  induction n with
  | zero =>
    refine ⟨_, fun i => ?_, rfl⟩
    rw [bunch,voyage_rat _ (field_curtain _ _ _ _)]
    simp [Track.board, Track.curtainAt, Track.curtain]
  | succ n ih =>
    obtain ⟨x,ex,lx⟩ := h.swatch allow (s 0) σ
    cases n with
    | zero =>
      refine ⟨x.relabel (fun _ => (only_axis _).symm), fun i => ?_, ?_⟩
      · simp only [Track.relabel,ex,bunch]
        rfl
      · rw [Track.board,Track.lat_relabel,Track.lat_relabel,lx]
    | succ n =>
      obtain ⟨y,ey,ly⟩ := ih p.tail (fun j => s j.succ)
      refine ⟨(x.prod y).relabel (fun _ => (split_axis _).symm), fun i => ?_, ?_⟩
      · simp only [Track.relabel,Track.prod,ex,ey,← voyage_prod,bunch]
        rfl
      · rw [Track.board,Track.lat_relabel,Track.lat_relabel]
        exact congrArg _ (Screen.display_prod_eq (s := .live C) lx ly)

omit allow in
lemma laced : Laced C where
  taps := h.taps
  swatch a := h.swatch a
  sheets {_ _} a {_ _} p e s σ := by
    obtain ⟨x,q,r⟩ := h.swatches a p s σ
    refine ⟨x.relabel (fun i => (e i).symm), fun i => ?_, ?_⟩
    · simp only [Track.relabel,q]
      rfl
    · rw [Track.lat_relabel,Track.lat_relabel,r]
  turn {_} a {_} F M hm := by
    obtain ⟨k,r,q⟩ := lat_turn_sign C h.armed a F M hm
    exact ⟨k,r, fun b t x e => by rw [Hall.val_run,e,q]⟩
  pack {_ _ _ _ x y} j k := by
    change _ = (Screen.live C).display (x.prod y)
    rw [Screen.display_prod]
    exact Hall.val_pack_of_accurate _ _ (Screen.accurate (s := .live C) (x := x) (y := y)) j k
  relabel {_ _} e {_ _} hx := by rw [Hall.val_run,hx,Track.lat_relabel]

end PairingV

private lemma rows_bundle {X Y : Type} [Fintype X] [Fintype Y] {f : ValuationType} {R : Subfield ℂ}
    {p : Tile X} (h : Shines f p ∧ InMat R p.gen.mat) (e : Y ≃ X) :
    Shines f (p.rows e) ∧ InMat R (p.rows e).gen.mat :=
  ⟨h.1.rows e, h.2.submatrix _ _⟩

theorem FlagPresentationLaws.of_prerequisites [ColdSwitchLaws] [Slate] : FlagPresentationLaws where
  kiln := inferInstance
  laced h := h.V.laced
  map_wing F := F.voyage_wing
  rows _ _ := rows_bundle
  bunch {X _ _ n} f R p h := by
    induction n with
    | zero =>
      rw [FlagTests.bunch]
      exact ⟨(gleam_curtain f le_rfl).shines,field_curtain _ _ _ _⟩
    | succ n ih =>
      cases n with
      | zero =>
        rw [FlagTests.bunch]; exact rows_bundle (h _) _
      | succ n =>
        rw [FlagTests.bunch]
        have e := ih (Fin.tail p) (fun i => h i.succ)
        exact rows_bundle ⟨(h _).1.prod e.1,(h _).2.kron e.2⟩ _
  insertBit {X _ _ _ _} f allow R a hw r hr := by
    -- transport the bundle as a predicate on tiles
    change (fun x => Shines f x ∧ InMat R x.gen.mat) (a.tile r hr)
    have e := (a.taps.scale r hr).gleams (X := X) f
    unfold SignedTileData.tile
    split
    · exact ⟨(gleam_wire ..).shines, (gleam_wire f _).rat.mono bot_le⟩
    split
    · exact ⟨e.shines,e.rat.mono bot_le⟩
    · exact ⟨e.shines.turn _ _ allow, hw.mul (e.rat.mono bot_le)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
