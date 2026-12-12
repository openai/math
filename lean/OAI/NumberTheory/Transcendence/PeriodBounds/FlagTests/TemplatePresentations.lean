module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Pairing
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentTracks
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions

/-!
# Literal template representations

For *Arithmetic estimates* B6, *p-adic Schanuel* §7.3. A pattern of possibly varying taps,
using normalized GHZ on an ordered interval or its Fourier
on a reversed interval. Data may vary at every axis and index.
Also taking entries along varying embeddings.

`Laced`: raw lattice compatibility with the canonical
representations (single and product). Also compatibility of
products/relabeling with points in the Hall when applicable.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open GHZ (Tile)

variable {ι : Type}

/-- All options are populated to avoid casts: taps between the
sorted temperatures; a Fourier table (used when reversed);
a flag saying whether to use the wire instead, allowed only at ties. -/
structure SignedTileData {X : Type} (g : AddCommGroup X) (b t : ℝ) where
  taps : Taps (min b t) (max b t)
  F : Table g
  wire : Bool
  tie : wire → b = t

namespace SignedTileData

variable {X : Type} [Fintype X] {g : AddCommGroup X} {b t : ℝ}

abbrev some (g : AddCommGroup X) (b t : ℝ) (w : Bool) (e : w → b = t) :
    SignedTileData g b t :=
  ⟨.rich ∅ (min_le_max), .any _, w, e⟩

lemma surj (F : Table g) : Surj F.wing := by
  classical
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,F.mul_conjTranspose⟩

def tile (a : SignedTileData g b t) (h : ℝ) (hh : 0 ≤ h) : Tile X :=
  let x := (a.taps.scale h hh).tile X
  if a.wire then Tile.wire X (b*h)
  else if b ≤ t then x
  else x.push a.F.wing (surj _)

end SignedTileData

/-- Product convention matching `Track.board`. Empty product
chooses a singleton format. -/
def bunch (X : Type) [Fintype X] [Nonempty X] :
    {n : ℕ} → (Fin n → Tile X) → Tile (Fin n → X)
  | 0, _ => Tile.curtain _ 0 0
  | 1, f => (f 0).rows (only_axis _)
  | _+2, f => ((f 0).prod (bunch X (Fin.tail f))).rows (split_axis _)

lemma bunch_empty (X : Type) [Fintype X] [Nonempty X] (f : Fin 0 → Tile X) :
    bunch X f = Tile.curtain _ 0 0 := by rw [bunch]

lemma bunch_one (X : Type) [Fintype X] [Nonempty X] (f : Fin 1 → Tile X) :
    bunch X f = (f 0).rows (only_axis _) := by rw [bunch]

lemma bunch_more (X : Type) [Fintype X] [Nonempty X] (n : ℕ) (f : Fin (n+2) → Tile X) :
    bunch X f = ((f 0).prod (bunch X (Fin.tail f))).rows (split_axis _) := by rw [bunch]

structure Swatch {m : ValuedScale ι} (X : Safe m) (g : ∀ i, AddCommGroup (X i))
    (b t : Drop m) where
  insertBit : ∀ i, SignedTileData (g i) (b.seq i) (t.seq i)
  bounded : Cap m.U (fun i => (insertBit i).taps.size)

abbrev Swatch.tile {m : ValuedScale ι} {X : Safe m} {g b t} (s : Swatch X g b t) (i : ι) :
    Tile (X i) :=
  (s.insertBit i).tile _ (m.step_pos i).le

/-- With templates in coordinates e. -/
abbrev sheets {m : ValuedScale ι} {X Y : Safe m} {g} {n : ℕ} (p : Course m n)
    (e : ∀ i, Y i ≃ (Fin n → X i)) (s : ∀ j, Swatch X g (p.b j) (p.t j))
    (i : ι) : Tile (Y i) :=
  (bunch (X i) (fun j => (s j).tile i)).rows (e i)

variable [OperatorBounds]

/-- Conjugates as well: in particular a field-valued formula
at varying embeddings. No width rate needed (Fourier
used only when width allowed). -/
structure Laced (C : PriceSystem ι) : Prop where
  taps (X : Safe C.mood)
    {a b : ι → ℝ} (p : ∀ i, Taps (a i) (b i)) (ha hb hp) :
    (Track.shared X p ha hb hp).lat C = (Track.curtain X a b ha hb).lat C
  swatch {X : Safe C.mood} (h : ∀ i, C.fire.Allows (Fintype.card (X i)))
    {g b t} (s : Swatch X g b t) (σ : ι → (ℂ →+* ℂ)) :
    ∃ z : Track X, (∀ i, z.tile i = voyage (σ i) (s.tile i)) ∧
      z.lat C = (pennant X g b t).lat C
  sheets {X Y : Safe C.mood} (h : ∀ i, C.fire.Allows (Fintype.card (X i)))
    {g} {n : ℕ} (p : Course C.mood n) (e : ∀ i, Y i ≃ (Fin n → X i))
    (s : ∀ j, Swatch X g (p.b j) (p.t j)) (σ : ι → (ℂ →+* ℂ)) :
    ∃ z : Track Y, (∀ i, z.tile i = voyage (σ i) (sheets p e s i)) ∧
      z.lat C = ((Track.board X g p).relabel fun i => (e i).symm).lat C
  turn {X : Safe C.mood} (h : ∀ i, C.fire.Allows (Fintype.card (X i)))
    {g : ∀ i, AddCommGroup (X i)} (F : ∀ i, Table (g i))
    (M : Mats X.toFrame X) (hm : ∀ i, M i = (F i).wing ∨ M i = -(F i).wing) :
    ∃ k : AdmissibleGate X X, k.mat = M ∧
      ∀ (b t : Drop C.mood) (x : Hall C X),
        x.val = (pennant X (fun i => (F i).freq) b t).lat C →
        (run k x).val = (pennant X g t b).lat C
  pack {X Y : Safe C.mood} {x : Hall C X} {y : Hall C Y}
    {u : Track X} {v : Track Y} (h : x.val = u.lat C) (k : y.val = v.lat C) :
    (x ⊠ y).val = (u.prod v).lat C
  relabel {X Y : Safe C.mood} (e : ∀ i, X i ≃ Y i) {x : Hall C X} {u : Track X}
    (h : x.val = u.lat C) :
    (run (AdmissibleGate.perm e) x).val = (u.relabel e).lat C

structure FlagPresentationLaws : Prop where
  kiln : OperatorBounds
  laced [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (h : Pairing C b v) : Laced C
  map_wing {X : Type} [Fintype X] {g : AddCommGroup X} (F : Table g) (σ : ℂ →+* ℂ) :
    ∃ G : Table g, F.wing.map σ = G.wing ∨ F.wing.map σ = -G.wing
  rows {X Y : Type} [Fintype X] [Fintype Y] (f : ValuationType) (R : Subfield ℂ)
    {p : Tile X} (h : Shines f p ∧ InMat R p.gen.mat) (e : Y ≃ X) :
    Shines f (p.rows e) ∧ InMat R (p.rows e).gen.mat
  bunch {X : Type} [Fintype X] [Nonempty X] {n} (f : ValuationType) (R : Subfield ℂ)
    (p : Fin n → Tile X) (h : ∀ i, Shines f (p i) ∧ InMat R (p i).gen.mat) :
    Shines f (bunch X p) ∧ InMat R (bunch X p).gen.mat
  insertBit {X : Type} [Fintype X] {g : AddCommGroup X} {b t : ℝ}
    (f : ValuationType) (allow : f.Allows (Fintype.card X))
    (R : Subfield ℂ) (a : SignedTileData g b t) (hw : InMat R a.F.wing) (r) (hr) :
    Shines f (a.tile r hr) ∧ InMat R (a.tile r hr).gen.mat

section

-- Also using our representation rule along an outer course,
-- at varying embeddings in a bank.
variable {m : ValuedScale ι} {b : ColdModel m}

lemma Laced.in_bank (h : Laced b.C)
    {X Y : Safe m} {g} {n} (p : Course m n) (e : ∀ i, Y i ≃ (Fin n → X i))
    (s : ∀ j, Swatch X g (p.b j) (p.t j))
    (σ : (Σ i, b.J i) → (ℂ →+* ℂ)) :
    ∃ z : Track (b.row Y), (∀ i, z.tile i = voyage (σ i) (FlagTests.sheets p e s i.1)) ∧
      z.lat b.C = b.showCold ((Track.board X g p).relabel fun i => (e i).symm) := by
  let p' : Course b.C.mood n := ⟨fun i => p.seq i.1,b.screen.cap p.cap⟩
  let g' : ∀ i, AddCommGroup (b.row X i) := fun i => g i.1
  let s' : ∀ j, Swatch (b.row X) g' (p'.b j) (p'.t j) :=
    fun j => ⟨fun i => (s j).insertBit i.1, b.screen.cap (s j).bounded⟩
  obtain ⟨z,hz,w⟩ := h.sheets (X := b.row X) (Y := b.row Y) (fun _ => Fintype.card_pos)
    p' (fun i => e i.1) s' σ
  refine ⟨z,hz,w.trans (congrArg (Track.lat _) (Track.ext fun i => ?_))⟩
  simp only [Track.relabel,Screen.play,Track.tile_board]
  rfl

end

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
