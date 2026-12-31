module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Perspective
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Duet
import OAI.NumberTheory.Langlands.AF.ScalesBasic
/-! # Passive compatibility of duet -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section Edge
open _root_.CategoryTheory

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

variable {s : O.Scope} {d pad : ℕ} {p : Plate d pad} {g : Focus O}
variable (t : Beamlet O d) (r : Lens g) (h : t.SafeOn s p)
variable (q : p.panel.Test) (k : ℕ) (j : q.Layer (k+1)) (i : q.Layer k)

abbrev Beamlet.fire (t : Beamlet O d) (g : Focus O) (h : t.SafeOn s p) (q : p.panel.Test)
    (k : ℕ) (j : q.Layer (k+1)) (i : q.Layer k) :=
  g.l.read (Beamlet.tile h (q.pt i)).live (Beamlet.tile h (q.pt j)).live
    ((t.ruler.reel.map (p.cross q k j i)).wl _)

theorem Perspective.frame_arrow (v : Perspective g) :
    ((t.band r h).edge q k j i).app O.seed ≫ₐ g.col (Beamlet.tile h (q.pt j)) =
      g.col (Beamlet.tile h (q.pt i)) ≫ₐ t.fire g h q k j i :=
  v.films O.root (t.calibr.go (p.cross q k j i)) _ _

theorem Perspective.map_arrow (v : Perspective g) :
    (f.see U).map ((t.band r h).printArrow q k j i ≫ₐ r.ι (Beamlet.tile h (q.pt j))) =
      (f.see U).map (r.ι (Beamlet.tile h (q.pt i))) ≫ₐ t.fire g h q k j i := by
  erw [AF.map_seq,← Lens.via,← Mor.seq_assoc,← v.prints t r h q k j i,Mor.seq_assoc,
    v.frame_arrow t r h q k j i,← Mor.seq_assoc,Lens.via]
  rfl

end Edge


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {a : ℚ} {t : XP.Narrow (f.years I)}
local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a


omit [Db.Law] in
lemma Starlight.see_scales (f : Starlight) (U : UFrame I) : (f.see U).Scales 1 :=
  Stock.Step.functor_scales ..

variable (A : StarFinder f U F m c) (B : MoonFinder f U F m c t a)
variable {s : (f.bare U F m c).Scope} {s' : (f.paid U F m c t a).Scope}

theorem StarFinder.clean (v : Perspective A.focus)
    {d pad : ℕ} {p : Plate d pad} (t : Beamlet X₀ d) (h : t.SafeOn s p)
    (q : p.panel.Test) (k : ℕ) (j : q.Layer (k+1)) (i : q.Layer k) :
    (f.see U).map ((t.band A.lens h).printArrow q k j i) =
      t.fire A.focus h q k j i := by
  have hy := v.map_arrow t A.lens h q k j i
  change (f.see U).map (_ ≫ₐ aid _) = (f.see U).map (aid _) ≫ₐ _ at hy
  erw [Mor.seq_aid,AF.map_aid,Mor.aid_seq] at hy
  exact hy

def MoonFinder.Wax :=
  ∀ (x : (X₁).Seed) (p : (X₁).Token) h, (show (X₁).D from x.2) + (X₁).fee p = 0 →
    (B.focus.frame x p h).IsIso

theorem MoonFinder.Wax.iso (v : B.Wax) (r : Lens B.focus)
    (i : s'.Eye) (e : i.fee = 0) : (r.ι i).IsIso := by
  apply (f.see_scales U).faithful_one.of_map_isIso
  rw [← Lens.via]
  exact (r.read i).hom_isIso.seq (v _ _ _ ((zero_add _).trans e))

namespace Tandem

variable {d pad : ℕ} {x v : Qty} {b : ℚ} {p : Plate d pad}
variable (j : Tandem f U F m c t a d x b v)
variable (r : Lens B.focus)
variable (h : j.bare.SafeOn s p) (k : j.paid.SafeOn s' p)

/-- Paid wires inside bare wires. -/
abbrev wall (n : p.Point) :
    Mor (r.wire ((j.paid.band r k).tile n))
      (A.lens.wire ((j.bare.band A.lens h).tile n)) :=
  r.ι _

theorem square (vp : Perspective B.focus) (vb : Perspective A.focus)
    (q : p.panel.Test) (n : ℕ) (y : q.Layer (n+1)) (z : q.Layer n) :
    (j.paid.band r k).printArrow q n y z ≫ₐ j.wall A B r h k (q.pt y) =
      j.wall A B r h k (q.pt z) ≫ₐ (j.bare.band A.lens h).printArrow q n y z := by
  apply (f.see_scales U).faithful_one
  erw [vp.map_arrow j.paid.toBeamlet r k q n y z,AF.map_seq,
    A.clean vb j.bare.toBeamlet h q n y z]
  rfl

theorem wall_iso (dull : b = 0) (wax : B.Wax) (n) :
    (j.wall A B r h k n).IsIso :=
  wax.iso B r _ ((j.fee _).trans dull)

end Tandem



end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
