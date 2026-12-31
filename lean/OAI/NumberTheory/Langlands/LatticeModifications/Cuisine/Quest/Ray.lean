module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Curtain
public import OAI.NumberTheory.Langlands.AF.SubFrame

/-!
# Comparison through the first-window reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

open PIT LongBridge

open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I}
  {p q : Lamps M} {c : Curtain p q}
  {a b : Batch M.N} {v w : Vault p}

structure Glass (U : UFrame I) (c : Curtain p q) : Prop where
  clear : ∀ i X, (q i).film.Clear X
  fac : ∀ i, (q i).factor = 1
  down : c.Down U

variable [Serre.Available.{0}]

namespace Glass
variable (g : Glass U c)

abbrev path (g : Glass U c) := clearPath (films q) g.clear g.fac
abbrev α (g : Glass U c) : AF (bowl U q).C (till U p).C :=
  g.down.α g.clear g.fac

lemma scales : g.α.Scales 1 := g.down.scales g.clear g.fac

def kit (g : Glass U c) (ha : (plank U q).ok (glow q a)) :
    IsoA (wire U q a) (g.path.beam U (meal U q a)) :=
  (g.path.joint U _ ha).iso

abbrev slit (g : Glass U c) (ha : (plank U q).ok (glow q a)) :=
  Sq.epi _ (g.kit ha).hom_epic

lemma square (ha : (plank U q).ok (glow q a)) (hb : (plank U q).ok (glow q b))
    (f : Tape M a b) :
    (g.slit ha).Square (g.slit hb) (wireMap U q f)
      ((g.path.beam U).map (mealMap U q f)) := by
  have e : wireMap U q f ≫ₐ (g.kit hb).hom =
      (g.kit ha).hom ≫ₐ (g.path.beam U).map (mealMap U q f) :=
    (g.path.joint_arrow U _ _ ha hb (f.map q)).comm
  intro x y h
  rw [slit, Sq.epi_has] at h ⊢
  rw [← h, ← Mor.seq_apply, e, Mor.seq_apply]

end Glass

structure Ray (g : Glass U c) (v : Vault p) (a : Batch M.N) : Prop where
  fits : (plank U q).ok (glow q a)
  good : (v.ports a).Good U
  high : v.cut U a false = ⊤
  low : v.cut U a true = ((wheel U p).depth _).range

namespace Ray

variable {g : Glass U c}

lemma optic (r : Ray g v a) :
    g.down.bridge.Optic g.path (amberPath (films p))
      (g.slit r.fits) r.good.sq (g.down.drain (M.value a)) := by
  apply g.down.optic
  · simp [Glass.slit]
  · simp [Glass.slit]
    exact (g.kit _).hom_monic.ker
  · exact r.good.sq_hi.trans r.high
  · exact r.good.sq_lo.trans r.low

def iso (r : Ray g v a) : IsoA (g.α (meal U q a)) (v.cash U a) :=
  r.optic.iso.symm

variable (r : Ray g v a) (t : Ray g w b)

include r t in
lemma earns (f : Tape M a b) : v.Earns w U f := by
  rintro (_|_)
  · rw [t.high]
    exact le_top
  · rw [t.low, r.low, ← Mor.range_seq, ← Fog.natural]
    exact Mor.range_seq_le ..

lemma natural (f : Tape M a b) :
    g.α.atMor r.iso t.iso (mealMap U q f) = v.map w U f := by
  have e : r.iso.inv ≫ₐ g.α.map (mealMap U q f) = v.map w U f ≫ₐ t.iso.inv :=
    r.optic.natural t.optic (g.down.natural (fun i => M.fire i (f.val i)))
      (g.square r.fits t.fits f)
      (r.good.square t.good _ (r.earns t f false) (r.earns t f true))
  rw [AF.atMor, ← Mor.seq_assoc, e]
  simp

end Ray

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
