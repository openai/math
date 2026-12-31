module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Blink

/-!
# # Arrows tracking a reed morphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory

namespace Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S} {r s t : Reed S}
  {p : Scan A.D r} {q : Scan A.D s} {c : A.Call}
  {X : A.Cell r.layer} {Y : A.Cell s.layer} {Z : A.Cell t.layer} {U V : A.Rig}

/-- Further activation still turns. -/
lemma Turns.next {a : X.Arrow U.cell} (ha : Turns p a) (b : U.Arrow V) :
    Turns p (a.trans b.cell) :=
  Reed.Map.Reads.trans (f := b.map.layer.reed)
    (p := V.r.scan) (q := U.r.scan) (v := p) b.reads ha

namespace Cell.Arrow

/-- The arrow tracks the given reed morphism on special fibres. -/
def Tracks (a : X.Arrow Y) (f : s.Map r) : Prop :=
  a.layer.sp ≫ r.openDry = s.openDry ≫ f.f

namespace Tracks

variable {f : s.Map r} {g : t.Map s} {a : X.Arrow Y} {b : Y.Arrow Z}

lemma of_refl {X' : A.Cell r.layer} {d : X.Arrow X'} (h : d.layer = .refl _) :
    d.Tracks (.refl _) := by
  rw [Tracks, h]; rfl

lemma refl (X : A.Cell r.layer) : (Cell.Arrow.refl X).Tracks (.refl _) :=
  of_refl rfl

lemma trans (ha : a.Tracks f) (hb : b.Tracks g) :
    (a.trans b).Tracks (g.trans f) := by
  change (b.layer.sp ≫ a.layer.sp) ≫ _ = _ ≫ (g.f ≫ f.f)
  rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc]

lemma turns (ha : a.Tracks f) (hf : f.Reads q p)
    {d : Y.Arrow U.cell} (hd : Turns q d) : Turns p (a.trans d) := by
  intro B _ x j
  change (a.layer.sp ≫ r.openDry).app (d.layer.sp.app _) = _
  rw [ha, Space.comp_app, ← hf]
  exact congrArg _ (hd x j)

lemma view [PlateauAPI R] [BlinkLaw R] [ScanAPI R] (body : A.Body)
    (v : s.Valid) (h : c.Available) (ha : a.Tracks f) (hf : f.Reads q p) (w) :
    Y.view q c (a.transplant.fee w) = X.view p c w := by
  obtain ⟨U,d,hd⟩ := body.activate q Y v
  rw [← hd.view h, ← (ha.turns hf hd).view h, transplant_trans]
  rfl


private lemma layers_eq [ScanAPI R] {l m : s.layer.Map r.layer} (v : r.layer.Valid)
    (e : l.e = m.e) (g : l.sp ≫ r.openDry = m.sp ≫ r.openDry) : l = m := by
  apply Layer.Map.ext_of_sp v e
  have u {x y : s.layer.reed.Map r.layer.reed} (h : x.f = y.f) : x = y := by
    cases x; cases y; cases h; rfl
  exact u ((cancel_mono r.openDry).mp g)

lemma unique [ScanAPI R] (body : A.Body)
    {a' : X.Arrow Y} (ha : a.Tracks f) (ha' : a'.Tracks f) : a = a' :=
  body.uniq (layers_eq X.holds.valid (a.unit.trans a'.unit.symm) (Eq.trans ha (Eq.symm ha')))

lemma eq_refl [ScanAPI R] {X' : A.Cell r.layer} {d : X.Arrow X'}
    (h : d.Tracks (.refl _)) : d.layer = .refl _ :=
  layers_eq X.holds.valid d.unit h

end Tracks
end Cell.Arrow

lemma Body.advance [ScanAPI R] (body : A.Body) (X : A.Cell r.layer)
    (f : s.Map r) (v : s.Valid) :
    ∃ (Y : A.Cell s.layer) (a : X.Arrow Y), a.Tracks f ∧
      ∀ ⦃w⦄, w ∈ X.farm.special.gd.positive →
        EPicR.pull a.transplant.map w ∈ Y.farm.special.gd.positive := by
  let g := (Reed.Map.down s).trans f
  obtain ⟨Y,a,l,p⟩ := body.shift (g.total 1) X rfl (ScanAPI.layer v)
  exact ⟨Y,a,by rw [Cell.Arrow.Tracks, l]; exact g.sp 1,p⟩
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
