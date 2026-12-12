module

public import OAI.NumberTheory.Transcendence.Geo.Katz.CellJet
public import OAI.NumberTheory.Transcendence.Geo.Topos.SubcomplexDiagram
import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSRoof

/-!
# Filtered jet complexes

The Katz connection carries a class in the range of the inclusion of
Hodge step `p` into the range of step `p - 1`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Geo.Katz

open CategoryTheory

variable {J : Type} [SmallCategory J]

namespace FilteredJet

open CDGACoeffs JetData MumfordTate.H.IVHS

variable {S : Sites J} {A B : CDGACoeffs S} {D : JetData A B} (g : D.Good) (p : ℤ)

/-- Filtered jet complex. -/
def truncation : g.cx.Subcomplex where
  obj j := Roof.filtr (g j) p
  mapsTo {_ _} e x {_ _} h :=
    ⟨CxSh.cut.mapsTo (A.cx.map e) p x h.1,
      CxSh.cut.mapsTo (B.cx.map e) (p-1) x h.2⟩

lemma mapsTo_firstProjection : g.p.MapsTo (truncation g p) (B.cx.cut p) :=
  fun j x => Roof.Point.mapsTo (g j x) p

lemma mapsTo_secondProjection : g.q.MapsTo (truncation g p) (B.cx.cut (p-1)) :=
  fun _ _ {_ _} h => h.2

lemma qiso_firstProjection (r : D.Regular) :
    (g.p.restrict (mapsTo_firstProjection g p)).Qiso :=
  fun j => Roof.qiso (g j) p (r j)

public lemma mapsTo_connection (r : D.Regular) (W : Cell J) (i : ℤ) :
    Set.MapsTo (D.conn W i)
      (Set.range ((B.cx.cut p).ι.hcell W i))
      (Set.range ((B.cx.cut (p-1)).ι.hcell W i)) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := ((qiso_firstProjection r.good p r).bijective_hcell W i).surjective x
  rw [Coeffs.Hom.hcell_square (Coeffs.Hom.ι_restrict ..), conn_p r]
  exact ⟨_, Coeffs.Hom.hcell_square (Coeffs.Hom.ι_restrict _ (mapsTo_secondProjection r.good p)) W i y⟩

end FilteredJet

end OAI.NumberTheory.Transcendence.Geo.Katz
