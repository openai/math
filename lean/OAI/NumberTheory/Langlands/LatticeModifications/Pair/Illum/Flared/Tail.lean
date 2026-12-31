module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.TwinLights

/-! # Bridges for comparing two stamped wire readings -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
open scoped Ac

variable {C D M E E' : Ac.{0}} {w : C} {y : D}

/-- The two viewer squares agree after an arrow to a common wire object. -/
def Flared (p : AF C M) (q : AF D M) (seat : IsoA (p w) (q y)) (ext : AF E E')
    (read : AF M E') (v : AF C E) (u : AF D E)
    {T : E} (f : Mor (v w) T) (g : Mor (u y) T) : Prop :=
  ∃ a : AI (p.seq read) (v.seq ext), ∃ b : AI (q.seq read) (u.seq ext),
    (a.app w).hom ≫ₐ ext.map f =
      read.map seat.hom ≫ₐ (b.app y).hom ≫ₐ ext.map g

namespace Flared

variable {p : AF C M} {q : AF D M} {seat : IsoA (p w) (q y)} {ext : AF E E'}
  {read : AF M E'} {v : AF C E} {u : AF D E} {T : E}
  {f : Mor (v w) T} {g : Mor (u y) T}
  (h : Flared p q seat ext read v u f g)

include h

lemma push {T' : E} (i : Mor T T') : Flared p q seat ext read v u (f ≫ₐ i) (g ≫ₐ i) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b, by rw [AF.map_seq, AF.map_seq, ← Mor.seq_assoc, h]; simp⟩


lemma reads (δ : IsoA (v w) (u y)) (ef : f.IsIso)
    (eq : δ.inv ≫ₐ f = g) : TwinReads p q seat ext read v u δ := by
  obtain ⟨a,b,h⟩ := h
  rw [← eq, AF.map_seq, ← Mor.seq_assoc, ← Mor.seq_assoc] at h
  have e : (ext.map f).IsIso := ext.map_isIso ef
  have j := e.cancel_right.mp h
  refine ⟨a.symm,b.symm,?_⟩
  apply (a.app w).hom_isIso.cancel_left.mp
  change (a.app w).hom ≫ₐ (a.app w).inv ≫ₐ read.map _ =
    _ ≫ₐ ext.map δ.hom ≫ₐ (b.app y).inv
  rw [IsoA.hom_inv_seq, j, Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc (ext.map _),
    ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.aid_seq, IsoA.hom_inv, Mor.seq_aid]


lemma post {K K' : Ac.{0}} {H : AF E K} {H' : AF E' K'} {ext' : AF K K'}
    (e : AI (ext.seq H') (H.seq ext')) :
    Flared p q seat ext' (read.seq H') (v.seq H) (u.seq H) (H.map f) (H.map g) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨(a.post H').trans (e.pre v), (b.post H').trans (e.pre u), ?_⟩
  change (H'.map (a.app w).hom ≫ₐ (e.app _).hom) ≫ₐ (H.seq ext').map f =
    H'.map _ ≫ₐ (H'.map (b.app y).hom ≫ₐ (e.app _).hom) ≫ₐ (H.seq ext').map g
  rw [Mor.seq_assoc, Mor.seq_assoc (H'.map (b.app y).hom),
    ← e.natural, ← e.natural]
  change H'.map _ ≫ₐ H'.map (ext.map f) ≫ₐ _ =
    H'.map _ ≫ₐ H'.map _ ≫ₐ H'.map (ext.map g) ≫ₐ _
  rw [← Mor.seq_assoc, ← AF.map_seq, h]
  simp

end Flared
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

