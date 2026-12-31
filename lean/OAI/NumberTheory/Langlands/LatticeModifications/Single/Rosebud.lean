module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.RosebudData
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Draw
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.CameraClosure

/-!
# Composition and reversal of enhancement

Gel comparisons whisker. Read at the pointing; transport the
frames accordingly. Thus build Draw squares explaining the
selected wire isomorphisms for composites.

For reversal, follow `Pair.Matinee` for the inverse pointing;
keep track of which counit is used, so we can gel with it.
-/

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open scoped Ac

namespace Rosebud

variable {A B C D : DGCat.{0}} [Stable A] [Stable B] [Stable C] [Stable D]
  {x : A.triCat.ac} {y : B.triCat.ac} {z : C.triCat.ac}
  {f : Gear A B} {g : Gear B C} {h : Gear A C}

/-- Transport along a composite pointing. -/
abbrev root (p : IsoA (f.ac x) y) (q : IsoA (g.ac y) z) :
    IsoA ((f.seq g).ac x) z :=
  IsoA.trans (g.ac.iso p) q

abbrev face {E : Ac} {a : E}
    (p : IsoA (f.ac x) y) (R : AF B.triCat.ac E) (i : IsoA (R y) a) :=
  (R.iso p).trans i

theorem face_face {E : Ac} {a : E}
    (p : IsoA (f.ac x) y) (q : IsoA (g.ac y) z)
    (R : AF C.triCat.ac E) (i : IsoA (R z) a) :
    face p (g.ac.seq R) (face q R i) =
    face (f := f.seq g) (root p q) R i := by
  apply IsoA.ext
  change R.map _ ≫ₐ R.map _ ≫ₐ _ = R.map (_ ≫ₐ _) ≫ₐ _
  erw [R.map_seq, Mor.seq_assoc]
  rfl

variable {p : IsoA (f.ac x) y} {q : IsoA (g.ac y) z}
  {r : IsoA (h.ac x) z} {v : (f.seq g).h ≅ h.h}

/-- Composite pointing compatibility for a change of gears. -/
def aligns (p : IsoA (f.ac x) y) (q : IsoA (g.ac y) z)
    (v : (f.seq g).h ≅ h.h) (r : IsoA (h.ac x) z) : Prop :=
  ((aiso v).app x).hom ≫ₐ r.hom = (root p q).hom

theorem sounds {a : Mor x x} {b : Mor y y} {c : Mor z z}
    (s : Matinee.Sends ⟨_, p⟩ a b)
    (t : Matinee.Sends ⟨_, q⟩ b c)
    (e : aligns p q v r) :
    Matinee.Sends ⟨_, r⟩ a c := by
  apply ((aiso v).app x).hom_isIso.cancel_left.mp
  change _ ≫ₐ h.ac.map a ≫ₐ r.hom = _ ≫ₐ r.hom ≫ₐ _
  erw [← Mor.seq_assoc, ← (aiso v).natural,
    ← Mor.seq_assoc _ _ c, Mor.seq_assoc, e]
  exact s.seq t

variable {E : Ac.{0}} {L : AF D.triCat.ac E} {a b c : E}
  {U : Gear A D} {V : Gear B D} {W : Gear C D}
  {i : IsoA (L (U.ac x)) a} {j : IsoA (L (V.ac y)) b} {k : IsoA (L (W.ac z)) c}
  {δ : IsoA a b} {ε : IsoA b c}

/-- Precompose a draw; allow even changing the outgoing gear by a gel. -/
theorem pre (gel : (f.seq g).Gel h v) (e : aligns p q v r)
    (d : Gear.Draw V (g.seq W) L j (face q (W.ac.seq L) k) ε) :
    Gear.Draw (f.seq V) (h.seq W) L
      (face p (V.ac.seq L) j) (face r (W.ac.seq L) k) ε := by
  rw [← IsoA.trans_refl ε]
  refine (d.pre f p).trans ?_
  change Gear.Draw (f.seq (g.seq W)) (h.seq W) L (x := x)
    (face p (g.ac.seq (W.ac.seq L)) (face q (W.ac.seq L) k)) _ _
  rw [face_face]
  refine ⟨_, (Gear.slideLeft f g W).mp (gel.post W), ?_⟩
  change (W.ac.seq L).map (((aiso v).app _).hom) ≫ₐ (W.ac.seq L).map r.hom ≫ₐ k.hom = _ ≫ₐ aid _
  erw [Mor.seq_aid, ← Mor.seq_assoc, ← AF.map_seq, e]
  rfl

theorem seq (gel : (f.seq g).Gel h v) (e : aligns p q v r)
    (d : Gear.Draw U (f.seq V) L i (face p (V.ac.seq L) j) δ)
    (d' : Gear.Draw V (g.seq W) L j (face q (W.ac.seq L) k) ε) :
    Gear.Draw U (h.seq W) L i (face r (W.ac.seq L) k) (δ.trans ε) :=
  d.trans (pre gel e d')

open Gear (zeroKm)

theorem unit : Gear.Draw ((zeroKm A).seq U) U L (x := x)
    (face (f := zeroKm A) (x := x) (.refl x) (U.ac.seq L) i) i (.refl _) := by
  refine ⟨_, Gear.Gels.frozen (f := (zeroKm A).seq U) (g := U) U.enh.comp_eta rfl, ?_⟩
  change L.map (aid _) ≫ₐ _ = ((U.ac.seq L).map (aid _) ≫ₐ _) ≫ₐ aid _
  erw [Mor.seq_aid, AF.map_aid, AF.map_aid]
  rfl

theorem turn {g : Gear B A} {q : IsoA (g.ac y) x}
    {v : (g.seq f).h ≅ (zeroKm B).h}
    (gel : (g.seq f).Gel (zeroKm B) v)
    (e : aligns q p (h := zeroKm B) v (.refl y))
    (d : Gear.Draw U (f.seq V) L i (face p (V.ac.seq L) j) δ) :
    Gear.Draw V (g.seq U) L j (face q (U.ac.seq L) i) δ.symm := by
  rw [← IsoA.trans_refl δ]
  exact ((pre gel e d).trans unit).symm

theorem regear (p : IsoA (f.ac x) y) (q : IsoA (g.ac y) z)
    (v : (f.seq g).h ≅ h.h) :
    ∃ r, aligns p q v r :=
  ⟨((aiso v).app x).symm.trans (root p q), IsoA.hom_inv_seq ..⟩

open Gear (ofMap)

/-- Reverse the pointing using a specified iso in the counit slot
(we'll choose one which lifts; no triangle identities needed). -/
theorem reverse {g : Gear B A} (p : IsoA (f.ac x) y)
    (u : AI (f.ac.seq g.ac) (AF.id _))
    (v : (g.seq f).h ≅ (zeroKm B).h) :
    ∃ q, aligns q p (h := zeroKm B) v (.refl y) ∧
      (Matinee.mk g.ac q).Returns ⟨_,p⟩ := by
  let i : AI (g.ac.seq f.ac) (AF.id _) := aiso v
  -- As in Matinee.turn
  have ff := ((AF.Faithful.id _).of_iso u.symm).of_seq
  have full := ((AF.Full.id _).of_iso u.symm).of_seq
    (((AF.Faithful.id _).of_iso i.symm).of_seq)
  let q := full.preimageIso ff ((i.app y).trans p.symm)
  have h : (root q p).hom = (i.app y).hom := by
    change (f.ac.iso (full.preimageIso ff _)).hom ≫ₐ p.hom = _
    erw [full.iso_preimageIso, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc,
      IsoA.inv_hom, Mor.seq_aid]
  exact ⟨q, (Mor.seq_aid _).trans h.symm, ff, i, h⟩

omit [Stable A] [Stable B] in
theorem roundtrip {f : A ⟶ B} {g : B ⟶ A} (e : f ≫ g = 𝟙 _) :
    ∃ v, ((ofMap f).seq (ofMap g)).Gel (zeroKm A) v := by
  apply Gear.Gels.code.mp
  have t := (Gear.Gels.hId A).code
  rw [Gear.seq_code, Gear.ofMap_code, Gear.ofMap_code, e, ← t, Gear.ofMap_code]

end Rosebud

public section

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}

variable {e : Spool f U} {c : Seal.Mode} {F G H : Face}
  {m n o : f.records I} {u v w : Qty → Prop}

variable {x : Bare e F m c u} {y : Bare e G n c v} {z : Bare e H o c w}
  {g : x.O.venue.C ⟶ y.O.venue.C} {h : y.O.venue.C ⟶ z.O.venue.C}
  {p : Flecks x y} {q : Flecks y z}

theorem Enhanced.seq (a : Enhanced x y g p) (b : Enhanced y z h q) :
    Enhanced x z (g ≫ h)
      (fun i k τ => ∃ j δ ε, p i j δ ∧ q j k ε ∧ τ = δ.trans ε) := by
  obtain ⟨r,s,d⟩ := a
  obtain ⟨r',s',d'⟩ := b
  have gel := (Gear.Gels.hComp g h).symm
  obtain ⟨r'',eq⟩ := Rosebud.regear (h := Gear.ofMap (g ≫ h)) r r' (g.hComp h).symm
  refine ⟨r'', fun l => Rosebud.sounds (s l) (s' l) eq, ?_⟩
  rintro i k _ ⟨j,δ,ε,keep,keep',rfl⟩
  exact Rosebud.seq gel eq (d keep) (d' keep')

theorem Enhanced.turn [IsIso g] (a : Enhanced x y g p) :
    Enhanced y x (inv g) (fun k i δ => p i k δ.symm) := by
  obtain ⟨r,s,d⟩ := a
  obtain ⟨η,_⟩ := Rosebud.roundtrip (IsIso.hom_inv_id g)
  obtain ⟨ε,gel⟩ := Rosebud.roundtrip (IsIso.inv_hom_id g)
  obtain ⟨t,eq,ret⟩ := Rosebud.reverse (g := Gear.ofMap (inv g)) r (aiso η) ε
  refine ⟨t, fun l => (s l).back ret, ?_⟩
  intro k i δ keep
  exact Rosebud.turn gel eq (d keep)

end
end OAI.NumberTheory.Langlands.LatticeModifications.Single
