module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds

import OAI.NumberTheory.Langlands.BipSeq

/-!
# Relaying tagged bundles along a based tensor map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith


open scoped Ac

namespace Relay

variable {R S T : Arith} {W : Ac} [Tensor W]

/-- Wire generic fiber. -/
abbrev f (F : TFun W R.B) := F.seq R.genT

variable (F : TFun W R.B)

/-- A bundle tagged on a wire. -/
abbrev Station (X : W) := Cable (f F X)

variable {X Y : W}

@[instance_reducible]
def idle (X : W) : Station F X := .on (F.bundle X)

@[instance_reducible]
def plus (a : Station F X) (b : Station F Y) : Station F (bip X Y) :=
  (a.plus b).via ((f F).bipIso X Y).symm

@[instance_reducible]
def tensor (a : Station F X) (b : Station F Y) : Station F (X ⊗ₒ Y) :=
  (a.tensor b).via ((f F).mul X Y)

variable {F} {G : TFun W S.B} {H : TFun W T.B}

@[instance_reducible]
def send (m : BasedTMap F G) (a : Station F X) : Station G X :=
  (a.map m.toAddMap).via (m.giso X)

theorem link_send (m : BasedTMap F G) {a b : Station F X} {i} (t : a.Link b i) :
    (send m a).Link (send m b) (m.g.iso i) :=
  (t.map m.toAddMap).via _

variable (m : BasedTMap F G)

theorem send_idle (X : W) : (send m (idle F X)).Link (idle G X) (m.giso X) := by
  refine ⟨Bundle.reframe_mapIso _ _ (S.obj.iso (m.iso.app X)), ?_⟩
  simp [RelA.Square, send, Cable.map, Cable.via, idle, Cable.on]
  erw [AF.relMap_refl, RelA.refl_seq, ← RelA.seq_asRel, IsoA.inv_hom, RelA.aid_asRel]
  rfl

/-- Compare two routes from a common start. -/
private theorem diamond {R : Arith} {X Y : R.G} {a : Cable X} {b c : Cable Y}
    {e i e' i'} (p : a.Fits b e i) (q : a.Fits c e' i') {j : IsoA b.B.gen c.B.gen}
    (he : e.hom = e'.hom) (hi : i.hom ≫ₐ j.hom = i'.hom) : b.Link c j :=
  (p.symm.trans q).atIso (by simp [← he]) (by simp [← hi])

private theorem paste {C : Ac} {A B D E F : C}
    {a : IsoA A B} {b : IsoA B D} {c : IsoA A E} {d : IsoA E F} {e : IsoA F D}
    (h : a.trans b = (c.trans d).trans e) :
    (c.symm.trans a).hom = (d.trans (e.trans b.symm)).hom := by
  have := congrArg (fun f => (c.symm.trans f).trans b.symm) h
  simpa [IsoA.trans_assoc] using congrArg IsoA.hom this

theorem send_plus (a : Station F X) (b : Station F Y) :
    (send m (plus F a b)).Link (plus G (send m a) (send m b)) (m.g.bipIso ..) := by
  -- common start = (a+b).map
  let v := m.toAddMap
  have p := (((a.plus b).fits_via ((f F).bipIso X Y).symm).map v).trans
    (((plus F a b).map v).fits_via (m.giso _))
  have q := (a.fits_map_plus b v).trans
    ((((a.map v).fits_via (m.giso _)).plus ((b.map v).fits_via (m.giso _))).trans
      (((send m a).plus (send m b)).fits_via ((f G).bipIso X Y).symm))
  refine diamond p q ?_ ?_
  · have h := m.gAI.app_bip X Y
    rw [AF.seq_bipIso _ m.g, m.gAI_app, m.gAI_app, m.gAI_app] at h
    exact paste h
  · simp [bip.iso]
    erw [Mor.aid_seq, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid]

theorem send_tensor (a : Station F X) (b : Station F Y) :
    (tensor G (send m a) (send m b)).Link (send m (tensor F a b)) (m.tg.mul ..) := by
  let v := m.toAddMap
  have p := (((a.map v).fits_via (m.giso _)).tensor ((b.map v).fits_via (m.giso _))).trans
      (((send m a).tensor (send m b)).fits_via ((f G).mul X Y))
  have q := (a.fits_map_tensor b m.toTMap).trans
    ((((a.tensor b).fits_via ((f F).mul X Y)).map v).trans
      (((tensor F a b).map v).fits_via (m.giso _)))
  refine diamond p q ?_ ?_
  · have h := m.gTI.mul X Y
    rw [m.gTI_toAI, m.gAI_app, m.gAI_app, m.gAI_app] at h
    simpa [TFun.seq, STFun.seq] using! h.symm
  · simp [IsoA.tensor]
    erw [Mor.aid_seq, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid]

theorem tweak {R : Arith} {X : R.G} (B : R.Bundle)
    {i : IsoA (R.η B.obj) B.gen} (h : i = B.iso) {r s : RelA X B.gen} (e : r = s) :
    (⟨{ B with iso := i }, r⟩ : Cable X) = ⟨B, s⟩ := by rw [h, e]

open RelA

theorem send_id (a : Station F X) : send (BasedTMap.id F) a = a := by
  refine tweak a.B (Map.id_bundle_iso _) ?_
  change (((BasedTMap.id F).giso X).inv.asRel ≫ᵣ (AF.id _).relMap a.tag) = a.tag
  simp

theorem send_seq (n : BasedTMap G H) (a : Station F X) :
    send (m.seq n) a = send n (send m a) := by
  let b := send n (send m a)
  refine tweak b.B (AddMap.seq_bundle_iso m.toAddMap n.toAddMap _) ?_
  change ((m.seq n).giso X).inv.asRel ≫ᵣ (m.g.seq n.g).relMap a.tag =
      (n.giso X).inv.asRel ≫ᵣ n.g.relMap ((m.giso X).inv.asRel ≫ᵣ m.g.relMap a.tag)
  simp only [n.exactG.relMap_seq, AF.relMap_asRel, m.exactG.seq_relMap]
  simp [seq_asRel]

theorem send_iso {n : BasedTMap F G} (i : m.Iso n) (a : Station F X) :
    (send m a).Link (send n a) (i.g.app a.B.gen) := by
  have sq : (a.map m.toAddMap).Fits (a.map n.toAddMap) (i.g.app _) (i.g.app _) := by
    refine ⟨?_, .natural i.g.toAI _⟩
    rw [show i.g.app a.B.gen = (m.bundle a.B).mapIso (n.bundle a.B) (i.c.app _) from
      IsoA.ext (i.square.bundle_map _).symm]
    exact Bundle.reframe_mapIso ..
  refine diamond ((a.map m.toAddMap).fits_via (m.giso _))
    (sq.trans ((a.map n.toAddMap).fits_via (n.giso _))) (i.gfits X).symm ?_
  simp

section neutral

variable [R.NeutralTensor] {A B : R.N}

theorem neutral_bip (A B : R.N) :
    (f R.nInclT).bipIso A B = IsoA.refl _ := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [AF.bipIso_hom_fst, IsoA.refl_hom, Mor.aid_seq]
    exact (R.ofN A).map_fst (R.ofN B)
  · rw [AF.bipIso_hom_snd, IsoA.refl_hom, Mor.aid_seq]
    exact (R.ofN A).map_snd (R.ofN B)

theorem neutral_mul (A B : R.N) :
    (f R.nInclT).mul A B = IsoA.refl _ := by
  apply IsoA.ext
  change aid _ ≫ₐ R.gen.map (aid (R.nIncl (A ⊗ₒ B))) = aid _
  rw [Mor.aid_seq, AF.map_aid]

variable (a : Station R.nInclT A) (b : Station R.nInclT B)

theorem outside_plus : (a.plus b).Link (plus R.nInclT a b) (.refl _) :=
  ((a.plus b).fits_via ((f R.nInclT).bipIso A B).symm).atIso
    (by rw [neutral_bip]; rfl) rfl

theorem outside_tensor : (a.tensor b).Link (tensor R.nInclT a b) (.refl _) :=
  ((a.tensor b).fits_via ((f R.nInclT).mul A B)).atIso
    (by rw [neutral_mul]) rfl

end neutral

theorem link_plus {a b : Station F X} {c d : Station F Y} {i j}
    (h : a.Link b i) (k : c.Link d j) :
    (plus F a c).Link (plus F b d) (bip.iso i j) :=
  (h.plus k).via _

theorem link_tensor {a b : Station F X} {c d : Station F Y} {i j}
    (h : a.Link b i) (k : c.Link d j) :
    (tensor F a c).Link (tensor F b d) (i.tensor j) :=
  (h.tensor k).via _

end Relay

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
