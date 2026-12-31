module

public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.PackOn.TandemPack

import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Ancilla: placing factors of larger batteries

A placement maps each chart to a chart, identifying
the target battery with the source battery together with an ancilla.
Compatibility: for nested charts, placements of the smaller battery
agree up to isomorphism on the remaining factors, after passing
to a common larger target chart. No compatibility with moves required.

We pull back an amplifier in that situation,
by padding (inserting the ancilla) via cylinder.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad

open scoped Ac

variable {N : Ac} [Tensor N]

/-- Placement of A as a factor of B. -/
structure Factor (A B : N) where
  anc : N
  iso : IsoA (anc ⊗ₒ A) B

namespace Factor

variable {A B X : N} (d : Factor A B) (P : WireSys N)

def frame (X : N) : IsoA (d.anc ⊗ₒ A ⊗ₒ X) (B ⊗ₒ X) :=
  (tAssoc ..).symm.trans ((tRight X).iso d.iso)

theorem frame_hom (X) :
    (d.frame X).hom = (tAssoc ..).inv ≫ₐ d.iso.hom ▷ₐ X := rfl

theorem frame_inv (X) :
    (d.frame X).inv = d.iso.inv ▷ₐ X ≫ₐ (tAssoc ..).hom := rfl

def pad (p : P.pred (A ⊗ₒ X)) : P.pred (B ⊗ₒ X) :=
  P.map (d.frame X).hom (P.ten.lcyl d.anc p)

theorem mass (h : P.mass A = 1) (k : P.mass B = 1) : P.mass d.anc = 1 := by
  have e := (P.mass_iso d.iso).trans k
  rwa [P.mass_tensor, h, mul_one] at e

-- Adapted from PackOn.Install (which works at battery joins).
def padEmb (h : P.mass A = 1) (k : P.mass B = 1) :
    (P.spectate A h).Emb (P.spectate B k) where
  app p := d.pad P p
  app_top := by
    intro X
    change d.pad P ⊤ = _
    rw [pad, TensorPP.lcyl_top, P.toPP.map_hom_top]
  app_bot := by
    intro X
    change d.pad P ⊥ = _
    rw [pad, TensorPP.lcyl_bot, P.toPP.map_bot]
  app_inf p q := by
    change d.pad P (_ ⊓ _) = _
    rw [pad, TensorPP.lcyl_inf]
    exact (P.toPP.iso _).map_inf ..
  app_sup p q := by
    change d.pad P (_ ⊔ _) = _
    rw [pad, TensorPP.lcyl_sup]
    exact P.toPP.map_sup ..
  app_map f p := by
    change d.pad P (P.map (_ ◁ₐ f) p) = P.map (_ ◁ₐ f) (d.pad P p)
    rw [pad, pad, TensorPP.lcyl_map, ← P.toPP.map_seq, ← P.toPP.map_seq]
    congr 1
    simp only [frame_hom]
    strings
  app_pre f p := by
    change d.pad P (P.pre (_ ◁ₐ f) p) = P.pre (_ ◁ₐ f) (d.pad P p)
    rw [pad, pad, TensorPP.lcyl_pre, P.toPP.map_hom, P.toPP.map_hom,
      ← P.toPP.pre_seq, ← P.toPP.pre_seq]
    congr 1
    simp only [frame_inv]
    strings
  rk_app p := by
    change rk (d.pad P p) = _
    rw [pad, P.rk_map_hom, P.rk_lcyl, d.mass P h k, one_mul]
  app_cyl Y X p := by
    change d.pad P (P.ten.cyl12 Y p) = P.ten.cyl12 Y (d.pad P p)
    simp only [TensorPP.cyl12, pad]
    rw [TensorPP.lcyl_map, TensorPP.lcyl_cyl_eq, TensorPP.cyl12, TensorPP.cyl_map]
    simp only [← P.toPP.map_seq]
    congr 1
    simp only [frame_hom]
    strings

theorem pad_lcyl (p : P.pred X) :
    d.pad P (P.ten.lcyl _ p) = P.ten.lcyl _ p := by
  rw [pad, ← TensorPP.assoc_lcyl, ← P.toPP.map_seq]
  refine Eq.trans ?_ (P.ten.lcyl_iso d.iso p)
  congr 1
  rw [frame_hom]
  strings

/-- Composite placement: place A in B then B in C. -/
def seq {C : N} (e : Factor B C) : Factor A C where
  anc := e.anc ⊗ₒ d.anc
  iso := (tAssoc ..).trans (((IsoA.refl _).tensor d.iso).trans e.iso)

/-- The placements agree up to isomorphism of ancillas. -/
def Agree (e : Factor A B) : Prop :=
  ∃ i : IsoA d.anc e.anc, d.iso.hom = i.hom ▷ₐ _ ≫ₐ e.iso.hom

theorem Agree.trans {d e f : Factor A B} (h : d.Agree e) (h' : e.Agree f) :
    d.Agree f := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  refine ⟨i.trans j, ?_⟩
  rw [hi, hj]
  strings

theorem Agree.symm {d e : Factor A B} (h : d.Agree e) : e.Agree d := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i.symm, ?_⟩
  rw [hi]
  exact (((tRight A).iso i).inv_hom_seq _).symm

theorem Agree.seq {C : N} {d e : Factor A B} (h : d.Agree e) (f : Factor B C) :
    (d.seq f).Agree (e.seq f) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨(IsoA.refl _).tensor i, ?_⟩
  change (tAssoc ..).hom ≫ₐ f.anc ◁ₐ d.iso.hom ≫ₐ f.iso.hom = _
  rw [hi]
  dsimp only [Factor.seq]
  strings

theorem agree_of_common {d e : Factor A B}
    (r : IsoA X d.anc) (s : IsoA X e.anc)
    (h : r.hom ▷ₐ A ≫ₐ d.iso.hom = s.hom ▷ₐ A ≫ₐ e.iso.hom) :
    d.Agree e := by
  refine ⟨r.symm.trans s, ?_⟩
  trans r.inv ▷ₐ A ≫ₐ r.hom ▷ₐ A ≫ₐ d.iso.hom
  · exact (((tRight A).iso r).inv_hom_seq _).symm
  rw [h]
  strings

theorem seq_pad {C : N} (e : Factor B C) (p : P.pred (A ⊗ₒ X)) :
    (d.seq e).pad P p = e.pad P (d.pad P p) := by
  simp only [pad, TensorPP.lcyl_map, ← TensorPP.assoc_lcyl,
    ← P.toPP.map_seq, frame_hom]
  dsimp only [seq]
  congr 1
  strings

theorem Agree.pad {d e : Factor A B} (h : d.Agree e) (p : P.pred (A ⊗ₒ X)) :
    d.pad P p = e.pad P p := by
  obtain ⟨i, hi⟩ := h
  simp only [Factor.pad, frame_hom]
  rw [hi, ← P.ten.lcyl_iso i, ← P.toPP.map_seq]
  congr 1
  strings

end Factor

open PackOn

variable {S T : Store} {B : ChartBook S} {C : ChartBook T}

/-- Inclusion of a subchart battery as a factor. -/
def sub (K : PackOn B N) {i j k} (h : B.Split i j k) : Factor (K.bat j) (K.bat k) :=
  ⟨K.bat i, K.join h⟩

theorem pad_sub (K : PackOn B N) {i j k} (h : B.Split i j k)
    (P : WireSys N) {X} (p : P.pred (K.bat j ⊗ₒ X)) :
    (sub K h).pad P p = K.install P h p := rfl

theorem agree_empty {K : PackOn B N} {i} {X} (d : Factor X (K.bat i)) :
    d.Agree (d.seq (sub K (B.split_left i))) := by
  refine ⟨(tLUnit _).symm.trans (K.unit.tensor (.refl _)), ?_⟩
  symm
  trans d.iso.hom ≫ₐ (tLUnit _).inv ≫ₐ
    K.unit.hom ▷ₐ _ ≫ₐ (K.join (B.split_left i)).hom
  · dsimp only [Factor.seq, sub]
    strings
  rw [K.join_unit_left]
  strings

/-- A placement along nested charts agrees with the direct placement. -/
theorem agree_sub {K : PackOn B N} {i j k a b c} {X} (d : Factor X (K.bat i))
    (h : B.Split a i j) (h' : B.Split b j k) (h'' : B.Split c i k) :
    ((d.seq (sub K h)).seq (sub K h')).Agree (d.seq (sub K h'')) := by
  have e : B.Split b a c := by
    obtain ⟨x, y⟩ := h.symm.split_assoc h'.symm
    have he := h''.eq_diff.trans y.symm.eq_diff.symm
    unfold ChartBook.Split
    rw [he]
    exact x.symm
  refine ⟨(tAssoc ..).symm.trans ((K.join e).tensor (.refl _)), ?_⟩
  dsimp only [Factor.seq, sub]
  trans (tAssoc ..).hom ≫ₐ
    K.bat b ◁ₐ (tAssoc ..).hom ≫ₐ K.bat b ◁ₐ K.bat a ◁ₐ d.iso.hom ≫ₐ
    (tAssoc ..).inv ≫ₐ
    ((K.join e).hom ▷ₐ _ ≫ₐ (K.join h'').hom)
  · rw [K.join_assoc e h'' h h']
    strings
  · strings

/-- Placement as factors, with compatibility on subcharts:
on some common larger target chart, both placements of the subchart battery agree. -/
structure Placement (K : PackOn B N) (J : PackOn C N) where
  chart : B.Chart → C.Chart
  factor : ∀ i, Factor (K.bat i) (J.bat (chart i))
  compat {i j k} (h : B.Split i j k) :
    ∃ a b c, ∃ l : C.Split a (chart j) c, ∃ r : C.Split b (chart k) c,
      ((factor j).seq (sub J l)).Agree (((sub K h).seq (factor k)).seq (sub J r))

/-- A more structured placement, preserving splits.
Placement of both parts agrees with placement of the whole battery,
up to isomorphism on the combined ancillas. -/
structure SplitPlacement (K : PackOn B N) (J : PackOn C N) where
  chart : B.Chart → C.Chart
  factor : ∀ i, Factor (K.bat i) (J.bat (chart i))
  split {i j k} : B.Split i j k → C.Split (chart i) (chart j) (chart k)
  join {i j k} (h : B.Split i j k) :
    ∃ e : IsoA ((factor i).anc ⊗ₒ (factor j).anc) (factor k).anc,
      (factor i).iso.hom ⊗ₐ (factor j).iso.hom ≫ₐ (J.join (split h)).hom =
        ((loft ..).hom ≫ₐ e.hom ⊗ₐ (K.join h).hom) ≫ₐ (factor k).iso.hom

namespace SplitPlacement

variable {K : PackOn B N} {J : PackOn C N} (d : SplitPlacement K J)

theorem agree {i j k} (h : B.Split i j k) :
    ((d.factor j).seq (sub J (d.split h))).Agree ((sub K h).seq (d.factor k)) := by
  obtain ⟨e, he⟩ := d.join h
  let L : IsoA (((d.factor i).anc ⊗ₒ K.bat i) ⊗ₒ (d.factor j).anc)
      ((d.factor k).anc ⊗ₒ K.bat i) :=
    (tAssoc ..).trans (((IsoA.refl _).tensor (tBraid ..)).trans
      ((tAssoc ..).symm.trans (e.tensor (.refl _))))
  let R := (d.factor i).iso.tensor (.refl (d.factor j).anc)
  apply Factor.agree_of_common R L
  dsimp only [Factor.seq, sub, R, L]
  trans (tAssoc _ (d.factor j).anc (K.bat j)).hom ≫ₐ
    (d.factor i).iso.hom ⊗ₐ (d.factor j).iso.hom ≫ₐ (J.join (d.split h)).hom
  · strings
  rw [he]
  unfold loft
  strings

def placement : Placement K J where
  chart := d.chart
  factor := d.factor
  compat h := ⟨_, _, _, d.split h, C.split_left _, (d.agree h).trans (agree_empty _)⟩

end SplitPlacement

namespace Placement

variable {K : PackOn B N} {J : PackOn C N} (d : Placement K J)
  {P Q : WireSys N} (A : P.Amplifier J Q)

/-- Placements carrying a region into a region. -/
def Into (r : S.Region) (t : T.Region) : Prop :=
  ∀ i, B.loc i ≤ r → C.loc (d.chart i) ≤ t

theorem close_pad_install {i j k} (h : B.Split i j k) {X} (p : P.pred (K.bat j ⊗ₒ X)) :
    A.close (d.chart k) ((d.factor k).pad P (K.install P h p)) =
      A.close (d.chart j) ((d.factor j).pad P p) := by
  obtain ⟨a, b, c, l, r, e⟩ := d.compat h
  have eq := congrArg (A.close c) (e.pad P p)
  simp only [Factor.seq_pad, pad_sub, A.close_install] at eq
  exact eq.symm

/-- Pull back amplification along the placements. -/
def back (h : K.Small P.mass) : P.Amplifier K Q where
  small := h
  base := A.base
  hide i :=
    (A.hide (d.chart i)).comp ((d.factor i).padEmb P (h i) (A.small _))
  hide_install g _ p := d.close_pad_install A g p
  hide_lcyl i X p := by
    change A.close (d.chart i) ((d.factor i).pad P (P.ten.lcyl _ p)) = A.base p
    rw [Factor.pad_lcyl, A.close_lcyl]

/-- Compatibility holds on any sufficiently large display. -/
theorem compat_large {i j k} (h : B.Split i j k) :
    ∃ r, T.Tiny r ∧ C.loc (d.chart j) ≤ r ∧ C.loc (d.chart k) ≤ r ∧
      ∀ {a b c} (_hc : r ≤ C.loc c)
        (l : C.Split a (d.chart j) c) (r' : C.Split b (d.chart k) c),
        ((d.factor j).seq (sub J l)).Agree (((sub K h).seq (d.factor k)).seq (sub J r')) := by
  obtain ⟨_, _, k, l, r, f⟩ := d.compat h
  refine ⟨_, C.tiny k, l.right_le, r.right_le, fun hc l' r' => ?_⟩
  obtain ⟨_, t⟩ := C.exists_prefix hc
  exact (agree_sub _ l t l').symm.trans ((f.seq _).trans (agree_sub _ r t r'))

end Placement

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad
