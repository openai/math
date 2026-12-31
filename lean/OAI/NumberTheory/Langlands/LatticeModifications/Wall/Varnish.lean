module

import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode.Hue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ToneLine

/-!
# Rattle roll: the price pigments and their lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {B : Ordnance r.dst} {m n : ℕ} {F : R.Alg}

namespace Roll

variable {M : Model (Layer.plain S 1) A.T}
  (p : r.Roll A M B m n)

include p in
lemma one : (1:ℕ∞) ≤ m := by exact_mod_cast p.one_le
include p in
lemma one' : (1:ℕ∞) ≤ n := by exact_mod_cast p.npos

def label := p.gate ≫ p.spool.special.base
def label' := p.arch.sp ≫ (B.trivial _).special.base
def chip := p.label ≫ S.forget p.one
def chip' := p.label' ≫ r.dst.forget p.one'

def bass : GD.Map p.foyer (S.gd 1) p.chip := p.left.trans (S.forgetMap _)
def bass' : GD.Map p.foyer (r.dst.gd 1) p.chip' := p.right.trans (r.dst.forgetMap _)

structure Echoes : Prop where
  joins {F : R.Alg} (x : p.port F) : ∃ b b',
    (S.forget le_top).app b = p.label.app x ∧
    (r.dst.forget le_top).app b' = p.label'.app x ∧ r.Joins 0 b b'
  rivets {F : R.Alg} (z : p.foyer.arr F) : r.Rivets
    (Actor.lower (min_le_left _ _ : min (m:ℕ∞) n ≤ m) (p.left.arr.app z).actor)
    (Actor.lower (min_le_right _ _) (p.right.arr.app z).actor)

variable (z : r.Hot) (d : z.a.Mode)

def oil : p.foyer.Char :=
  (S.toneChar z.i (.inl (d.leg z.h)) d.e d.high).pull p.bass

def oil' : p.foyer.Char :=
  (r.dst.toneChar z.i (.inl ((r.tip z.i).leg (d.leg z.h))) d.e d.high).pull p.bass'

def sheen (a : p.foyer.arr F) : Fˣ :=
  let i := ((p.oil z d).unit a).unit
  let j := ((p.oil' z d).unit a).unit
  d.src i j / d.dst i j

def chipSquare (x : p.port F) :=
  (r.square z.h (p.chip.app x) (p.chip'.app x)).map (R.res₁ F)

def pigment (x : p.port F) : F := d.bead (p.chipSquare z x) 0 0

/-- The stamp `e` (over the special port) bears pigment:
a nowhere vanishing frame sent to the special bead, and
transforming by the ratio of tones. -/
def Varnish (e : EStamp p.foyer) : Prop :=
  e.Color (p.pigment z d) (p.sheen z d)

lemma pigment_dab (x : p.port F) :
    p.pigment z .dab x = r.acrylic z.h (p.chip.app x) (p.chip'.app x) := by
  let X := (TipData.Mode.dab (a := z.a)).acrylic (p.chipSquare z x) 0 0
  change (z.a.y.block z.a.y.factor z.a.y.down X).det = _
  rw [Step.det_block_one z.a.ry]
  rfl

private lemma tinct_tone (S : Shape R) (i j e hi) :
    S.tinct i j e hi = S.toneChar i (.inl j) e hi := by cases hi <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma sheen_dab (a : p.foyer.arr F) :
    p.sheen z .dab a = r.lapis z.h (p.bass.arr.app a) (p.bass'.arr.app a) := by
  let l (c : (S.gd 1).Char) := (c.unit (p.bass.arr.app a)).unit
  let j (c : (r.dst.gd 1).Char) := (c.unit (p.bass'.arr.app a)).unit
  let ratio (x y : Fˣ) := if z.a.y.down then y/x else x/y
  change _ = ratio (l (S.tinct z.i ((r.tip z.i).snd z.h) z.a.y.factor z.a.y.down))
      (j (r.dst.tinct z.i ((r.tip z.i).symm.fst _) z.a.y.factor z.a.y.down))
  erw [tinct_tone,tinct_tone,← (r.tip z.i).leg_snd z.h]
  simp only [sheen,ratio,TipData.Mode.src,TipData.Mode.dst,TipData.Mode.back]
  split <;> rfl

lemma Echoes.paint {p : r.Roll A M B m n} (h : p.Echoes) (z : r.Hot)
    {e} (v : p.Varnish z .dab e) : r.Paint z.h p.left p.right e where
  one := p.one
  one' := p.one'
  joins := h.joins
  rivets := h.rivets
  color := by
    obtain ⟨w,j,g,k⟩ := v
    exact ⟨w,j,fun x => (g x).trans (p.pigment_dab z x),
      fun h => (k h).trans (by beta_reduce; rw [p.sheen_dab]; rfl)⟩

end Roll
end Shape.Rattle

open scoped TensorProduct

/-- Identifying the line of a colored stamp, by its character ratio. -/
lemma color_iso {k : Type} [CommRing k] {X : Space k} {G : GD X} {e : EStamp G}
    {c} (l r : G.Char)
    (h : e.Color c (fun a => (l.unit a).unit / (r.unit a).unit)) :
    Nonempty (l.line.sheaf ≅ (r.line.mul e.L).sheaf) := by
  obtain ⟨w,j,_,s⟩ := h
  have : IsIso w.hom := QC.isIso_of_app_bijective _ (fun _ => j)
  let i := asIso w.hom ≪≫ (QC.tensorLid e.L.sheaf.val).symm
  refine ⟨EQC.mkIso i ?_⟩
  intro A x y a g v
  have sw : r.fn a • (e.L.sheaf.act g (w.eval x)) = l.fn a • w.eval y := by
    rw [s g, smul_smul]
    suffices r.fn a * (((l.unit a).unit / (r.unit a).unit : Aˣ) : A) = l.fn a by
      rw [this]
    exact congrArg Units.val (show (r.unit a).unit * _ = (l.unit a).unit from
      (mul_comm _ _).trans (div_mul_cancel (l.unit a).unit (r.unit a).unit))

  change (1 : A) ⊗ₜ[A] ((l.fn a * (v : A)) • w.eval y) =
    (r.fn a * 1) ⊗ₜ[A] (e.L.sheaf.act g ((v : A) • w.eval x))
  rw [map_smul,mul_comm (l.fn a), ← smul_smul, ← sw]
  rw [show r.fn a * 1 = (r.fn a) • (1 : A) from rfl, ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul]
  rw [smul_comm (r.fn a)]

namespace Shape.Rattle.Roll

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {B : Ordnance r.dst} {m n : ℕ}
  {M : Model (Layer.plain S 1) A.T} {p : r.Roll A M B m n}

lemma Varnish.dual_cls {z : r.Hot} {d : z.a.Mode} {e}
    (v : p.Varnish z d e) (forward : d.back = false) :
    e.L.dual.cls = (p.oil' z d).line.cls - (p.oil z d).line.cls := by
  have c : e.Color (p.pigment z d) (fun a =>
      ((p.oil z d).unit a).unit / ((p.oil' z d).unit a).unit) := by
    unfold Varnish sheen at v
    simpa only [TipData.Mode.src,TipData.Mode.dst,forward,Bool.false_eq_true,↓reduceIte]
      using v
  obtain ⟨i⟩ := color_iso _ _ c
  rw [ELine.cls_dual,ELine.cls_eq i,ELine.cls_mul]
  abel

end Shape.Rattle.Roll

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
