module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Plug

/-!
# Watt composition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open scoped Ac

/-- Split arrow. -/
structure Pin (D : Ac) [SemTensor D] where
  x : D
  y : D
  z : D
  send : Mor z (x ⊗ₒ y)

namespace Pin
variable {D : Ac} [SemTensor D]

def mix (a b : Pin D) : Pin D where
  x := a.x ⊗ₒ b.x
  y := a.y ⊗ₒ b.y
  z := a.z ⊗ₒ b.z
  send := a.send ⊗ₐ b.send ≫ₐ (tInterchange ..).hom

def Square (a b : Pin D) (x : Mor a.x b.x) (y : Mor a.y b.y) (z : Mor a.z b.z) :=
  a.send ≫ₐ x ⊗ₐ y = z ≫ₐ b.send

lemma unit (a : Pin D) : a.Square a (aid _) (aid _) (aid _) := by simp [Square]

lemma Square.seq {a b c : Pin D} {x y z u v w}
    (p : a.Square b x y z) (q : b.Square c u v w) :
    a.Square c (x ≫ₐ u) (y ≫ₐ v) (z ≫ₐ w) := by
  rw [Square, tMap_seq, ← Mor.seq_assoc, p, Mor.seq_assoc, q, Mor.seq_assoc]

lemma Square.mix {a b c d : Pin D} {x y z u v w}
    (p : a.Square b x y z) (q : c.Square d u v w) :
    (mix a c).Square (mix b d) (x ⊗ₐ u) (y ⊗ₐ v) (z ⊗ₐ w) := by
  simp only [Square, Pin.mix]
  rw [Mor.seq_assoc, ← tInterchange_nat, ← Mor.seq_assoc, ← tMap_seq, p, q,
    tMap_seq, Mor.seq_assoc]

lemma assoc {C : Ac} [Tensor C] (a b c : Pin C) :
    (mix (mix a b) c).Square (mix a (mix b c))
      (tAssoc a.x b.x c.x).hom (tAssoc a.y b.y c.y).hom (tAssoc a.z b.z c.z).hom := by
  simp only [Square, mix]
  conv_lhs => rw [← Mor.seq_aid c.send, tMap_seq]
  conv_rhs => rw [← Mor.seq_aid a.send, tMap_seq]
  simp only [Mor.seq_assoc]
  rw [tInterchange_assoc, ← Mor.seq_assoc, tAssoc_nat, Mor.seq_assoc]

end Pin

open scoped Ac
open Depths
universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : Aerial C}

def source (s : Aerial.Sends X Y Z) (i) : Pin (FB (C i)) :=
  ⟨_, _, _, s.send i⟩

def cell {a b c : Booster C} (f : a.Feeds b c) (i) : Pin (FB (C i)) :=
  ⟨_, _, _, (f.feed i).hom⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma watt_square (s : Aerial.Sends X Y Z) (a : X.Watt) (b : Y.Watt) (c : Z.Watt)
    (f : a.gain.Feeds b.gain c.gain) (i) :
    (source (s.watt a b c f) i).Square ((source s i).mix (cell f i))
      (a.plug i).inv (b.plug i).inv (c.plug i).inv := by
  simp only [source, Aerial.Sends.watt, Aerial.Sends.boost, cell, Pin.Square, Pin.mix,
    Mor.seq_assoc]
  erw [← tMap_seq, IsoA.hom_inv, IsoA.hom_inv, tMap_aid, Mor.seq_aid]
  rfl

variable [∀ i, Subsingleton (Eval (C i))]

lemma mul_rank (a b : Booster C) (i) :
    len (C i) (win 1 (a.bundle i ⊗ₒ b.bundle i)) = a.rank i * b.rank i := by
  have h := rk_speaker (b.bundle i) (killed_win 1 (a.bundle i)) ⊤
  rw [speaker_top, Sb.rk_top, Sb.rk_top] at h
  exact h

def cascade (a b : Booster C) : Booster C where
  bundle i := a.bundle i ⊗ₒ b.bundle i
  pos i := (mul_rank a b i).symm ▸ mul_pos (a.pos i) (b.pos i)

def cascadeFeed {a b c d e h : Booster C}
    (f : a.Feeds b c) (g : d.Feeds e h) :
    (cascade a d).Feeds (cascade b e) (cascade c h) where
  feed i := ((f.feed i).tensor (g.feed i)).trans (tInterchange ..)

/-- Successive amplifications. -/
def series (a : X.Watt) (b : a.target.Watt) : X.Watt where
  target := b.target
  gain := cascade a.gain b.gain
  plug i := ((tAssoc (X.bundle i) (a.gain.bundle i) (b.gain.bundle i)).symm.trans
    ((a.plug i).tensor (.refl _))).trans (b.plug i)
  unit i := by
    rw [b.unit]
    change a.target.unit i * _ = X.unit i * (len _ (win _ (_ ⊗ₒ _)))
    rw [a.unit, mul_rank, ← mul_assoc]
    rfl

lemma watt_series (s : Aerial.Sends X Y Z)
    (a : X.Watt) (b : Y.Watt) (c : Z.Watt)
    (a' : a.target.Watt) (b' : b.target.Watt) (c' : c.target.Watt)
    (f : a.gain.Feeds b.gain c.gain) (g : a'.gain.Feeds b'.gain c'.gain) :
    s.watt (series a a') (series b b') (series c c') (cascadeFeed f g) =
      (s.watt a b c f).watt a' b' c' g := by
  refine congrArg Aerial.Sends.mk (funext fun i => ?_)
  apply (((series a a').plug i).tensor ((series b b').plug i)).inv_isIso.cancel_right.mp
  refine Eq.trans (watt_square s (series a a') (series b b') (series c c') (cascadeFeed f g) i) ?_
  have h := (watt_square (s.watt a b c f) a' b' c' g i).seq <|
    ((watt_square s a b c f i).mix (Pin.unit _)).seq (Pin.assoc ..)
  exact Eq.symm h

variable (P : Depot I) (v : Viewport U) (a : X.Watt) (b : a.target.Watt)

lemma link_series (i) :
    ((series a b).link v i).inv =
      (b.link v i).inv ≫ₐ ((a.link v i).inv ▷ₐ win (v.W i) (b.gain.bundle i)) ≫ₐ
        (tAssoc ..).hom := by
  change (win _).map ((b.plug i).inv ≫ₐ (a.plug i).inv ▷ₐ _ ≫ₐ (tAssoc ..).hom) = _
  erw [AF.map_seq, AF.map_seq]
  rfl

lemma cord_series (i) :
    ((P.cord v (series a b)).link i).inv =
      ((P.cord v b).link i).inv ≫ₐ ((P.cord v a).link i).inv ▷ₐ win (v.W i) (b.gain.bundle i)
        ≫ₐ (tAssoc ..).hom := by
  apply bipro.ext_out
  intro r
  change Diagonal.incl _ r ≫ₐ _ = Diagonal.incl _ r ≫ₐ _
  erw [linked_incl P v (series a b) i r, link_series,
    ← Mor.seq_assoc (Diagonal.incl ..), linked_incl P v b i r]
  -- rhs shuffle

  erw [Mor.seq_assoc, Mor.seq_assoc (_ ⊗ₐ _), Mor.seq_assoc _ (Diagonal.incl .. ⊗ₐ _),
    ← Mor.seq_assoc (Diagonal.incl .. ⊗ₐ _), ← tMap_seq, linked_incl P v a i r,
    tMap_seq, Mor.seq_assoc (_ ⊗ₐ _), tAssoc_nat, tMap_aid]
  rfl

lemma pulse_series (i) (x : Sb (P.bus v X i)) :
    (P.cord v (series a b)).pulse i x =
      (P.cord v b).pulse i ((P.cord v a).pulse i x) := by
  let k := (P.cord v (series a b)).link i
  suffices k.inv.push ((P.cord v b).pulse i ((P.cord v a).pulse i x)) =
      speaker (v.W i) ((series a b).gain.bundle i) x by
    erw [Cord.pulse, ← this]
    erw [← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]
  erw [cord_series, Cord.pulse, Mor.seq_push, ← Mor.seq_push ((P.cord v b).link i).hom,
    IsoA.hom_inv, Mor.aid_push, Mor.seq_push, ← speaker_push, Cord.pulse,
    ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push, speaker, speaker, Sb.assoc_push_tensor,
    Sb.top_tensor_top]
  rfl

lemma play_series [Serre.Available.{u}] (x) :
    (P.cord v (series a b)).play x =
      (P.cord v b).play ((P.cord v a).play x) := by
  obtain ⟨r, rfl⟩ := (X.sound v).sub_surjective x
  erw [Cord.play_sub, (P.cord v a).play_sub r, Cord.play_sub]
  exact congrArg (b.target.sound v).sub (funext fun i => pulse_series P v a b i (r i))

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
