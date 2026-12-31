module

public import OAI.NumberTheory.Langlands.Law.Spin

/-!
# Marked diagram and decoding its external kernel tests
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac
variable {C A : Ac.{0}} [Tensor A]
variable {F G : AF C A}
variable {x : C} {k l : A}

abbrev berth (A : Ac.{0}) (x : C) := (BoxAc.box C A).left x

local notation "X" => berth A x

def mark (F : AF C A) (p : Mor k (F x)) : AF (Gate X) A :=
  Gate.eval (tLeft k) (spin F) ⟨fun a => p ▷ₐ a, fun {a b} g => by
    change k ◁ₐ g ≫ₐ p ▷ₐ b = p ▷ₐ a ≫ₐ F.map (aid x) ⊗ₐ g
    rw [F.map_aid]
    exact ((tensorBi A).leftAT p).natural g⟩

namespace mark

variable {p : Mor k (F x)} {p' : Mor l (G x)}

def push (u : Mor k l) (v : AT F G) (e : p ≫ₐ v.app x = u ≫ₐ p') :
    AT (mark F p) (mark G p') :=
  Collage.glue _ _ ((tensorBi A).leftAT u) (spin.lift v)
    (fun a => by
      change p ▷ₐ a ≫ₐ v.app x ▷ₐ a = u ▷ₐ a ≫ₐ p' ▷ₐ a
      rw [← wr_seq,← wr_seq,e])

/-- Internal triangular test. -/
structure Script (A : Ac.{0}) (x : C) where
  a : A
  b : A
  y : bx C A
  z : bx C A
  f : Mor a b
  h : Mor (packet x a) z
  g : Mor y z


def Script.eval (s : Script A x) (F : AF C A) (p : Mor k (F x)) :=
  tri (k ◁ₐ s.f) (p ▷ₐ s.a ≫ₐ (spin F).map s.h) ((spin F).map s.g)

variable (F p)

abbrev peek {v : Gate X} (s : Gate.Station v) (b : A) :
    IsoA (mark F p v ⊗ₒ b) (bip ((k ⊗ₒ s.l) ⊗ₒ b) (spin F s.r ⊗ₒ b)) :=
  s.read (amp (mark F p) b)

abbrev decode {v : Gate X} (s : Gate.Station v) (b : A) :
    IsoA (mark F p v ⊗ₒ b)
      (bip (k ⊗ₒ (s.l ⊗ₒ b)) (spin F (BoxAc.action C A s.r b))) :=
  (s.read (amp (mark F p) b)).trans
    (bip.iso (tAssoc k s.l b) (spin.turn F s.r b))


theorem decode_push {u : Mor k l} {w : AT F G} (e : p ≫ₐ w.app x = u ≫ₐ p')
    {v : Gate X} (s : Gate.Station v) (b : A) :
    (push u w e).app v ▷ₐ b ≫ₐ (decode G p' s b).hom =
      (decode F p s b).hom ≫ₐ bip.map (u ▷ₐ _) ((spin.lift w).app _) := by
  let i := peek F p s b
  let j := peek G p' s b
  have h : (push u w e).app v ▷ₐ b ≫ₐ j.hom =
      i.hom ≫ₐ bip.map ((u ▷ₐ s.l) ▷ₐ b) ((spin.lift w).app s.r ▷ₐ b) :=
    s.nat ((push u w e).post (tRight b))
  change (_ ≫ₐ j.hom ≫ₐ bip.map (tAssoc _ _ _).hom (spin.turn _ _ _).hom) =
    (i.hom ≫ₐ bip.map (tAssoc _ _ _).hom (spin.turn _ _ _).hom) ≫ₐ _
  rw [← Mor.seq_assoc,h,Mor.seq_assoc,Mor.seq_assoc i.hom,
    bip.map_seq_map,bip.map_seq_map,tAssoc_nat,tMap_aid,spin.turn_lift]

variable (t : Test (Gate (berth A x)) A) (c : Gate.Form t.left)

def render (t : Test (Gate X) A) (c : Gate.Form t.left) : Script A x :=
  ⟨_,_,_,_,Fmt.pair (tensorBi A) c.red t.right,
    Fmt.pair (BoxAc.action C A).toBiAF c.bridge t.right,
    Fmt.pair (BoxAc.action C A).toBiAF c.blue t.right⟩

omit [Tensor A] in
theorem cross {W T U V W' T' U' V' : A}
    {f : Mor W T} {h : Mor W V} {g : Mor U V}
    {f' : Mor W' T'} {h' : Mor W' V'} {g' : Mor U' V'}
    {a : Mor W W'} {b : Mor T T'} {d : Mor U U'} {r : Mor V V'}
    (ef : f ≫ₐ b = a ≫ₐ f')
    (eh : h ≫ₐ r = a ≫ₐ h')
    (eg : g ≫ₐ r = d ≫ₐ g') :
    tri f h g ≫ₐ bip.map b r = bip.map a d ≫ₐ tri f' h' g' := by
  rw [tri.post,ef,eh,eg]
  apply bip.ext_in
  · rw [Mor.seq_assoc,tri.fst,tri.fst,bip.map_fst_seq]
  · rw [Mor.seq_assoc,tri.snd,tri.snd]
    exact bip.ext_out (by simp) (by simp)

theorem read_red :
    Fmt.pair (openBi (tLeft k)) c.red t.right ≫ₐ (tAssoc k c.t.l t.right.tgt).hom =
      (tAssoc k c.s.l t.right.src).hom ≫ₐ k ◁ₐ (render t c).f := by
  let e : BiAI (openBi (tLeft k)) ((tensorBi A).post (tLeft k)) :=
    ⟨fun _ _ => tAssoc ..,fun _ _ => tAssoc_nat ..⟩
  have h := Fmt.pair_biAI e c.red t.right
  rw [← Fmt.map_pair] at h
  exact h

theorem read_blue (d : Fmt (bx C A) (Fin t.n)) :
    Fmt.pair (openBi (spin F)) d t.right ≫ₐ (spin.turn F _ _).hom =
      (spin.turn F _ _).hom ≫ₐ (spin F).map (Fmt.pair (BoxAc.action C A).toBiAF d t.right) := by
  rw [Fmt.map_pair]
  exact Fmt.pair_biAI (spin.roll F) d t.right

theorem read_h :
    ((p ▷ₐ c.s.l) ▷ₐ t.right.src ≫ₐ Fmt.pair (openBi (spin F)) c.bridge t.right) ≫ₐ
          (spin.turn F _ _).hom =
      (tAssoc k c.s.l t.right.src).hom ≫ₐ
        p ▷ₐ (render t c).a ≫ₐ (spin F).map (render t c).h := by
  erw [Mor.seq_assoc,read_blue F t c.bridge,← Mor.seq_assoc]
  have h := tAssoc_nat p (aid c.s.l) (aid t.right.src)
  rw [tMap_aid] at h
  exact (Mor.post h _).trans (Mor.seq_assoc ..)

theorem decode_eval :
    t.apply (mark F p) ≫ₐ (decode F p c.t t.right.tgt).hom =
      (decode F p c.s t.right.src).hom ≫ₐ (render t c).eval F p := by
  let f := Fmt.pair (openBi (tLeft k)) c.red t.right
  let z := Fmt.pair (openBi (spin F)) c.blue t.right
  let m := (p ▷ₐ c.s.l) ▷ₐ t.right.src ≫ₐ Fmt.pair (openBi (spin F)) c.bridge t.right
  have a : t.apply (mark F p) ≫ₐ (peek F p c.t t.right.tgt).hom =
      (peek F p c.s t.right.src).hom ≫ₐ tri f m z :=
    c.read (openBi (mark F p)) t.right
  have b : tri f m z ≫ₐ bip.map (tAssoc _ _ _).hom (spin.turn F _ _).hom =
      bip.map (tAssoc _ _ _).hom (spin.turn F _ _).hom ≫ₐ (render t c).eval F p :=
    cross (read_red t c) (read_h F p t c) (read_blue F t c.blue)
  exact ((Mor.seq_assoc ..).symm.trans (Mor.post a _)).trans <|
    (Mor.seq_assoc ..).trans <| (Mor.pre _ b).trans (Mor.seq_assoc ..).symm

variable {F p} [Abel A]

theorem decode_ker :
    (decode F p c.s t.right.src).hom.push (t.apply (mark F p)).ker =
      ((render t c).eval F p).ker := by
  erw [← (decode F p c.t t.right.tgt).hom_monic.ker_seq,decode_eval,Mor.ker_seq]
  exact (decode F p c.s t.right.src).hom_epic.push_pull _

theorem onto {u : Mor k l} {w : AT F G} (e : p ≫ₐ w.app x = u ≫ₐ p')
    (h : ∀ s : Script A x, (s.eval G p').ker ≤
      (bip.map (u ▷ₐ _) ((spin.lift w).app _)).push (s.eval F p).ker) :
    OntoTests (push u w e) := by
  intro t
  refine le_antisymm (t.apply_ker _) ?_
  obtain ⟨c⟩ := Gate.form t.left
  apply (decode G p' c.s t.right.src).hom_monic.push_le_push.mp
  erw [decode_ker t c,← Mor.seq_push,decode_push,Mor.seq_push,decode_ker t c]
  exact h (render t c)

end mark
end OAI.NumberTheory.Langlands.Law
