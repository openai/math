module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Thick
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-!
# Bundle-compatible wire evaluation

A loom exhibits an action as ordinary tensor on the evaluation of any
bundle and integral maps. This suffices to build Routes on a family
of cuts given by coherent arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} {a b : R.Bundle}

abbrev sendRat (a b : R.Bundle) (g : Mor a.obj b.obj) : Mor a.inRat b.inRat :=
  (a.rat_map b g).arrow

theorem send_id (a : R.Bundle) : sendRat a a (aid _) = aid _ :=
  rat_faithful a.map_aid

theorem len_inRat (a : R.Bundle) : len _ a.inRat = R.rk a.obj :=
  a.rank_eq_rk

theorem clear_denom (g : Mor a.inRat b.inRat) :
    ∃ (c : R.Bundle) (x : Mor c.obj a.obj) (y : Mor c.obj b.obj),
      (sendRat c a x).IsIso ∧ sendRat c a x ≫ₐ g = sendRat c b y := by
  let f : Mor a.gen b.gen := R.ratClass.gen.map g
  have hf : a.Rat b f := Bundle.rat_arrow g
  let c := Bundle.of (a.graph b f).obj
  let x : Mor c.obj a.obj := a.src b f
  let y : Mor c.obj b.obj := a.tgt b f
  refine ⟨c,x,y,?_,rat_faithful ?_⟩
  · have hi : (R.η.map x).IsIso :=
      (R.exact.map_monic hf.src_monic).isIso hf.src_gen_epic
    have h : (c.map a x).IsIso :=
      c.iso.inv_isIso.seq (hi.seq a.iso.hom_isIso)
    exact Mor.isIso_iff.mpr ⟨h.monic,h.epic⟩
  · change (c.iso.inv ≫ₐ a.mapIn x) ≫ₐ f = c.iso.inv ≫ₐ b.mapIn y
    rw [Mor.seq_assoc]; exact congrArg _ hf.roof

variable {C : Ac.{0}}

/-- Compatibility of a sample functor with bundle actions. -/
structure Loom (F : AF C R.C) (S : ActionA C R.RatCat) where
  move (X) (a : R.Bundle) : IsoA (F X ⊗ₒ a.obj) (F (S X a.inRat))
  natural {X Y} (f : Mor X Y) (a b : R.Bundle) (g : Mor a.obj b.obj) :
    (F.map f ⊗ₐ g) ≫ₐ (move Y b).hom =
      (move X a).hom ≫ₐ F.map (S.map f (sendRat a b g))
  unit X :
    (move X (tUnit R.RatCat)).hom ≫ₐ F.map (S.unit X).hom = (tRUnit (F X)).hom
  assoc X (a b : R.Bundle) :
    ((move X a).hom ⊗ₐ aid b.obj) ≫ₐ (move _ b).hom ≫ₐ
      F.map (S.assoc X a.inRat b.inRat).hom =
    (tAssoc (F X) a.obj b.obj).hom ≫ₐ (move X (a.tensor b)).hom

abbrev beige (n : R.N) := (R.ofN n).inRat

namespace Loom

open CategoryTheory.Langlands

variable {F : AF C R.C} {S : ActionA C R.RatCat} (l : Loom F S)
    {X Y : C} {A B : R.C}

/-- Tensor a wire presentation. -/
def arm (x : Mor A (F X)) (a : R.Bundle) : Mor (A ⊗ₒ a.obj) (F (S X a.inRat)) :=
  (x ⊗ₐ aid _) ≫ₐ (l.move X a).hom

theorem nat (f : Mor X Y) (a : R.Bundle) :
    (F.map f ⊗ₐ aid _) ≫ₐ (l.move Y a).hom =
      (l.move X a).hom ≫ₐ F.map (S.map f (aid _)) := by
  rw [l.natural, send_id]

theorem arm_map {x : Mor A (F X)} {y : Mor B (F Y)} {u : Mor A B} {f : Mor X Y}
    (h : u ≫ₐ y = x ≫ₐ F.map f) (a b : R.Bundle) (g : Mor a.obj b.obj) :
    (u ⊗ₐ g) ≫ₐ l.arm y b =
      l.arm x a ≫ₐ F.map (S.map f (sendRat a b g)) := by
  unfold arm
  rw [Mor.seq_assoc,← l.natural,← Mor.seq_assoc, ← Mor.seq_assoc (x ⊗ₐ _),
    ← tMap_seq, ← tMap_seq,h, Mor.aid_seq,Mor.seq_aid]

theorem arm_coeff (x : Mor A (F X)) (a b : R.Bundle) (g : Mor a.obj b.obj) :
    (aid _ ⊗ₐ g) ≫ₐ l.arm x b =
      l.arm x a ≫ₐ F.map (S.map (aid _) (sendRat a b g)) :=
  l.arm_map (by simp) a b g

theorem arm_den (x : Mor A (F X)) (g : Mor a.inRat b.inRat) (c : R.Bundle)
    {i : Mor c.obj a.obj} {j : Mor c.obj b.obj}
    (h : sendRat c a i ≫ₐ g = sendRat c b j) :
    (aid _ ⊗ₐ i) ≫ₐ l.arm x a ≫ₐ F.map (S.map (aid _) g) =
      (aid _ ⊗ₐ j) ≫ₐ l.arm x b := by
  rw [← Mor.seq_assoc,l.arm_coeff x c a i, Mor.seq_assoc, ← F.map_seq,
    ← S.map_seq, h, Mor.aid_seq, l.arm_coeff x c b j]

theorem arm_unit (x : Mor A (F X)) :
    l.arm x (tUnit R.RatCat) ≫ₐ F.map (S.unit X).hom =
      (tRUnit A).hom ≫ₐ x := by
  erw [arm, Mor.seq_assoc, l.unit]
  exact tRUnit_nat _

theorem arm_assoc (x : Mor A (F X)) (a b : R.Bundle) :
    l.arm (l.arm x a) b ≫ₐ F.map (S.assoc X a.inRat b.inRat).hom =
      (tAssoc A _ _).hom ≫ₐ l.arm x (a.tensor b) := by
  have h : l.arm x a ⊗ₐ aid b.obj =
      ((x ⊗ₐ aid _) ⊗ₐ aid _) ≫ₐ ((l.move X a).hom ⊗ₐ aid b.obj) := by
    rw [← tMap_seq, Mor.aid_seq]
    rfl
  rw [arm,h,Mor.seq_assoc,Mor.seq_assoc, l.assoc]
  erw [← Mor.seq_assoc, tAssoc_nat,
    tMap_aid,Mor.seq_assoc]
  rfl

variable [Compatible R] (t : R.SlopeTilt)

/-- Tilt identification. -/
def swivel (X : C) (n : R.N) :
    IsoA (t.act (t.cut (F X)) n) (t.cut (F (S X (beige n)))) :=
  (t.bridge.move _ _).trans (t.cut.iso (l.move _ _))

theorem swivel_pres (x : Mor A (F X)) (n : R.N) :
    (t.act.right n).map (t.cut.map x) ≫ₐ (l.swivel t X n).hom =
      (t.bridge.move A n).hom ≫ₐ t.cut.map (l.arm x (R.ofN n)) := by
  rw [swivel,IsoA.trans_hom,← Mor.seq_assoc]
  have e := t.bridge.natural x (aid n)
  erw [e, Mor.seq_assoc,AF.iso_hom, ← AF.map_seq]
  rfl

theorem swivel_nat (f : Mor X Y) (n : R.N) :
    (t.act.right n).map (t.cut.map (F.map f)) ≫ₐ (l.swivel t Y n).hom =
      (l.swivel t X n).hom ≫ₐ t.cut.map (F.map (S.map f (aid _))) := by
  have e : l.arm (F.map f) (R.ofN n) =
      (l.move X (R.ofN n)).hom ≫ₐ F.map (S.map f (aid _)) := l.nat f _
  erw [l.swivel_pres,e,AF.map_seq,← Mor.seq_assoc]
  rfl

def see (n : R.N) (u : Sb (t.cut (F X))) : Sb (t.cut (F (S X (beige n)))) :=
  (l.swivel t X n).hom.push ((t.act.right n).sub u)

theorem see_push (n : R.N) (u) (f : Mor X Y) :
    l.see t n ((t.cut.map (F.map f)).push u) =
      (t.cut.map (F.map (S.map f (aid _)))).push (l.see t n u) := by
  rw [see,see,(t.exact_right n).sub_push,← Mor.seq_push,l.swivel_nat,Mor.seq_push]

theorem see_pull (n : R.N) (v) (f : Mor X Y) :
    l.see t n ((t.cut.map (F.map f)).pull v) =
      (t.cut.map (F.map (S.map f (aid _)))).pull (l.see t n v) := by
  rw [see,see,(t.exact_right n).sub_pull]
  have e := l.swivel_nat t f n
  rw [IsoA.push_eq_pull,IsoA.push_eq_pull,← Mor.seq_pull,← Mor.seq_pull]
  congr 1
  apply (l.swivel t Y n).hom_monic.cancel.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,e,IsoA.inv_hom_seq,IsoA.inv_hom,Mor.seq_aid]

theorem see_inf (n : R.N) (u v : Sb (t.cut (F X))) :
    l.see t n (u ⊓ v) = l.see t n u ⊓ l.see t n v := by
  simp only [see, IsoA.push_eq_pull,(t.exact_right n).sub_inf,Mor.pull_inf]

theorem see_shadow (n : R.N) (x : Mor A (F X)) :
    l.see t n (t.shadow x) = t.shadow (l.arm x (R.ofN n)) := by
  rw [see, AbTilt.shadow, (t.exact_right n).sub_range, ← Mor.range_seq,
    l.swivel_pres, (t.bridge.move A n).hom_epic.range_seq]
  rfl

theorem arm_mono (n : R.N) (u : Sb (t.cut (F X))) :
    (t.cut.map (l.arm (t.out u) (R.ofN n))).Monic := by
  have h := ((t.exact_right n).map_monic (t.mono u)).seq (l.swivel t X n).hom_monic
  have e : t.cut.map (l.arm (t.out u) (R.ofN n)) = (t.bridge.move _ _).inv ≫ₐ
      (t.act.right n).map (t.cut.map (t.out u)) ≫ₐ (l.swivel t X n).hom := by
    rw [l.swivel_pres,IsoA.inv_hom_seq]
  rw [e]
  exact (t.bridge.move _ _).inv_monic.seq h

theorem rail (n : R.N) {u : Sb (t.cut (F X))} {v}
    (hv : v = l.see t n u) :
    ∃ e : IsoA (t.window v) (t.window u ⊗ₒ (R.ofN n).obj),
      e.hom ≫ₐ l.arm (t.out u) (R.ofN n) = t.out v := by
  refine t.match_iso (t.high v) (SlopeGE.act R (t.high u) n) (t.mono v)
    (l.arm_mono t n u) ?_
  rw [← see_shadow,t.shadow_out,t.shadow_out,hv]

theorem see_size (n : R.N) (u : Sb (t.cut (F X))) :
    t.length.sb (l.see t n u) = t.length.sb u * len _ (beige n) := by
  obtain ⟨e,-⟩ := l.rail t n (u := u) rfl
  rw [← t.window_degree, ← t.window_degree, R.deg_iso e]
  exact SlopeTilt.deg_act (t.window u) n

theorem arm_size (x : Mor A (F X)) (a : R.Bundle) :
    |t.length.sb (t.shadow (l.arm x a)) - t.length.sb (t.shadow x) * len _ a.inRat| ≤
      R.rk A * R.bill a.obj := by
  change |t.length.rk (t.cut.map (l.arm x a)) - _| ≤ _
  erw [arm,AF.map_seq,t.length.rk_seq_monic _ (t.cut.iso (l.move X a)).hom_monic, len_inRat]
  exact t.shadow_tensor x a.obj

-- Shadow functoriality.
theorem shadow_square {D E : R.C} {x : Mor A D} {y : Mor B E}
    {f : Mor D E} {u : Mor A B}
    (h : x ≫ₐ f = u ≫ₐ y) :
    (t.cut.map f).Sends (t.shadow x) (t.shadow y) := by
  rw [Mor.sends_iff_push,← t.shadow_seq,h,AbTilt.shadow,AF.map_seq]
  exact Mor.range_seq_le ..

theorem shadow_iso {D E : R.C} {x : Mor A D} {y : Mor B E}
    (f : IsoA D E) (u : IsoA A B) (h : x ≫ₐ f.hom = u.hom ≫ₐ y) :
    t.shadow x = (t.cut.map f.hom).pull (t.shadow y) := by
  apply (t.cut.iso f).hom_monic.push_injective
  erw [(t.cut.iso f).hom_epic.push_pull, ← t.shadow_seq, h, AbTilt.shadow,AF.map_seq,
    (t.cut.iso u).hom_epic.range_seq]
  rfl

theorem price (x : Mor A (F X)) (g : Mor a.inRat b.inRat)
    (c : R.Bundle) {u : Mor c.obj a.obj} {v : Mor c.obj b.obj}
    (hu : (sendRat c a u).IsIso)
    (h : sendRat c a u ≫ₐ g = sendRat c b v) :
    defect t.length (t.shadow (l.arm x a)) (t.shadow (l.arm x b))
      (t.cut.map (F.map (S.map (aid _) g))) ≤ R.rk A * (R.bill a.obj + R.bill c.obj) := by
  let G := ((S.left X).seq F).seq t.cut
  let sh (a : R.Bundle) : Sb (G a.inRat) := t.shadow (l.arm x a)
  have zero (a : R.Bundle) (i : Mor c.obj a.obj) :
      defect t.length (sh c) (sh a) (G.map (sendRat c a i)) = 0 :=
    defect_of_sends _ (shadow_square t (l.arm_coeff x c a i).symm)
  let e := G.iso hu.iso
  have eq : G.map g = e.inv ≫ₐ G.map (sendRat c b v) := by
    rw [← h,G.map_seq]
    exact (e.inv_hom_seq _).symm
  change defect t.length (sh a) (sh b) (G.map g) ≤ _
  rw [eq]
  apply (defect_seq _ _ (sh c) _ _ _).trans
  have z : defect t.length (sh c) (sh a) e.hom = 0 := zero a u
  rw [zero,add_zero,defect_inv,z,zero_add]
  have r := (abs_le.mp (l.arm_size t x c)).1
  rw [(len _).isIso hu] at r
  dsimp only [sh]
  linarith only [r,(abs_le.mp (l.arm_size t x a)).2]

end Loom

open Filter Topology

variable {I : Type} {F : I → AF C R.C} {S : ActionA C R.RatCat}

/-- Samplewise compatibility with bundles. -/
structure Looms (F : I → AF C R.C) (S : ActionA C R.RatCat) where
  spot i : Loom (F i) S

variable [Compatible R] (t : R.SlopeTilt) (w : Coin I) {U : Filter I}
    {X : C} {A : I → R.C}

def shadow (x : ∀ i, Mor (A i) (F i X)) : Cut (view t F) X :=
  ⟨fun i => t.shadow (x i)⟩

theorem Coin.defect (i) {X Y} (u : Sb X) (v : Sb Y) (f : Mor X Y) :
    defect (w.len t i) u v f = w.p i * defect t.length u v f := (mul_sub ..).symm

namespace Looms

variable (l : Looms F S)

def spectator : Spectator (view t F) (w.len t) beige S where
  see n _ u := ⟨fun i => (l.spot i).see t n (u i)⟩
  push n _ _ u f := Cut.ext fun i => (l.spot i).see_push t n (u i) f
  pull n _ _ v f := Cut.ext fun i => (l.spot i).see_pull t n (v i) f
  inf n _ u v := Cut.ext fun i => (l.spot i).see_inf t n (u i) (v i)
  size n _ u i := by
    change w.p i * t.length.sb ((l.spot i).see t n (u i)) = _
    rw [Loom.see_size,← mul_assoc]
    rfl

/-- Pole estimate as a Route. -/
theorem route (x : ∀ i, Mor (A i) (F i X)) (m : w.Light U A) :
    Route (l.spectator t w) U (shadow t x)
      (fun a => shadow t (fun i => (l.spot i).arm (x i) a)) where
  unit := Cut.ext fun i => Loom.shadow_iso t ((F i).iso _) (tRUnit _) ((l.spot i).arm_unit _)
  see n := Cut.ext fun i => ((l.spot i).see_shadow t n (x i)).symm
  assoc a n := Cut.ext fun i => ((l.spot i).see_shadow t n _).trans
    (Loom.shadow_iso t ((F i).iso _) (tAssoc ..) ((l.spot i).arm_assoc _ a (R.ofN n)))
  pole {a b} g := by
    obtain ⟨c,i,j,hi,h⟩ := clear_denom g
    unfold Coin.Light at m
    have k := m.mul_const (R.bill (Bundle.obj a) + R.bill c.obj)
    rw [zero_mul] at k
    apply squeeze_zero (fun _ => defect_nonneg ..) _ k
    intro s
    rw [w.defect, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((l.spot s).price t (x s) g c hi h) (w.nonneg s)

end Looms

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
