module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Flash
public import OAI.NumberTheory.Langlands.BUP.UltraHom
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Tumbler
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Matinee

/-!
# Making flashes by passing through a middle venue

Intended middle: repeated palette (old), on flat speed. For
approaching that venue one needs an identification of the viewer
on the naked seed. Going out, one does *not*, so squares need not be
coherent with Gen formulas. Scalar actors can be handled separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

namespace Matinee
variable {C D E : Ac.{0}} {x : C} {y : D} {a : Matinee x y}
  {V : AF C E} {W : AF D E}

def Visual (a : Matinee x y) (V : AF C E) (W : AF D E) : Prop :=
  Nonempty (AI V (a.play.seq W))

lemma Visual.displays (h : a.Visual V W) : ∃ k, a.Displays V W k := by
  obtain ⟨i⟩ := h
  exact ⟨(i.app x).trans (W.iso a.atSeat), i, rfl⟩

lemma Displays.hears {k} (d : a.Displays V W k)
    {f : Mor x x} {g : Mor y y} (h : a.Sends f g) :
    V.map f ≫ₐ k.hom = k.hom ≫ₐ W.map g := by
  obtain ⟨i,hi⟩ := d
  rw [← hi, ← Mor.seq_assoc, i.natural, Mor.seq_assoc, AF.seq_map, ← W.map_seq,
      h, W.map_seq, Mor.seq_assoc]

lemma Displays.post {k} (d : a.Displays V W k) {G : Ac.{0}} (F : AF E G) :
    a.Displays (V.seq F) (W.seq F) (F.iso k) := by
  obtain ⟨i,hi⟩ := d
  refine ⟨i.post F, ?_⟩
  rw [AF.iso_hom, ← hi, F.map_seq]
  rfl

lemma visual_back {p : Matinee y x}
    (d : a.Visual V W) (e : AI (p.play.seq a.play) (AF.id D)) :
    p.Visual W V := by
  obtain ⟨i⟩ := d
  exact ⟨((i.pre p.play).trans (e.post W)).symm⟩

end Matinee

open DG Pocket Recast Reel

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {E : Ac.{0}} [Abel E] [Measured E]
    {F : AF (world U H) E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : DGCat.{0}} [Stable C]
    (x : Player (unit d r) C.triCat.ac) (K : BUP U (fun _ => C))
    {D : Ac.{0}}

structure Crossfade (middle : D) where
  dub : Dub K
  bulk : K.Bulk (fun _ => C.triCat.unpack x.idol)
  rowBulk (v : world U H) : K.Bulk (fun i => C.triCat.unpack (x.act (row d r v i)))
  enter : Matinee x.idol middle
  leave : Matinee middle (nakedFilm x K bulk).get

namespace Crossfade

variable {x K} {middle : D} (m : Crossfade x K middle)

def showtime : Reel x K where
  dub := m.dub
  acc := (m.enter.seq m.leave).play
  bulk := m.bulk
  rowBulk := m.rowBulk
  anchor := (m.enter.seq m.leave).atSeat

def Exits (g : Mor middle middle) (s : I → Mor (unit d r) (unit d r)) : Prop :=
  m.leave.Sends g (m.dub.map (nakedFilm x K m.bulk) (nakedFilm x K m.bulk)
    (fun i => x.play (s i)))

omit [Abel E] [Measured E] in
theorem speaks (f : Mor (unit d r) (unit d r)) (s : I → Mor (unit d r) (unit d r))
    (g : Mor middle middle) (inward : m.enter.Sends (x.play f) g) (outward : m.Exits g s) :
    m.showtime.Speaks f s :=
  inward.seq outward

variable (z : Recast F) (a : Eyeline x) (V : AF D (world U E))

/-- Extend the wiring comparison on a repeated idol. -/
def Entrance (k : IsoA (z.loc (F a.wire)) (V middle)) : Prop :=
  m.enter.Displays (a.view.seq z.loc) V ((z.loc.iso a.fb.naked).symm.trans k)

/-- Only need a square, not a comparison. -/
def Departure : Prop :=
  ∃ j : K.Gather (plan U E) (fun _ => a.view), m.leave.Visual V j.get

/-- Can lift every spectator-scalar sequence on the far side to a
middle seed scalar, and at the image of a naked seed in the middle,
the scalar acts via the wiring. -/
def Dressed (k : IsoA (z.loc (F a.wire)) (V middle)) : Prop :=
  ∀ s, ∃ g, m.Exits g s ∧
    z.scalar d r s a.wire ≫ₐ k.hom = k.hom ≫ₐ V.map g

theorem flash (k : IsoA (z.loc (F a.wire)) (V middle))
    (d₁ : m.Entrance z a V k) (d₂ : m.Departure a V)
    (fresh : m.Dressed z a V k) :
    ∃ t : Flash m.showtime z a, t.Upright := by
  obtain ⟨j,out⟩ := d₂
  obtain ⟨p,depart⟩ := out.displays
  obtain ⟨i,hi⟩ := Matinee.Displays.seq d₁ depart
  let t : Flash m.showtime z a := ⟨j,i⟩
  let Y := nakedFilm x K m.bulk
  have speed : t.speed.hom = k.hom ≫ₐ p.hom ≫ₐ (j.app Y.pre).hom := by
    change (z.loc.iso a.fb.naked).hom ≫ₐ
      (i.app x.idol).hom ≫ₐ j.get.map (m.enter.seq m.leave).atSeat.hom ≫ₐ
        (j.app Y.pre).hom = _
    erw [← Mor.seq_assoc (i.app x.idol).hom, hi]
    simp only [IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc]
    exact IsoA.hom_inv_seq ..
  refine ⟨t, fun s => ?_⟩
  obtain ⟨g,hg,dress⟩ := fresh s
  erw [speed, ← Mor.seq_assoc, dress, Mor.seq_assoc, ← Mor.seq_assoc (V.map g),
    depart.hears hg, Mor.seq_assoc, m.dub.gather j Y Y, Mor.seq_assoc, Mor.seq_assoc]


/-! ### Making flashes from annual words -/

open Socket
variable {B : Ac.{0}} {G : AF H B} {W : Active G} {T₀ : Store.{0}}
    {D₀ : Stored T₀ W} {R : T₀.Region}
    (s : Socket D₀ R d r)

/-- Middle seed scalars coming from both-index year data. -/
abbrev Song (D₀ : Stored T₀ W) (R : T₀.Region) (I : Type) := I → Yearwords (I := I) D₀ R

variable (p : Song D₀ R I → Mor middle middle)

structure Sound : Prop where
  enter (u : Yearwords (I := I) D₀ R) :
    m.enter.Sends (x.play (s.yearly u)) (p (fun i _ => u i))
  exit (u) : m.Exits (p u) (fun i => s.yearly (u i))

theorem tunes [AllLengths H] (h : s.Seated z)
    (b : T₀.Bank R) (shape : Shapely G)
    (ok : m.Sound s p) :
    m.showtime.TunesAll z := by
  intro v
  obtain ⟨k⟩ := blocks D₀ R b shape v
  exact s.tune z h m.showtime.Speaks
    (fun u => m.speaks _ _ _ (ok.enter u) (ok.exit (fun i _ => u i))) k

theorem yearly_flash (ok : m.Sound s p)
    (k : IsoA (z.loc (F a.wire)) (V middle)) (full : Function.Surjective s.yearly)
    (d₁ : m.Entrance z a V k) (d₂ : m.Departure a V)
    (plays : ∀ u, z.scalar d r (fun i => s.yearly (u i)) a.wire ≫ₐ k.hom =
      k.hom ≫ₐ V.map (p u)) :
    ∃ t : Flash m.showtime z a, t.Upright := by
  refine flash m z a V k d₁ d₂ (fun f => ?_)
  choose u hu using fun i => full (f i)
  rw [← funext hu]
  exact ⟨_,ok.exit u,plays u⟩

end Crossfade
end OAI.NumberTheory.Langlands.LatticeModifications.Pair

/-! ## Raw arrow ABI to use for departure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Reel
open _root_.CategoryTheory DG Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    (K : BUP U C) (X Y : Film K)

def frames (f : ∀ i, Mor (X.rep i) (Y.rep i)) : X.pre ⟶ Y.pre :=
  K.hom fun i => f i

lemma frames_eval (f) (i) :
    (K.eval i).h.map (frames K X Y f) = f i :=
  K.eval_hom _ _

def dubMap (f : ∀ i, Mor (X.rep i) (Y.rep i)) : Mor X.get Y.get :=
  K.cat.triCat.packMor (K.q.h.map (frames K X Y f))

lemma dub_sum {n} (f : Fin n → ∀ i, Mor (X.rep i) (Y.rep i)) :
    ∑ j, dubMap K X Y (f j) = dubMap K X Y (fun i => ∑ j, f j i) := by
  have s : frames K X Y (fun i => ∑ j, f j i) = ∑ j, frames K X Y (f j) := by
    refine K.pre_hom_ext fun i => ?_
    rw [frames_eval, CategoryTheory.Functor.map_sum]
    simp only [frames_eval]
    rfl
  unfold dubMap
  rw [s, CategoryTheory.Functor.map_sum]
  rfl

def castDub (e : K.EventuallyExact (D := K.cat.triCat) K.q.h) : Dub K where
  map := dubMap K
  aid X := by
    have h : frames K X X (fun _ => aid _) = 𝟙 X.pre :=
      K.pre_hom_ext fun _ => by rw [frames_eval, CategoryTheory.Functor.map_id]; rfl
    rw [dubMap, h, CategoryTheory.Functor.map_id]
    rfl
  seq X Y Z f g := by
    have h : frames K X Z (fun i => f i ≫ₐ g i) =
        frames K X Y f ≫ frames K Y Z g :=
      K.pre_hom_ext fun _ => by rw [frames_eval, CategoryTheory.Functor.map_comp,
        frames_eval, frames_eval]; rfl
    unfold dubMap
    rw [h,CategoryTheory.Functor.map_comp]
    rfl
  cong _ _ _ _ h := by
    unfold dubMap
    exact congrArg _ (e.map_eq (h.mono fun _ hi => by rw [frames_eval,frames_eval,hi]))
  sum := dub_sum K
  raw X Y f := ⟨frames K X Y f,rfl, fun i => by rw [frames_eval]; rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Reel
