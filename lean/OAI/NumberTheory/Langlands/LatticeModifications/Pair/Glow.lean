module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage.Recital
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Comparing albums

Criterion to work at the naked empty seed, then extend horizontally
to every wire. In particular a venue entry computed by some wall gates
can act on the naked seed and on each viewer separately; we don't
need coherent action compatibility of the venue functor itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {C D : TriCat.{0}} {I J : Type*}

def remoteScalar (d : Stored T A) (r : T.Region)
    (p : Mor (Pocket.unit d r) (Pocket.unit d r)) :
    Mor (F (tUnit S)) (F (tUnit S)) := (Pocket.forget d r).map p

def GlowClean (d : Stored T A) (r : T.Region) {X Y : S} (δ : Mor (F X) (F Y)) : Prop :=
  ∀ p : Mor (Pocket.unit d r) (Pocket.unit d r),
    A.Commute δ (remoteScalar d r p)

namespace Stage

variable {x : Stage d r C I} {y : Stage d r D J}

lemma naked_scalar (x : Stage d r C I)
    (p : Mor (Pocket.unit d r) (Pocket.unit d r)) (i) :
    (x.run i (tUnit S)).hom ≫ₐ (x.view i).map (x.cast.map p) =
      A.wl _ (remoteScalar d r p) ≫ₐ (x.run i (tUnit S)).hom :=
  ((x.read i).natural p).symm

lemma run_first (x : Stage d r C I) (i) :
    F.map (tRUnit _).hom ≫ₐ (x.first i).hom = (x.run i (tUnit S)).hom := by
  change _ ≫ₐ (F.map (tRUnit _).inv ≫ₐ _) = _
  rw [← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq]

variable {m : Matinee x.seed y.seed}

lemma plays_of_clean
    (det : ∀ f g : Mor y.seed y.seed,
      (∀ j, (y.view j).map f = (y.view j).map g) → f = g)
    (h : ∀ j, ∃ i δ, Illuminates x y m i j δ ∧ GlowClean d r δ.hom) :
    Plays x y m := by
  intro p
  suffices e : m.atSeat.inv ≫ₐ m.play.map (x.cast.map p) ≫ₐ m.atSeat.hom =
      y.cast.map p by rw [Matinee.Sends, ← e, IsoA.hom_inv_seq]
  refine det _ _ fun j => ?_
  obtain ⟨i,δ,⟨c,hc⟩,cl⟩ := h j
  let test := (c.app x.seed).trans ((y.view j).iso m.atSeat)
  have t : (x.run i (tUnit S)).hom ≫ₐ test.hom =
      A.wr δ.hom _ ≫ₐ (y.run j (tUnit S)).hom := by
    change _ ≫ₐ ((c.app _).hom ≫ₐ (y.view j).map m.atSeat.hom) = _
    rw [hc, ← x.run_first, ← y.run_first, ← Mor.seq_assoc (A.wr _ _), A.wr_unit,
      Mor.seq_assoc, Mor.seq_assoc]
    exact congrArg (_ ≫ₐ ·) (IsoA.hom_inv_seq ..)
  have n (f) : (x.view i).map f ≫ₐ test.hom =
      test.hom ≫ₐ (y.view j).map (m.atSeat.inv ≫ₐ m.play.map f ≫ₐ m.atSeat.hom) := by
    rw [show test.hom = (c.app _).hom ≫ₐ (y.view j).map m.atSeat.hom from rfl,
      ← Mor.seq_assoc, c.natural, Mor.seq_assoc (c.app _).hom ((y.view j).map _),
      ← AF.map_seq, IsoA.hom_inv_seq, AF.map_seq, Mor.seq_assoc]
    rfl
  apply test.hom_isIso.cancel_left.mp
  apply (x.run i _).hom_isIso.cancel_left.mp
  rw [← n, ← Mor.seq_assoc, naked_scalar, Mor.seq_assoc, t,
    ← Mor.seq_assoc (A.wl _ _), ← (cl p).eq, Mor.seq_assoc,
    ← Mor.seq_assoc (x.run i _).hom, t, Mor.seq_assoc, naked_scalar]

end Stage

namespace Album

omit [Tensor S] in
/-- The naked comparison. -/
def Glows (u : Album F C I) (v : Album F D J)
    (a : Matinee u.seed v.seed) (i : I) (j : J)
    (δ : IsoA (F (u.wire i)) (F (v.wire j))) : Prop :=
  a.Displays (u.view i) (v.view j) ((u.read i).symm.trans (δ.trans (v.read j)))

section
omit [Tensor S]

variable {u : Album F C I} {v : Album F D J} {a : Matinee u.seed v.seed}
  {i : I} {j : J} {δ : IsoA (F (u.wire i)) (F (v.wire j))}

lemma Glows.back (g : u.Glows v a i j δ) {b : Matinee v.seed u.seed}
    (t : b.Returns a) :
    v.Glows u b j i δ.symm := by
  unfold Glows at *
  convert Matinee.Displays.back g t using 1
  apply IsoA.ext
  exact (Mor.seq_assoc ..).symm

variable {K : Type*} {R : TriCat.{0}} {w : Album F R K} {k : K}
  {b : Matinee v.seed w.seed} {ε : IsoA (F (v.wire j)) (F (w.wire k))}

lemma Glows.seq (g : u.Glows v a i j δ) (h : v.Glows w b j k ε) :
    u.Glows w (a.seq b) i k (δ.trans ε) := by
  unfold Glows at *
  convert Matinee.Displays.seq g h using 1
  apply IsoA.ext
  simp

end

open ActionA

namespace SetUp

variable [Abel S] [Measured S] [Abel E] [Measured E]
  {y : ActionA E S} {z : (regular S).ModData y F}
  {u : Album F C I} {v : Album F D J}
  (m : u.SetUp z d r) (n : v.SetUp z d r)

abbrev seated (a : Matinee u.seed v.seed) : Matinee m.stage.seed n.stage.seed :=
  ((Matinee.over m.chair).seq a).seq (Matinee.over n.chair.symm)

variable {a : Matinee u.seed v.seed}

private theorem balance {α : Ac} {A B C U V W : α}
    (a : IsoA A B) (b : IsoA B C) (c : IsoA U V) (e : IsoA V W)
    (δ : IsoA A U) :
    a.symm.trans (δ.trans c) =
      (b.trans ((a.trans b).symm.trans (δ.trans (c.trans e)))).trans e.symm := by
  apply IsoA.ext
  simp

set_option backward.isDefEq.respectTransparency.types false in
theorem illuminated {i j δ} (g : u.Glows v a i j δ) :
    m.stage.Illuminates n.stage (m.seated n a) i j δ := by
  have gm := Matinee.over_displays m.chair (u.view i)
  have gn := Matinee.over_displays n.chair.symm (v.view j)
  unfold Stage.Illuminates
  have gca (i : I) : (m.stage.first i).trans ((u.view i).iso m.chair) = u.read i :=
    IsoA.ext (m.chair_eq i)
  have gcb (j : J) : (n.stage.first j).trans ((v.view j).iso n.chair) = v.read j :=
    IsoA.ext (n.chair_eq j)
  change (m.seated n a).Displays (u.view i) (v.view j) _
  convert (gm.seq g).seq gn using 1
  rw [← gca, ← gcb]
  exact balance ..

theorem encore
    (h : ∀ j, ∃ i δ, u.Glows v a i j δ ∧ GlowClean d r δ.hom) :
    Nonempty (m.stage.Encore n.stage (m.seated n a)) := by
  refine Stage.Plays.encore (Stage.plays_of_clean ?_ ?_) m.shared.bank m.shared.gen
  · intro f g e
    exact n.ok.detects (a := tUnit S) (b := tUnit S) e
  · intro j
    obtain ⟨i,δ,g,k⟩ := h j
    exact ⟨_,_, illuminated m n g,k⟩

end SetUp
end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
