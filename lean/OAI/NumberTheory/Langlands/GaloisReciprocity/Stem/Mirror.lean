module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Stem
open ArithmeticIntersections Arith OrderDual
open scoped Ac

variable {E R : Arith} {r : Reversal E R}
  {A B : E.Bundle} {X Y Z : R.Bundle}

/-- Identify a bundle on one side of a reversal with one on the other. -/
structure Mirror (r : Reversal E R) (A : E.Bundle) (X : R.Bundle) where
  iso : IsoA X.obj (r.bundle A).obj

namespace Mirror

variable (m : Mirror r A X) (n : Mirror r B Y)

def refl (r : Reversal E R) (A : E.Bundle) : Mirror r A (r.bundle A) :=
  ⟨.refl _⟩

def bounce (r : Reversal E R) (X : R.Bundle) : Mirror r (r.symm.bundle X) X :=
  ⟨r.symm.bounceBundle X⟩

def move (e : IsoA Z.obj X.obj) : Mirror r A Z := ⟨e.trans m.iso⟩

def gen : IsoA X.gen (r.bundle A).gen := X.mapIso _ m.iso

include m in
theorem rank : A.rank = X.rank :=
  (r.rank A.gen).symm.trans (R.rank_iso m.gen).symm

def Agrees (f : Mor A.obj B.obj) (g : Mor Y.obj X.obj) : Prop :=
  g ≫ₐ m.iso.hom = n.iso.hom ≫ₐ r.map A B f

theorem agrees_id : m.Agrees m (aid _) (aid _) := by rw [Agrees, r.map_aid]; simp

theorem agrees_refl (f : Mor A.obj B.obj) :
    (refl r A).Agrees (refl r B) f (r.map _ _ f) := by simp [Agrees,refl]

def cut : A.Cut ≃o X.Cutᵒᵈ :=
  (r.cutEquiv _).trans m.gen.sub.symm.dual

theorem forward (a : A.Cut) : (m.cut a).ofDual = m.gen.hom.pull (r.cut a) := rfl

theorem d_cut (a : A.Cut) :
    X.d (m.cut a).ofDual = A.d a - ↑A.deg := by
  rw [m.forward, m.gen.pull_eq_push, ← r.d_cut]
  exact (r.bundle A).d_push X
    ((r.bundle A).satMono_of_isIso X m.iso.inv_isIso) (r.cut a)

theorem refl_cut (a : A.Cut) : ((refl r A).cut a).ofDual = r.cut a := by
  rw [forward]
  change ((r.bundle A).map _ (aid _)).pull _ = _
  rw [Bundle.map_aid, Mor.aid_pull]

theorem move_cut (e : IsoA Z.obj X.obj) (a : A.Cut) :
    ((m.move e).cut a).ofDual = (Z.map X e.hom).pull (m.cut a).ofDual := by
  rw [forward, forward, ← Mor.seq_pull]
  change (Z.map _ (e.hom ≫ₐ _)).pull _ = _
  rw [Bundle.map_seq _ X]
  rfl

theorem bounce_cut (x : X.Cut) :
    ((bounce r X).cut (r.symm.cut x)).ofDual = x := by
  rw [forward]
  change (X.map _ (r.symm.bounceBundle X).hom).pull
    (r.symm.symm.cut (r.symm.cut x)) = x
  rw [r.symm.map_bounceBundle_hom, r.symm.symm_cut_cut,
    (r.symm.bounce _).hom_monic.pull_push]

theorem length_cut (a : A.Cut) :
    rk (m.cut a).ofDual = X.rank - rk a := by
  rw [forward, m.gen.pull_eq_push, Sb.rk_eq,
    Length.sb_push_monic _ m.gen.inv_monic, ← m.rank]
  exact r.rank_cut a

theorem rk_cut (a : A.Cut) : rk (m.cut a) = rk a := by
  change rk (toDual (m.cut a).ofDual) = _
  rw [rk_toDual, Ranked.dualOffset_eq, Sb.rk_bot, Sb.rk_top, m.length_cut]
  change 0 + X.rank - (X.rank - rk a) = rk a
  ring

variable {m n} {f : Mor A.obj B.obj} {g : Mor Y.obj X.obj}

theorem Agrees.generic (h : m.Agrees n f g) :
    Y.map X g ≫ₐ m.gen.hom = n.gen.hom ≫ₐ r.g.map (A.map B f) := by
  have he := congrArg (Y.map (r.bundle A)) h
  rw [Bundle.map_seq _ X, Bundle.map_seq _ (r.bundle B), r.map_map] at he
  exact he

theorem Agrees.cut_push (h : m.Agrees n f g) (a : A.Cut) :
    (n.cut ((A.map B f).push a)).ofDual = (Y.map X g).pull (m.cut a).ofDual := by
  rw [forward, forward, r.cut_push, ← Mor.seq_pull, ← Mor.seq_pull, h.generic]

theorem Agrees.move (h : m.Agrees n f g) {Z W : R.Bundle}
    (e : IsoA Z.obj X.obj) (d : IsoA W.obj Y.obj)
    {k : Mor W.obj Z.obj} (hk : k ≫ₐ e.hom = d.hom ≫ₐ g) :
    (m.move e).Agrees (n.move d) f k := by
  change k ≫ₐ e.hom ≫ₐ m.iso.hom = (d.hom ≫ₐ n.iso.hom) ≫ₐ r.map A B f
  rw [← Mor.seq_assoc, hk, Mor.seq_assoc, h, Mor.seq_assoc]

section
variable (m n)

theorem unique_agrees (g : Mor Y.obj X.obj) :
    ∃! f, m.Agrees n f g := by
  have h (f) : m.Agrees n f g ↔ r.map A B f = n.iso.inv ≫ₐ g ≫ₐ m.iso.hom := by
    rw [Agrees, ← n.iso.hom_isIso.cancel_left,
      IsoA.hom_inv_seq, eq_comm]
  obtain ⟨f, hf⟩ := r.map_surjective A B (n.iso.inv ≫ₐ g ≫ₐ m.iso.hom)
  exact ⟨f, (h f).mpr hf, fun f' h' =>
    r.map_injective A B (((h f').mp h').trans hf.symm)⟩

/-- Lift any arrow through the mirrors. -/
def lift (g : Mor Y.obj X.obj) : Mor A.obj B.obj := (m.unique_agrees n g).exists.choose

theorem agrees_lift (g : Mor Y.obj X.obj) :
    m.Agrees n (m.lift n g) g := (m.unique_agrees n g).exists.choose_spec

end

theorem Agrees.lift (h : m.Agrees n f g) : m.lift n g = f :=
  (m.unique_agrees n g).unique (m.agrees_lift n g) h

theorem lift_id (m : Mirror r A X) : m.lift m (aid _) = aid _ :=
  m.agrees_id.lift

theorem Agrees.seq {C : E.Bundle} {o : Mirror r C Z}
    {i : Mor B.obj C.obj} {j : Mor Z.obj Y.obj}
    (h : m.Agrees n f g) (k : n.Agrees o i j) :
    m.Agrees o (f ≫ₐ i) (j ≫ₐ g) := by
  rw [Agrees, r.map_seq A B C, Mor.seq_assoc, h, ← Mor.seq_assoc, k, Mor.seq_assoc]

theorem lift_seq {C : E.Bundle} (m : Mirror r A X) (n : Mirror r B Y) (o : Mirror r C Z)
    (j : Mor Z.obj Y.obj) (g : Mor Y.obj X.obj) :
    m.lift o (j ≫ₐ g) = m.lift n g ≫ₐ n.lift o j :=
  ((m.agrees_lift n g).seq (n.agrees_lift o j)).lift

def liftIso (m : Mirror r A X) (n : Mirror r B Y) (i : IsoA Y.obj X.obj) :
    IsoA A.obj B.obj where
  hom := m.lift n i.hom
  inv := n.lift m i.inv
  hom_inv := by rw [← lift_seq, i.inv_hom, lift_id]
  inv_hom := by rw [← lift_seq, i.hom_inv, lift_id]

end Mirror
end Stem
end OAI.NumberTheory.Langlands.GaloisReciprocity
