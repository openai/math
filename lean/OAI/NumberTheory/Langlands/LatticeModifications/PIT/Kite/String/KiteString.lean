module

public import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # Four isomorphisms -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

namespace Kite

variable {C : Ac}

/-- Four isomorphisms making a kite. -/
structure String (A B M L R : C) where
  la : IsoA A L
  lm : IsoA M L
  rb : IsoA B R
  rm : IsoA M R

namespace String
variable {a b m l r : C} (x : String a b m l r)

def iso := x.la.trans (x.lm.symm.trans (x.rm.trans x.rb.symm))

theorem hom :
    x.iso.hom = x.la.hom ≫ₐ x.lm.inv ≫ₐ x.rm.hom ≫ₐ x.rb.inv := rfl

variable {a' b' m' l' r' : C} (y : String a' b' m' l' r')

private theorem turn {a b c d : C} (f : IsoA a b) (g : IsoA c d)
    (u : Mor a c) (v : Mor b d) (h : u ≫ₐ g.hom = f.hom ≫ₐ v) :
    v ≫ₐ g.inv = f.inv ≫ₐ u := by
  rw [g.seq_hom_eq_iff] at h
  rw [h,Mor.seq_assoc]
  simp

private theorem chain {a b c d e f : C} {u : Mor a d} {v : Mor b e} {w : Mor c f}
    {g : Mor a b} {h : Mor d e} {i : Mor b c} {j : Mor e f}
    (p : u ≫ₐ h = g ≫ₐ v) (q : v ≫ₐ j = i ≫ₐ w) :
    u ≫ₐ h ≫ₐ j = (g ≫ₐ i) ≫ₐ w := by
  rw [← Mor.seq_assoc,p,Mor.seq_assoc,q,Mor.seq_assoc]

theorem natural (a : Mor a a') (b : Mor b b') (m : Mor m m') (l : Mor l l') (r : Mor r r')
    (A : a ≫ₐ y.la.hom = x.la.hom ≫ₐ l) (B : m ≫ₐ y.lm.hom = x.lm.hom ≫ₐ l)
    (E : b ≫ₐ y.rb.hom = x.rb.hom ≫ₐ r) (F : m ≫ₐ y.rm.hom = x.rm.hom ≫ₐ r) :
    a ≫ₐ y.iso.hom = x.iso.hom ≫ₐ b :=
  chain A (chain (turn _ _ _ _ B) (chain F (turn _ _ _ _ E)))



variable [Abel C]

private theorem turn_push {a b : C} {S : Sb a} {T : Sb b} {f : IsoA a b}
    (h : f.hom.push S = T) : f.inv.push T = S := by
  rw [← h,← Mor.seq_push,f.hom_inv,Mor.aid_push]

theorem push (a : Sb a) (b : Sb b) (m : Sb m) (l : Sb l) (r : Sb r)
    (A : x.la.hom.push a = l) (B : x.lm.hom.push m = l)
    (E : x.rb.hom.push b = r) (F : x.rm.hom.push m = r) :
    x.iso.hom.push a = b := by
  rw [hom,Mor.seq_push,Mor.seq_push,Mor.seq_push,A,turn_push B,F,turn_push E]

end String
end Kite
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
