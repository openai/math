module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Rows
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Enlarge
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Slab

/-!
# Naturality of enlargement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory

class EnlargeSquareLaw : Prop where
  emit [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type}
    {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {a' b' : y.Layouts} {f : U.Branch V} {p q s F m n r} :
    x.Growth U a b → y.Growth V a' b' →
    ∀ k : Shift x f y,
    (k.resize a a').Air p q s F m n r →
    (k.resize b b').Air p q s F m n r →
    ∀ c, CommSq
      ((bareDepot K c).emit (k.resize a a') F m n)
      (x.enlarge U a b c F m)
      (y.enlarge V a' b' c F n)
      ((bareDepot K c).emit (k.resize b b') F m n)
  echo [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type}
    {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
    {J : Type} {V : UFrame J} {f : V.Reindex U} {p s F m} :
    x.Growth U a b →
    (x.resize a).Again f p s F m →
    (x.resize b).Again f p s F m →
    ∀ c, CommSq
      ((bareDepot K c).echo (x.resize a) f F m)
      (x.enlarge U a b c F m)
      ((x.pull f).enlarge V (a.pull f) (b.pull f) c F (m.pull f))
      ((bareDepot K c).echo (x.resize b) f F m)
  scan [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type}
    {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {π : (W.bind Z).Reindex U} {p s F m} :
    x.Growth U a b →
    (x.resize a).Choir π p s F m →
    (x.resize b).Choir π p s F m →
    ∀ c, Lab.Slab W
      ((bareDepot K c).crowd (x.resize a) π F m).A
      ((bareDepot K c).crowd (x.resize b) π F m).A
      (x.enlarge U a b c F m)
      ((bareDepot K c).scan (x.resize a) π F m)
      ((bareDepot K c).scan (x.resize b) π F m)
      (fun i => (x.pull (π.piece i)).enlarge (Z i)
        (a.pull (π.piece i)) (b.pull (π.piece i)) c F (m.pull (π.piece i)))

alias Years.Growth.echo := EnlargeSquareLaw.echo
alias Years.Growth.emit := EnlargeSquareLaw.emit
alias Years.Growth.scan := EnlargeSquareLaw.scan

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
