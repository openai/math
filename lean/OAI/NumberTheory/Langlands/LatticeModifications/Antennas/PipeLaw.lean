module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Music
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Whistle
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.LensLeg.LensRing
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-! # Lens music -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe
open scoped Ac


namespace LensLeg

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J} {n : T.Records}
    {π : U.Branch V} {P : Projector (x.lot U F m) (y.lot V F n) π}
    {α : house x U F m ⟶ house y V F n}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable (g : LensLeg P α) (l : LensDial P d s) {u : P.Band} (z : l.Match u)
variable (k : Whistle x U F m l.left) (k' : Whistle y V F n l.right)

abbrev pole : Pole x U F m d s g.common := ⟨l.src,g.left⟩
abbrev echo : Pole y V F n d s g.common := ⟨l.tgt,g.right⟩

/-- Middle fee across lens (takes `ok` evidence). -/
abbrev midway (v : g.wing.core.Obj) (t : σ → ℚ) :=
  (((z.stamp.mul (u.seed v.val)).mul (Ribbon.tick z (bundle d t))).place g.plug)

abbrev Matches (v : g.wing.core.Obj)
    (i : (g.pole l).rate (g.wing.left.obj v).val ≅ (g.echo l).rate (g.wing.right v).val) :=
  ∀ᶠ t in atTop, ∀ h,
    Germs.rep i.hom t = (g.pole l).blit k (g.wing.left.obj v).val t ≫ₐ
      ((g.midway l z v t).total h).hom ≫ₐ
      (g.echo l).echo k' (g.wing.right v).val t

/-- Allow lens wing tolls with both kicks. -/
inductive Chime :
    ∀ v w, ((g.pole l).rate v ≅ (g.echo l).rate w) → Prop where
  | hear (v : g.wing.core.Obj) (i) (h : g.Matches l z k k' v i) :
    Chime (g.wing.left.obj v).val (g.wing.right v).val i

abbrev beat : Beat (g.pole l) (g.echo l) := g.Chime l z k k'

/-- The chamber relation includes a full family of carriers. -/
def Allows (c : Carriers α) : Prop :=
  ∃ i : g.wing.Carries ((pos x U F m).post α.h) (pos y V F n),
    ∀ v, c (g.wing.left.obj v) (g.wing.right v) (i.iso v)

lemma allows (g : LensLeg P α) : g.Allows (fun _ _ _ => True) :=
  ⟨g.crosses.carries.some,fun _ => trivial⟩

end LensLeg

class PipeLaw : Prop where
  music {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J} {n : T.Records}
    {π : U.Branch V} {P : Projector (x.lot U F m) (y.lot V F n) π}
    {α : house x U F m ⟶ house y V F n}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
    (g : LensLeg P α) (l : LensDial P d s) {u : P.Band} (z : l.Match u)
    (k : Whistle x U F m l.left) (k' : Whistle y V F n l.right)
    {p q t} {c : Carriers α} :
    x.Grown U p t F m → y.Grown V q t F n → Sunny s →
    k.ok → k'.ok → g.Allows c → Music α c (g.beat l z k k')

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
