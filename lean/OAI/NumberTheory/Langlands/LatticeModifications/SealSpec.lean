module

public import OAI.NumberTheory.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.Price.HalfComplete
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.DG.DGSeq

/-! # Specification of the universal sealing construction -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG Filter Topology

namespace Seal

/-- Completeness profile needed to seal. -/
structure Mode.Complete (m : Mode) {C : TriCat.{0}} (P : Price C) : Prop where
  direct : m.up → P.DirectComplete
  inverse : m.down → P.InverseComplete

variable {B : SealBase} (s : Seal B) (m : Mode)
  {D E : DGCat.{0}}

/-- Preserve null summits, so also the universal property of apexes of summits. -/
structure Echo (F : Enh s.S D) : Prop where
  up (allow : m.up) (i : B.I) (x : Diag seq s.S) :
    (s.price i).DirectSummit x.ob x.step →
    Tendsto (fun n => (s.price i).mass (x.ob n)) atTop (𝓝 0) →
    seq.IsNull (F.comp x)
  down (allow : m.down) (i : B.I) (x : Diag twr s.S) :
    (s.price i).InverseSummit x.ob x.back →
    Tendsto (fun n => (s.price i).mass (x.ob n)) atTop (𝓝 0) →
    twr.IsNull (F.comp x)

/-- Orthogonality condition ensuring control of mapping spaces. -/
def Orth (F G : Enh s.S D) : Prop :=
  ∀ (i : B.I) ⦃p X Y⦄, (s.price i).High p X → (s.price i).Low p Y →
    ∀ f : F.ob X ⟶ G.ob Y, f = 0

/-- Admits a colimit after applying p, via a lifted cocone. -/
def SeesUp (p : Enh D E) (x : Diag seq D) : Prop :=
  ∃ y z f g, (seq ⤇ D).Tri (X := x) (Y := y) (T := z) f g ∧ seq.IsConst y ∧ seq.IsNull (p.comp z)


/-- Admits a limit after applying p, via a lifted cone.
Here z is taken as cofiber rather than fiber. -/
def SeesDown (p : Enh D E) (x : Diag twr D) : Prop :=
  ∃ y z f g, (twr ⤇ D).Tri (X := y) (Y := x) (T := z) f g ∧
    twr.IsConst y ∧ twr.IsNull (p.comp z)

/-- Hypotheses for lifting F along p. -/
structure Ready (p : Enh D E) (F : Enh s.S E) : Prop where
  conservative : p.h.ReflectsIsomorphisms
  echo : s.Echo m F
  cuts (i : B.I) ⦃X Y Z c⦄ (f : X ⟶ Y) (g : Y ⟶ Z) :
    s.S.Tri f g → (s.price i).High c X → (s.price i).Low c Z →
    ∀ (y : D.Obj) (e : p.ob y ≅ F.ob Y),
      ∃ (x : D.Obj) (u : x ⟶ y) (d : p.ob x ≅ F.ob X),
        p.h.map u ≫ e.hom = d.hom ≫ F.h.map f
  up (allow : m.up) (i : B.I) (X : Diag seq s.S) :
    (s.price i).DirectSummit X.ob X.step →
    ∀ x, Nonempty (p.comp x ≅ F.comp X) → SeesUp p x
  down (allow : m.down) (i : B.I) (X : Diag twr s.S) :
    (s.price i).InverseSummit X.ob X.back →
    ∀ x, Nonempty (p.comp x ≅ F.comp X) → SeesDown p x


/-- Restriction to generators on homotopy categories. -/
abbrev restrict (D : DGCat.{0}) : Enh s.S D ⥤ Diag B.K D := (s.gen.pre D).h

/-- Universal property. -/
structure Spec : Prop where
  agreement : Nonempty (s.test.comp s.gen ≅ B.eval)
  conservative : s.test.h.ReflectsIsomorphisms
  display (i : B.I) : (s.price i).Display (B.price i) s.test.h
  complete (i : B.I) : m.Complete (s.price i)
  lift {D E : DGCat.{0}} [Stable D] [Stable E] {p : Enh D E} {F : Enh s.S E}
      {k : Diag B.K D} (ready : s.Ready m p F) (given : Nonempty (p.comp k ≅ F.comp s.gen)) :
    ∃ G : Enh s.S D, Nonempty (p.comp G ≅ F) ∧ Nonempty (G.comp s.gen ≅ k)
  bijective {D : DGCat.{0}} [Stable D] {F G : Enh s.S D}
      (a : s.Echo m F) (b : s.Echo m G) (o : s.Orth F G) :
    Function.Bijective (fun u : F ⟶ G => (s.restrict D).map u)

end Seal

/-- Existence of sealings. -/
class SealLaw : Prop where
  exists_spec (B : SealBase) (m : Seal.Mode) :
    (∀ i, m.Complete (B.price i)) → ∃ s : Seal B, s.Spec m

namespace SealBase

variable (B : SealBase)
open Classical in
/-- Chosen sealing. Its universal property holds subject to completeness. -/
def envelope (m : Seal.Mode) : Seal B :=
  if h : ∃ s : Seal B, s.Spec m then h.choose
  else { S := B.T, gen := B.eval, test := B.T.eta, price := B.price }


theorem spec [SealLaw] {m} (h : ∀ i, Seal.Mode.Complete m (B.price i)) :
    (B.envelope m).Spec m := by
  rw [envelope, dite_eq_left (SealLaw.exists_spec B m h)]
  exact (SealLaw.exists_spec B m h).choose_spec

end SealBase

end OAI.NumberTheory.Langlands.LatticeModifications
