module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Focus
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Visibility
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VEcho
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Totem
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


open Rain

def Badge.trained (b : Badge S A) : Badge (S.arrow Set.univ) A where
  data := (S.aim _ ⊤).app b.data
  g i := b.g i.1
  mark i := b.mark i.1

private def untrain (b : Badge (S.arrow Set.univ) A) : Badge S A where
  data i := b.data ⟨i,trivial⟩
  g i := b.g ⟨i,trivial⟩
  mark i := b.mark ⟨i,trivial⟩

namespace Eon.Valid
local notation "S'" => S.arrow Set.univ
variable {a m : ℕ} {q : Eon} (h : q.Valid (S.arrow Set.univ) a)
variable [PerfectRing A R.p]

private lemma trained_pb {b : Badge S A} :
    S.PoleBound b.pole a ↔ (S').PoleBound b.trained.pole a := by
  rw [poleBound_iff,poleBound_iff]
  exact ⟨fun pb i => pb i.1,fun pb i => pb ⟨i,trivial⟩⟩

private lemma cleared {d : h.sign A} {b : Badge (S') A} (w : b.Seals d) :
    (S').PoleBound b.pole a := by
  rw [w.pole]
  intro i
  exact ((((S').target ..).app d).1 i).2

private lemma locate {b : Badge S A} {z : h.brooch.Z A}
    (w : b.trained.Seals z.1.1) :
    b.low q.l = h.brooch.f.app z :=
  funext fun i => congrFun (w.low.trans z.2) ⟨i,trivial⟩

private lemma clear_close [(S').Tidy] (snug : q.Snug (S') a m)
    {b b' : Badge S A} {z : h.brooch.Z A}
    (w : b.trained.Seals z.1.1) (w' : b'.trained.Seals z.1.1) :
    ∃ u k, b' = b.act u k ∧ Actor.lower (m:=m) le_top u = 1 := by
  obtain ⟨u,k,e,t⟩ := snug.close (h.cleared w) (w.slip.trans w'.slip.symm)
    (w.low.trans w'.low.symm)
  exact ⟨fun i => u ⟨i,trivial⟩, fun i => k ⟨i,trivial⟩,
    congrArg untrain e, funext fun i => congrFun t ⟨i,trivial⟩⟩

variable [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]

private lemma clear_lift (z : h.brooch.Z A) :
    WithCover (R:=R) (fun _ _ φ =>
      ∃ b : Badge S _, b.trained.Seals (h.brooch.Z.map φ z).1.1) := by
  obtain ⟨x,r⟩ := (S').climb le_top z.1.1.1.2
  obtain ⟨B,k,φ,f,s,b,w,_⟩ := (S').cover_lease h.fits h.sign_safe x z.1.1 r
  exact ⟨B,k,φ,f,s,untrain b,w⟩

lemma focused [(S').Tidy] (snug : q.Snug (S') a m) :
    Nonempty (h.brooch.Focus a m) := by
  exact ⟨{
    aligns b z := b.trained.Seals z.1.1
    low := h.locate
    rel := fun {P b z} w => ⟨h.locate w,b.trained,rfl,w⟩
    map φ := fun w => w.map φ
    total b := by
      rw [trained_pb]
      refine ⟨fun ⟨_,w⟩ => h.cleared w,fun pb => ?_⟩
      obtain ⟨d,w⟩ := h.totem_point _ pb
      exact ⟨⟨(d,b.low q.l),w.low.symm⟩,w⟩
    unique w w' :=
      Subtype.ext (Prod.ext
        (w.ext w' (app_injective _ (w.pole.symm.trans w'.pole)))
        ((h.locate w).symm.trans (h.locate w')))
    lift z := h.clear_lift z
    act w u hu := w.act h.sign_safe _ (hu.aim _)
    close := h.clear_close snug }⟩

end Eon.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
