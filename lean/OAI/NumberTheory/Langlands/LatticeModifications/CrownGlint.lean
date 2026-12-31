module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mates
public import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kollege
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Sewing
import OAI.NumberTheory.Langlands.LatticeModifications.RattleActual
import OAI.NumberTheory.Langlands.LatticeModifications.CrownSwing

/-! Rattle price normalization and tied string identification. Sewing from a partnered header. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

namespace Crown

variable {H : D.Header k.opens} (align : k.Aligned H)
variable {q : Kollege} (sound : q.Sound (l.roster I)) (accept : q.accept _ _ H)
variable {k}

include align in
theorem Aligned.blue (X : D.Rig) (hx : k.on X) (w) :
    (k.dye X hx).strip g.top w = H.right X.cell ((align.active X).mp hx)
      (w ∘ (D.rattle k.opens).perm) := by
  rw [align.color]
  exact H.strip_blue ..

include sound accept

theorem strings_of_tied {z} (fit : D.Fits z) (x : g.Sites z)
    (y : (g.scene g.top z).Framed)
    (h : (D.rattle k.opens).Tied (Rise.strings g.base x) y.strings) :
    y.strings = Rise.strings g.top x := by
  have act : D.A.Active (g.scene g.base z) D.stamp.t := D.stamp.active _ _ _ _ fit
  exact Shape.Rattle.tied_unique
    (fun j => (D.rattle_tag k.opens z j).symm)
    (sound.separated accept act) h (D.rattle_tied k.opens x)

end Crown

theorem Census.Mates.sewing {c : Census} {q : Kollege}
    (h : c.Mates q) (sound : ∀ R, q.Sound R)
    (screen : ∀ R, ScreenAPI R) : c.Sewing where
  sewn {_F} _ _ {_S _p l I} _ _ {g D k} eligible X _ n hn := by
    let := screen (l.roster I)
    obtain ⟨H,ah,align⟩ := h eligible
    obtain ⟨m,hm⟩ := (sound _).threads ah n hn
    obtain ⟨Z,hz,hge⟩ := align.valid.toValid.rig k.epoch.body (max n m)
    obtain ⟨Y,hx,⟨j⟩⟩ := k.epoch.armed.upper X Z
    have ge := max_le_iff.mp (hge.trans (ENat.natCast_le_natCast.mp j.map.layer.le))
    have yh := hz.next j.cell
    have yk := (align.active Y).mpr yh
    obtain ⟨b,v,tr⟩ := hm _ yh ge.2
    refine ⟨Y,hx,yk,ge.1,b,?_,?_⟩
    · have e := funext (align.blue Y yk)
      rw [e]
      exact v
    · intro z fit x y e d t arr
      have act : D.A.Active (g.scene g.base z) D.stamp.t := D.stamp.active _ _ _ _ fit
      obtain ⟨y',tie,b'⟩ := tr.arrived y act
        (fun j => (D.rattle_tag k.opens z j).symm) arr
      rw [e] at tie
      exact ⟨y', Crown.strings_of_tied (k := k) (sound _) ah fit x y' tie, b'⟩

end OAI.NumberTheory.Langlands.LatticeModifications
