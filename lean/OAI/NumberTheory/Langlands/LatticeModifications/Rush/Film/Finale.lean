module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.After

/-!
# Film finale
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush

open Supply Travel Emission _root_.CategoryTheory Filter Topology
open scoped Ac

namespace Film
variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}

variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r : Face → ℝ}
  {i : R.Pad U}

/-- Eligibility to shoot. -/
abbrev Shot (q : Film l K S) (e : x.Buttons) (d : q.Dials) (s : ℕ → ℕ)
    (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U) (a : ℝ) :=
  k.Fires (X := V) (Y := fun _ => frame) e (d.finalButtons W) s (q.finalPatch T)
    (.id _) c F i (q.finalPad V F T) a

structure Finale (q : Film l K S) (β : TempoBand U) (γ : TempoBand (stage V))
    (e : x.Buttons) (d : q.Dials) (s : ℕ → ℕ)
    (A : R.Patch) (F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (r : Face → ℝ) : Prop where
  sunrise : x.Sunrise β e s A F
  active : q.Active γ d s F T W
  ignited : k.Ignited e (d.finalButtons W)
  lets : k.Lets β γ A (q.finalPatch T) F r
  rolls {t} : β.time t → γ.time (t.roll b)
  le {t} : β.time t → t.roll b ≤ finalTempo V

namespace Finale

variable (h : q.Finale β γ e d s A F T W k r)
include h

lemma crossing (ne : c.Nonempty) (sub : c ⊆ F) :
    k.Crossing β γ e (d.finalButtons W) s A (q.finalPatch T) c F r :=
  ⟨⟨h.sunrise,ne,sub⟩, ⟨h.active.sunrise,ne,sub⟩, h.ignited,h.lets⟩

lemma ramp (hi : A.Fits β c F i) : OnRamp b β γ A c F i :=
  ⟨hi,h.rolls hi.in_time⟩

lemma shot (ne : c.Nonempty) (hi : A.Fits β c F i) :
    q.Shot e d s c F T W k i (r c) :=
  let sub := hi.pal.1.trans hi.pal.2
  ⟨(h.crossing ne sub).delivers (h.ramp hi) (h.active.pad sub) (h.le hi.in_time),
    h.active.choir ne sub⟩

variable [Theme.GrowLaw] [CableKit]

lemma before (l : D.Law) {i' : R.Pad U} (ne : c.Nonempty)
    (hi : A.Fits β c F i) (hi' : A.Fits β c F i') (t : i.tempo ≤ i'.tempo) :
    D.walk x A c F i i' ≫ q.direct D c F T W k i' = q.direct D c F T W k i :=
  let sub := hi.pal.1.trans hi.pal.2
  (h.crossing ne sub).before l (h.ramp hi) (h.ramp hi') t
    (h.active.pad sub) (h.le hi'.in_time)

end Finale

namespace Shot

variable [Theme.GrowLaw] [CableKit] {a : ℝ}

lemma direct_passport (l : D.Law) (h : q.Shot e d s c F T W k i a) :
    (D.hub x c i).Passport (q.collection D V c F T W).book (.id _) a
      (q.direct D c F T W k i) :=
  h.passport l

lemma previous {L : Type} {Z : UFrame L} {H : Theme L} {z : Years K H}
    {t : z.Buttons} {b' : Z.Branch U} {k' : Shift z b' x}
    {m : Shift z (b'.trans b) (q.finalYears W)}
    {o : H.Pad Z} {n : R.Records} {u v : ℝ}
    (l : D.Law) (ch : k'.Chains k m)
    (el : k'.Air t e s c o.data n u)
    (h : q.Shot e d s c F T W k (o.roll b' n) a) (h' : q.Shot t d s c F T W m o v) :
    D.emit k' c o.data n ≫ q.direct D c F T W k (o.roll b' n) =
      q.direct D c F T W m o :=
  Shift.Fires.pre l ch el h h'

end Shot

end Film
end OAI.NumberTheory.Langlands.LatticeModifications.Rush
