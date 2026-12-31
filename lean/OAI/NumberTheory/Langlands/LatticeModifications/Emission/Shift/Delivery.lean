module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Festival

/-!
# Eligibility to deliver
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}

namespace Shift

def Delivers (k : Shift x b y) (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ)
    (B : T.Patch) (g F : Face) (i : S.Pad U) (j : T.Pad V) (a : ℝ) : Prop :=
  ∃ β γ A r, k.Crossing β γ p q s A B g F r ∧
    OnRamp b β γ A g F i ∧ B.Fits γ g F j ∧ i.tempo.roll b ≤ j.tempo ∧ r g = a

variable {i : S.Pad U} {j : T.Pad V} {a : ℝ} {r : Face → ℝ}

lemma Crossing.delivers (c : k.Crossing β γ p q s A B g F r)
    (u : OnRamp b β γ A g F i) (v : B.Fits γ g F j) (t : i.tempo.roll b ≤ j.tempo) :
    k.Delivers p q s B g F i j (r g) :=
  ⟨_,_,_,_, c,u,v,t,rfl⟩

namespace Delivers
variable (h : k.Delivers p q s B g F i j a)
include h

lemma src : x.Grown U p s g i.data :=
  let ⟨_,_,_,_, c,u,_,_,_⟩ := h
  c.left.grown u.fits

lemma tgt : y.Grown V q s g j.data :=
  let ⟨_,_,_,_, c,_,v,_,_⟩ := h
  c.right.grown v

lemma air {n} (d : k.Boarded B i n) :
    k.Air p q s g i.data n a :=
  let ⟨_,_,_,_, c,u,_,_,e⟩ := h
  e ▸ c.air u d

structure Rampart (y : Years K T) (q : y.Buttons) (s : ℕ → ℕ) (B : T.Patch) (g F : Face)
    (t : Tempo V) (j : T.Pad V) (γ : TempoBand V) : Prop where
  ground : y.Ground γ q s B g F
  fits : B.Fits γ g F j
  time : γ.time t
  le : t ≤ j.tempo

lemma wall : ∃ γ, Rampart y q s B g F (i.tempo.roll b) j γ :=
  let ⟨_,_,_,_, c,u,v,t,_⟩ := h
  ⟨_,c.right,v,u.time,t⟩

lemma fits {n} (d : k.Boarded B i n) (w : Rampart y q s B g F (i.tempo.roll b) j γ) :
    B.Fits γ g F (i.roll b n) :=
  let ⟨_,_,_,_, _,u,_,_,_⟩ := h
  Theme.Patch.fits u.fits.pal w.time d.ok

variable [CableKit]
lemma board : k.Boarded B i (k.board B i) :=
  let ⟨_,_,_,_, c,u,_,_,_⟩ := h
  c.board u.fits

variable [Theme.GrowLaw]
lemma eq (l : D.Law) {n} (d : k.Boarded B i n) :
    D.dispatch k B g F i j =
      D.emit k g i.data n ≫ D.walk y B g F (i.roll b n) j :=
  let ⟨_,_,_,_, c,u,v,t,_⟩ := h
  (c.channel l.toBasicLaw).eq u d v t

lemma passport (l : D.Law) :
    (D.hub x g i).Passport (D.hub y g j) (.id _) a (D.dispatch k B g F i j) :=
  let ⟨_,_,_,_, c,u,v,t,e⟩ := h
  e ▸ c.passport l.toBasicLaw u v t

end Delivers

variable [Theme.GrowLaw] [CableKit]

lemma Delivers.pre {L : Type} {W : UFrame L} {R : Theme L} {z : Years K R}
    {t : z.Buttons} {c : V.Branch W} {k' : Shift y c z} {m : Shift x (b.trans c) z}
    {C : R.Patch} {o : R.Pad W} {n : T.Records} {a u v : ℝ}
    (l : D.Law) (ch : k.Chains k' m)
    (e : k.Air p q s g i.data n a)
    (h : k'.Delivers q t s C g F (i.roll b n) o u) (h' : m.Delivers p t s C g F i o v) :
    D.emit k g i.data n ≫ D.dispatch k' C g F (i.roll b n) o =
      D.dispatch m C g F i o := by
  have d := h.board
  have d' : m.Boarded C i _ := ⟨d.ok, ch.links e.links d.links⟩
  rw [h.eq l d, h'.eq l d', ← Category.assoc, l.chain.comp ch e (h.air d) (h'.air d')]
  rfl

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
