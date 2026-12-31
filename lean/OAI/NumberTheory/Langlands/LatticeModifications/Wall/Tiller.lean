module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PorticoShift

/-!
# Perturbed-arrow certificate for a portico

At nominal tags a portico has a groupoid map defined on all rings of definition, not just
on the special fibre. For the trait interpretation we also want this at actual tags with
exterior errors, still using the **same** charts and raw maps.

`Tiller` captures the raw target part plus functoriality. Its relation between actors is
single-valued (on fitted sources), natural and multiplicative. It is required to agree
with the published groupoid map at nominal inputs; this also gives special compatibility
as positive-order errors do not change zero tags. `run` gives existence and equivariance
to raw at any allowed perturbed source (applying the prescribed arrow's target tag).
Target models may themselves have extra blowups; lifting to a perturbed actor relation
on these models uses flex lifts and determination from special and away-from-zero.

`derivative` expresses propagation through pre-refinement and lowering the raw target;
it exposes the witness formula for the actor, since the deployment statement may need
the **specific** (e.g. exchange pitch) actor, not just some homomorphism.

No domain, DVR or finite-type hypothesis in the certificate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape _root_.CategoryTheory AG

variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'} {N : Precision S}
  {O : Layer S} {O' : Layer S'} {X : Model O T} {Y : Model O' T'}
  {U : Space R.k} {f : U ⟶ X.space} {A : R.Alg}

namespace Model.FlexLift

def Stirs (s : X.FlexLift N) (q : S.inputs A) (x y : X.space A)
    (a : S.Actor O.level A) : Prop :=
  ∃ e h, q = T.adjust N (X.flexBase.app x) e ∧ s.lift x e a h = y

end Model.FlexLift

def Layer.Drives (O : Layer S) (q : S.inputs A) (x y : O.space A)
    (a : S.Actor O.level A) : Prop :=
  ∃ h hq, O.lift q a x h hq = y

lemma Model.FlexLift.Stirs.drives {s : X.FlexLift N} {q : S.inputs A} {x y a}
    (h : s.Stirs q x y a) : O.Drives q (X.map.app x) (X.map.app y) a := by
  obtain ⟨e,h,rfl,rfl⟩ := h
  exact ⟨_, _, (s.over x e a h).symm⟩

namespace Portico

def Reaches (P : Portico X Y f) (q' : S'.inputs A) (u v : U A)
    (b : S'.Actor O'.level A) : Prop :=
  O'.Drives q' (Y.map.app (P.tgt.app u)) (Y.map.app (P.tgt.app v)) b

structure Tiller (P : Portico X Y f) (I : S.inputs ⟶ S'.inputs) (s : X.FlexLift N) where
  rel {A : _} (q : S.inputs A) (u v : U A)
    (a : S.Actor O.level A) (b : S'.Actor O'.level A) : Prop
  unique {A : _} {q : S.inputs A} {u v a b c} :
    rel q u v a b → rel q u v a c → a.Fits q → b = c
  natural {A B : _} (g : A ⟶ B) {q u v a b} :
    rel q u v a b →
    rel (S.inputs.map g q) (U.map g u) (U.map g v) (Actor.map g a) (Actor.map g b)
  comp {A : _} {q : S.inputs A} {u v w a b c d} :
    rel q u v a b → rel q v w c d → rel q u w (c*a) (d*b)
  nominal {A : _} (e : (X.gd.restrict f).arr A) :
    rel (T.input.app (X.flexBase.app (f.app e.left))) e.left e.right e.val.actor
      (P.map.arr.app e).actor
  run {A : _} {q : S.inputs A} {u v a} :
    s.Stirs q (f.app u) (f.app v) a →
    ∃ b, rel q u v a b ∧ P.Reaches (I.app q) u v b

namespace Tiller

variable {I : S.inputs ⟶ S'.inputs} {P : Portico X Y f} {s : X.FlexLift N}
  (t : P.Tiller I s)

lemma reaches {q : S.inputs A} {u v a b}
    (h : t.rel q u v a b)
    (k : s.Stirs q (f.app u) (f.app v) a) :
    P.Reaches (I.app q) u v b := by
  obtain ⟨c,hc,hc'⟩ := t.run k
  obtain ⟨ha,_⟩ := k.drives
  rwa [t.unique h hc ha]

variable {H : Layer S} {H' : Layer S'} {X' : Model H T} {Y' : Model H' T'}
  {V : Space R.k} {f' : V ⟶ X'.space}

variable (σ : Shift X' f' X f) (i : (H'.level : ℕ∞) ≤ O'.level)
/-- Pulled relation (literal relation of the derivative). -/
def induces (q : S.inputs A) (u v : V A) (a : S.Actor H.level A)
    (c : S'.Actor H'.level A) : Prop :=
  ∃ b, t.rel q (σ.via.app u) (σ.via.app v) (Actor.lower σ.equivariant.le a) b ∧
    Actor.lower i b = c

/-- Propagate the tiller along a shift, allowing simultaneous decrease in the right
level. Inputs:
* `slip`: the shift takes flex movements to flex movements;
* `reach`: raw right movements project to raw right movements;
* `arrow`: nominal actor formula. -/
def derivative (t : P.Tiller I s) (σ : Shift X' f' X f)
    (i : (H'.level : ℕ∞) ≤ O'.level) {Q : Portico X' Y' f'} {s' : X'.FlexLift N}
    (slip : ∀ {A} {q : S.inputs A} {x y a},
      s'.Stirs q x y a → s.Stirs q (σ.map.map.app x) (σ.map.map.app y)
        (Actor.lower σ.equivariant.le a))
    (reach : ∀ {A} {q : S'.inputs A} {u v b},
      P.Reaches q (σ.via.app u) (σ.via.app v) b →
      Q.Reaches q u v (Actor.lower i b))
    (arrow : ∀ {A} (e : (X'.gd.restrict f').arr A),
      (Q.map.arr.app e).actor =
        Actor.lower i (P.map.arr.app (σ.total.arr.app e)).actor) :
    Q.Tiller I s' where
  rel := t.induces σ i
  unique := by
    rintro A q u v a _ _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ ha
    rw [t.unique hb hc (ha.lower _)]
  natural := by
    rintro A B g q u v a _ ⟨b,hb,rfl⟩
    refine ⟨Actor.map g b, ?_, Actor.lower_map ..⟩
    rw [Actor.lower_map, σ.via.naturality, σ.via.naturality]
    exact t.natural g hb
  comp := by
    rintro A q u v w a _ c _ ⟨b,hb,rfl⟩ ⟨d,hd,rfl⟩
    refine ⟨d*b, ?_, map_mul ..⟩
    rw [map_mul]
    exact t.comp hb hd
  nominal {A} e := by
    have h : X.flexBase.app (f.app (σ.via.app e.left)) =
        X'.flexBase.app (f'.app e.left) := by
      change X.flexBase.app ((σ.via ≫ f).app e.left) = _
      rw [σ.comm, Space.comp_app, shift_base _ σ.unit]
    rw [←h]
    exact ⟨_, t.nominal (σ.total.arr.app e), (arrow e).symm⟩
  run {A q u v a} h := by
    have w (x : V A) : σ.map.map.app (f'.app x) = f.app (σ.via.app x) := by
      change (f' ≫ σ.map.map).app x = _
      rw [←σ.comm]
      rfl
    have k := slip h
    rw [w,w] at k
    obtain ⟨b,hb,hb'⟩ := t.run k
    exact ⟨_, ⟨b,hb,rfl⟩, reach hb'⟩

end Tiller

end Portico

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
