module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScreen

/-!
# Refinements

Maps over level change and a power map on the parameter.
We don't require models to have matching inputs (the same space may
support actions for several nearby trait inputs). Thus equivariance for
a model map is specified on the special fibre only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Shape CategoryTheory

variable {R : Roster} {S : Shape R}

/-- Power map on the parameter. -/
def Ground.ram (G : Ground) (n : ℕ+) : G.line ⟶ G.line where
  app {A} := fun (t : G.Coord A) => t ^ (n:ℕ)
  naturality f _ := (map_pow (core.map _ f).hom _ _).symm

namespace Ground
variable (G : Ground) {A : G.Alg}
lemma ram_zero_iff (n : ℕ+) (x : G.Coord A) :
    (G.ram n).app x = (0 : G.Coord A) ↔ x = 0 := by
  change x ^ (n:ℕ) = 0 ↔ _
  have le : 2 ≤ G.p := (Fact.out : G.p.Prime).two_le
  refine ⟨?_, fun h => h.symm ▸ zero_pow n.pos.ne'⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero n.pos.ne'
  rw [hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    apply ih
    apply (pfrobEquiv _ G.p).injective
    rw [map_zero]
    change (x ^ k.succ)^G.p = 0
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by nlinarith) h

lemma ram_one (x : G.Coord A) : (G.ram 1).app x = x := pow_one x

lemma ram_mul (n m : ℕ+) (x : G.Coord A) :
    (G.ram (n*m)).app x = (G.ram m).app ((G.ram n).app x) := pow_mul x _ _

end Ground

lemma ram_allowed (n : ℕ+) {A : R.Alg} {t : R.Coord A} {q : S.inputs A} :
    Allowed ((R.ram n).app t) q ↔ Allowed t q := by
  unfold Allowed
  refine forall_congr' fun B => forall_congr' fun f => imp_congr ?_ Iff.rfl
  erw [← (R.ram n).naturality]
  exact R.ram_zero_iff ..

namespace Layer

set_option backward.isDefEq.respectTransparency.types false in
structure Map (O P : Layer S) where
  e : ℕ+
  le : (P.level : ℕ∞) ≤ O.level
  map : O.space ⟶ P.space
  t {A} (x : O.space A) : P.t.app (map.app x) = (R.ram e).app (O.t.app x)
  base {A} (x : O.space A) : P.base.app (map.app x) = (S.forget le).app (O.base.app x)

  lift {A} q a (x : O.space A) h hq : map.app (O.lift q a x h hq) =
    P.lift q (Actor.lower le a) (map.app x) (h.lower _)
      (by rw [t, ram_allowed]; exact hq)

namespace Map

variable {O P Q : Layer S}

@[ext] lemma ext {f g : O.Map P} (he : f.e = g.e) (hm : f.map = g.map) : f = g := by
  cases f; cases g; cases he; cases hm; rfl

def refl (O : Layer S) : O.Map O where
  e := 1
  le := le_rfl
  map := 𝟙 _
  t _ := (R.ram_one _).symm
  base _ := (S.forget_refl _).symm
  lift _ _ _ _ _ := O.lift_congr rfl (Actor.lower_refl _).symm rfl

@[simps e map]
def trans (f : O.Map P) (g : P.Map Q) : O.Map Q where
  e := f.e * g.e
  le := g.le.trans f.le
  map := f.map ≫ g.map
  t _ := by rw [comp_app, g.t, f.t]; exact (R.ram_mul ..).symm
  base _ := by rw [comp_app, g.base, f.base]; exact S.forget_forget ..
  lift _ _ _ _ _ := by
    rw [comp_app, f.lift, g.lift]
    exact Q.lift_congr rfl (Actor.lower_lower ..) rfl

variable (f : O.Map P)

def sp : O.sp ⟶ P.sp where
  app x := ⟨f.map.app x.1, by erw [f.t,R.ram_zero_iff]; exact x.2⟩
  naturality _ _ := Subtype.ext (f.map.naturality ..)

lemma sp_equivariant : O.spAct.Equivariant P.spAct f.sp :=
  ⟨f.le, fun _ => rfl, fun a x h => Subtype.ext (f.lift 0 a x.val h (allowed_zero _))⟩

end Map
end Layer

variable {O P Q : Layer S} {D : Setting R}

namespace Layer.Map

def Reads (f : O.Map P) (r : Reading D O) (s : Reading D P) : Prop :=
  ∀ ⦃A : R.Alg⦄ [PerfectRing A R.p] (x : Inspector S A) d,
    f.sp.app (r.pick x d) = s.pick x d

lemma Reads.refl (r : Reading D O) : (Map.refl O).Reads r r := fun _ _ _ _ => rfl

lemma Reads.trans {f : O.Map P} {g : P.Map Q}
    {r : Reading D O} {s : Reading D P} {t : Reading D Q}
    (h : f.Reads r s) (h' : g.Reads s t) :
    (f.trans g).Reads r t := fun _ _ x d => (congrArg g.sp.app (h x d)).trans (h' x d)

end Layer.Map

namespace Special

structure Map (f : O.Map P) (X : Special O) (Y : Special P) where
  map : X.space ⟶ Y.space
  over : map ≫ Y.map = X.map ≫ f.sp
  equivariant : X.act.Equivariant Y.act map

namespace Map

variable {X : Special O} {Y : Special P} {Z : Special Q} {f : O.Map P} {g : P.Map Q}

@[ext] lemma ext {a b : Map f X Y} (e : a.map = b.map) : a = b := by
  cases a; cases b; cases e; rfl

def refl (X : Special O) : Map (.refl O) X X :=
  ⟨𝟙 _, rfl, X.act.equivariant_id⟩


def trans (a : Map f X Y) (b : Map g Y Z) : Map (f.trans g) X Z where
  map := a.map ≫ b.map
  over := by rw [Category.assoc, b.over, ← Category.assoc, a.over]; rfl
  equivariant := a.equivariant.trans b.equivariant

end Map
end Special

namespace Model

variable {T U V : Trait S}

/-- Special component is redundant but convenient. -/
structure Map (X : Model O T) (Y : Model P U) where
  layer : O.Map P
  map : X.space ⟶ Y.space
  over : map ≫ Y.map = X.map ≫ layer.map
  special : Special.Map layer X.special Y.special
  comm : special.map ≫ Y.spIncl = X.spIncl ≫ map

namespace Map

variable {X : Model O T} {Y : Model P U} {Z : Model Q V}

@[ext] lemma ext {a b : Map X Y} (e : a.layer = b.layer) (h : a.map = b.map) : a = b := by
  obtain ⟨f, φ, _, s, h₁⟩ := a
  obtain ⟨g, ψ, _, t, h₂⟩ := b
  cases e; cases h
  suffices s = t by cases this; rfl
  apply Special.Map.ext
  exact (pb.isPullback Y.map P.spIncl).hom_ext (h₁.trans h₂.symm) (s.over.trans t.over.symm)

def refl (X : Model O T) : Map X X where
  layer := .refl O
  map := 𝟙 _
  over := rfl
  special := .refl _
  comm := rfl


def trans (a : Map X Y) (b : Map Y Z) : Map X Z where
  layer := a.layer.trans b.layer
  map := a.map ≫ b.map
  over := by rw [Category.assoc, b.over, ← Category.assoc, a.over]; rfl
  special := a.special.trans b.special
  comm := by
    change (a.special.map ≫ b.special.map) ≫ _ = _
    rw [Category.assoc, b.comm, ← Category.assoc, a.comm]; rfl

end Map
end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
