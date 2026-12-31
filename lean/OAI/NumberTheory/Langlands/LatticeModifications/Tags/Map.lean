module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsString

/-! # Maps of tag systems -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {B S C T : Type}
  [CommRing B] [CommRing S] [Algebra B S]
  [CommRing C] [CommRing T] [Algebra C T]
  {D : Tags P A R} {D' : Tags P B S} {D'' : Tags P C T}

/-- Map of tag systems. -/
@[ext] structure Hom (D : Tags P A R) (D' : Tags P B S) where
  base : A →+* B
  ambient : R →+* S
  square (a) : ambient (algebraMap A R a) = algebraMap B S (base a)
  tag (i) : base (D.tag i) = D'.tag i
  perm : D.perm = D'.perm
  frobA (a) : base (D.frobA a) = D'.frobA (base a)
  frob (x) : ambient (D.frob x) = D'.frob (ambient x)

namespace Hom

def id (D : Tags P A R) : Hom D D where
  base := RingHom.id A
  ambient := RingHom.id R
  square _ := rfl
  tag _ := rfl
  perm := rfl
  frobA _ := rfl
  frob _ := rfl

def comp (g : Hom D' D'') (f : Hom D D') : Hom D D'' where
  base := g.base.comp f.base
  ambient := g.ambient.comp f.ambient
  square a := (congrArg g.ambient (f.square a)).trans (g.square _)
  tag i := (congrArg g.base (f.tag i)).trans (g.tag i)
  perm := f.perm.trans g.perm
  frobA a := (congrArg g.base (f.frobA a)).trans (g.frobA _)
  frob x := (congrArg g.ambient (f.frob x)).trans (g.frob _)

variable (f : Hom D D')

lemma z (i) : Units.map f.ambient.toMonoidHom (D.z i) = D'.z i :=
  Units.ext ((f.square _).trans (congrArg (algebraMap B S) (f.tag i)))

lemma F (x : Gauge n E R) :
    Gauge.map f.ambient (D.F x) = D'.F (Gauge.map f.ambient x) := by
  unfold Tags.F
  rw [f.perm]
  exact funext fun e => Units.ext (Matrix.ext fun i j => f.frob _)

lemma FA (x : Gauge n E A) :
    Gauge.map f.base (D.FA x) = D'.FA (Gauge.map f.base x) := by
  unfold Tags.FA
  rw [f.perm]
  exact funext fun e => Units.ext (Matrix.ext fun i j => f.frobA _)

abbrev coset {m : ℕ} {F : Type} : Coset m F A R → Coset m F B S :=
  Coset.map f.base f.ambient f.square

lemma coset_twist (L : Coset n E A R) :
    f.coset (D.twist L) = D'.twist (f.coset L) := by
  cases L with
  | mk x => exact congrArg (Coset.mk B) (f.F x)

lemma coset_modifies {i : P.Panel} {L M}
    (h : (P.step i).Modifies (A := A) (D.z i) L M) :
    (P.step i).Modifies (D'.z i) (f.coset L) (f.coset M) := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨Gauge.map f.ambient x, rfl, by rw [coset, Coset.map_mk, map_mul, Step.map_diag, f.z]⟩

lemma coset_one {m : ℕ} {F : Type} :
    f.coset (Coset.mk A (1 : Gauge m F R)) = Coset.mk B 1 :=
  congrArg (Coset.mk B) (map_one (Gauge.map f.ambient))

end Hom

namespace String

/-- Base change of strings. -/
def map (f : Hom D D') (x : D.String) : D'.String where
  lat j := f.coset (x.lat j)
  aux i := f.coset (x.aux i)
  start := by rw [x.start, f.coset_twist]
  leg i := f.coset_modifies (x.leg i)
  auxMod i := by rw [← f.coset_one]; exact f.coset_modifies (x.auxMod i)

variable (f : Hom D D') (x : D.String)

lemma map_lat (j) : (map f x).lat j = f.coset (x.lat j) := rfl
lemma map_aux (i) : (map f x).aux i = f.coset (x.aux i) := rfl

lemma map_id : map (Hom.id D) x = x := by
  apply String.ext
  · funext j; rw [map_lat]; cases x.lat j; rfl
  · funext i; rw [map_aux]; cases x.aux i; rfl

lemma map_comp (g : Hom D' D'') :
    map (g.comp f) x = map g (map f x) := by
  apply String.ext
  · funext j; simp only [map_lat]; cases x.lat j; rfl
  · funext i; simp only [map_aux]; cases x.aux i; rfl

end String
end OAI.NumberTheory.Langlands.LatticeModifications.Tags
