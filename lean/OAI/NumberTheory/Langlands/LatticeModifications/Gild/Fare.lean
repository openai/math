module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Lounge
public import OAI.NumberTheory.Langlands.LatticeModifications.Unroot
public import OAI.NumberTheory.Langlands.LatticeModifications.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Boundary
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Enact

/-!
# Framing and gem bounds for unary centers
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gild

open Set

open Wall FieldSetup Filigree

/-!
Our two applications (plain center, marked center) each have an externally
prescribed toll (via the Brocade) and corresponding natural neighborhood
function `W`. To separate the actual fee constructions and geometry from
the plaque argument, assume the Brocade toll formulas.
-/

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  (g : Rise l Unit)

lemma stageBeta (j) : (stage g).tag j = Coil.beta p := rfl
abbrev Fabric := Brocade (g.shape g.base)

section
variable (c : (g.shape g.base).Center)
variable (m : Fabric g)

abbrev plainLounge : Lounge g :=
  ⟨m,c.tube (stage g) _ (stageBeta g)⟩

def PlainFormula : Prop :=
  letI := (l.setting Unit).action
  ∃ s : m.Seal (l.setting Unit), m.toll s (stage g) _ (stageBeta g) =
    c.toll (stage g) _ (stageBeta g)

variable {A : Type} [CommRing A] (s : c.Charts A)
  (f : A →+* l.field.W) (b : c.Masks l.field.W)

abbrev markedLounge : Lounge g :=
  ⟨m,c.showplace (stage g) _ (stageBeta g) s f b⟩

def MarkedFormula : Prop :=
  letI := (l.setting Unit).action
  ∀ k : (l.setting Unit).Compass, ∃ z : m.Seal (l.setting Unit), ∀ U,
    m.toll z (stage g) _ (stageBeta g) U =
      lens (c.showplace (stage g) _ (stageBeta g) s f b) (k.roots U)

/-- Actual marker poses at all integer points of the chart. -/
def jewelGem (t : S.FanMap) : Gem g (Fin t.n × (s.I → ℤ)) where
  base := c
  foot m := t.foot l m.1
  pose m := (c.face (stage g) _ (stageBeta g) s f b (fun i => m.2 i)) ()

variable {g c m s f b}

lemma PlainFormula.ready [HaveLocale] (h : PlainFormula g c m) :
    (plainLounge g c m).Ready := by
  let := (l.setting Unit).action
  obtain ⟨z,hz⟩ := h
  intro t
  refine ⟨z,?_⟩
  intro s _ U hu D _ x d
  change m.toll z (stage g) _ (stageBeta g) _ _ _ _ = _
  rw [hz]
  exact (s.toll_tube_represents l c (stage g) _ (stageBeta g) D x d hu).symm

lemma MarkedFormula.ready [HaveLocale] (h : MarkedFormula g c m s f b)
    (hp : (l.setting Unit).Portrait) :
    (markedLounge g c m s f b).Ready := by
  let := (l.setting Unit).action
  intro t
  obtain ⟨k,hk⟩ := t.exists_aligned l hp
  obtain ⟨z,hz⟩ := h k
  refine ⟨z,?_⟩
  intro r sub U hu D _ x d
  change m.toll z (stage g) _ (stageBeta g) _ _ _ _ = _
  rw [hz]
  exact (r.toll_eq_lens l (c.showplace _ _ (stageBeta g) s f b) D x d k (hk.sub sub) hu).symm

variable (g c s f b)

lemma mist_tube :
    (stage g).Mist (c.tube _ _ (stageBeta g)) := by
  apply Wall.Scene.Mist.of
  rintro _ _ _ ⟨z,hz,h⟩
  exact ⟨z, h, fun _ _ _ hx => ⟨z,hz,hx⟩⟩

lemma mist_showplace :
    (stage g).Mist (c.showplace _ _ (stageBeta g) s f b) := by
  apply Wall.Scene.Mist.of
  rintro _ _ _ ⟨y,h⟩
  exact ⟨_, h, fun _ _ _ hx => ⟨y,hx⟩⟩

lemma marked_toll_le_plain (m n : Fabric g) (t : S.FanMap) :
    (markedLounge g c m s f b).toll t ≤ (plainLounge g c n).toll t :=
  fun D _ => t.toll_mono l (stage g) (fun d _ => c.showplace_sub _ _ (stageBeta g) s f b d) D _ _

variable {g c s f b}

lemma jewel_admits {Y} (h : ∀ t, (jewelGem g c s f b t).Cut
    ((markedLounge g c m s f b).toll t) Y) :
    (markedLounge g c m s f b).Admits Y :=
  fun t => ⟨_, inferInstance, _, h t⟩

end

/--
Finite-residue pose supplies uniform in the weave. For the closure see
`fare` (module ElevClosure), relying on Jasper closure and HaveLocale.
Readiness follows separately above on input of the toll formula
(independent of Fare).
-/
structure Fare : Prop where
  bare (c : (g.shape g.base).Center) :
    ∃ Y : Set (Root g), Y.Finite ∧ ∀ m, (plainLounge g c m).Admits Y
  radial (c : (g.shape g.base).Center)
      [(g.shape g.base).NoAux] (r : (g.y ()).Radii false c.a) :
    ∃ Y : Set (Root g), Y.Finite ∧ ∀ m, (plainLounge g c m).Radial Y c.a r
  jewel (c : (g.shape g.base).Center)
      {A : Type} [CommRing A] (s : c.Charts A)
      (f : A →+* l.field.W) (b : c.Masks l.field.W) :
    s.Proper →
      ∃ Y : Set (Root g), Y.Finite ∧ ∀ m t,
        (jewelGem g c s f b t).Cut ((markedLounge g c m s f b).toll t) Y

variable {g}

lemma Fare.marker (H : Fare g) (c : (g.shape g.base).Center)
    {A : Type} [CommRing A] (s : c.Charts A)
    (f : A →+* l.field.W) (b : c.Masks l.field.W) (hs : s.Proper) :
    ∃ Y : Set (Root g), Y.Finite ∧ ∀ m, (markedLounge g c m s f b).Admits Y := by
  obtain ⟨Y,hY,h⟩ := H.jewel c s f b hs
  exact ⟨Y,hY,fun m => jewel_admits (h m)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gild
