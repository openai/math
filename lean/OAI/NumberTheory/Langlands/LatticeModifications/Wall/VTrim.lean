module

public import OAI.NumberTheory.Langlands.LatticeModifications.Universal
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.Space

/-!
# Products of return chambers, based and universal

Throughout we separate auxiliary panels, projective spaces over the base point,
from the factors with returns.

* `S.hall X`: product of the spaces Xᵢ, times auxiliary panels
* `S.uTrim m`: chamber over variable lattices
* `S.trim m`: pullback over standard lattices
* `S.poles`, `S.cores a`: marks
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


abbrev Roster.bases (R : Roster) : Space R.k :=
  pi (fun _ : R.I => latSpace R.p R.k R.n R.E)

def Roster.standard (R : Roster) : pt R.k ⟶ R.bases :=
  pi.lift fun _ => latSpace.stdHom ..

namespace Shape

variable {R : Roster} (S : Shape R) {m m' m'' : ℕ∞}
    {X Y Z : R.I → Space R.k}

abbrev auxIndex (j : S.Aux) : Type := Fin ((S.profile j.1).dim j.2 + 1)

abbrev auxSlot (j : S.Aux) : Space R.k :=
  (ProjSpace (pt R.k) (S.auxIndex j)).perfection R.p

abbrev auxiliary : Space R.k := pi S.auxSlot

abbrev hall (X : R.I → Space R.k) := pi X ×ₛ S.auxiliary

abbrev hallSlot (X : R.I → Space R.k) (i : R.I) :
    S.hall X ⟶ X i := prod.fst ≫ pi.π X i

def hallMap (f : ∀ i, X i ⟶ Y i) : S.hall X ⟶ S.hall Y :=
  prod.map (pi.map f) (𝟙 _)

@[reassoc]
lemma hallMap_slot (f : ∀ i, X i ⟶ Y i) (i : R.I) :
    S.hallMap f ≫ S.hallSlot Y i = S.hallSlot X i ≫ f i := rfl

@[reassoc (attr := simp)]
lemma hallMap_snd (f : ∀ i, X i ⟶ Y i) :
    S.hallMap f ≫ prod.snd = prod.snd := rfl

@[simp]
lemma hallMap_id : S.hallMap (fun i => 𝟙 (X i)) = 𝟙 _ := rfl

@[reassoc]
lemma hallMap_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    S.hallMap f ≫ S.hallMap g = S.hallMap (fun i => f i ≫ g i) := rfl

lemma hall_ext {T : Space R.k} {f g : T ⟶ S.hall X}
    (h : ∀ i, f ≫ S.hallSlot X i = g ≫ S.hallSlot X i)
    (k : f ≫ prod.snd = g ≫ prod.snd) : f = g :=
  prod.hom_ext (pi.hom_ext h) k

abbrev ret (m : ℕ∞) (i : R.I) :=
  uAtlas R.p R.k R.σ (S.profile i).word m

abbrev uTrim (m : ℕ∞) := S.hall (S.ret m)

def slot (m : ℕ∞) (i : R.I) : S.uTrim m ⟶ S.ret m i :=
  S.hallSlot _ i

def locate (m : ℕ∞) (i : R.I) :
    S.uTrim m ⟶ chain R.p R.k (S.profile i).word :=
  S.slot m i ≫ returnLeg.path ..

def foot (m : ℕ∞) : S.uTrim m ⟶ R.bases :=
  pi.lift (fun i => S.slot m i ≫ returnLeg.base ..)

def descendTrim (h : m ≤ m') : S.uTrim m' ⟶ S.uTrim m :=
  S.hallMap (fun _ => returnLeg.lower _ _ _ h)

@[reassoc (attr := simp)]
lemma descendTrim_slot (h : m ≤ m') (i : R.I) :
    S.descendTrim h ≫ S.slot m i = S.slot m' i ≫ returnLeg.lower _ _ _ h := rfl

@[reassoc (attr := simp)]
lemma descendTrim_foot (h : m ≤ m') :
    S.descendTrim h ≫ S.foot m = S.foot m' := rfl

@[simp]
lemma descendTrim_refl : S.descendTrim (le_refl m) = 𝟙 _ := by
  simp [descendTrim]

@[reassoc (attr := simp)]
lemma descendTrim_descendTrim (h : m ≤ m') (h' : m' ≤ m'') :
    S.descendTrim h' ≫ S.descendTrim h = S.descendTrim (h.trans h') := by
  simp [descendTrim,hallMap_comp]

abbrev trim (m : ℕ∞) := pb (S.foot m) R.standard

abbrev seat (m : ℕ∞) : S.trim m ⟶ S.uTrim m :=
  pb.fst _ _

@[reassoc]
lemma seat_foot (m : ℕ∞) : S.seat m ≫ S.foot m = toPt _ ≫ R.standard :=
  pb.condition _ _

lemma seat_ext {T : Space R.k} {f g : T ⟶ S.trim m}
    (h : f ≫ S.seat m = g ≫ S.seat m) : f = g :=
  pb.hom_ext h rfl

def lowerTrim (h : m ≤ m') : S.trim m' ⟶ S.trim m :=
  pb.lift (S.seat m' ≫ S.descendTrim h) (toPt _) (by simp [seat_foot])

@[reassoc (attr := simp)]
lemma lowerTrim_seat (h : m ≤ m') :
    S.lowerTrim h ≫ S.seat m = S.seat m' ≫ S.descendTrim h := rfl

@[simp]
lemma lowerTrim_refl : S.lowerTrim (le_refl m) = 𝟙 _ :=
  S.seat_ext (by simp)

@[reassoc (attr := simp)]
lemma lowerTrim_lowerTrim (h : m ≤ m') (h' : m' ≤ m'') :
    S.lowerTrim h' ≫ S.lowerTrim h = S.lowerTrim (h.trans h') :=
  S.seat_ext (by simp)

abbrev pole (i : R.I) :=
  marked R.p R.k R.σ (S.profile i).word

abbrev coreSub (a : ℕ) (i : R.I) : Subsp (S.pole i) :=
  marked.piece _ _ _ _ a

abbrev poles := S.hall S.pole

abbrev cores (a : ℕ) :=
  S.hall (fun i => (S.coreSub a i).space)

def coreIncl (a : ℕ) : S.cores a ⟶ S.poles :=
  S.hallMap fun _ => Subsp.ι _

lemma coreIncl_inj (a : ℕ) {A : CommAlgCat.{0} R.k} :
    Function.Injective ((S.coreIncl a).app (A:=A)) := fun _ _ e =>
  Prod.ext (funext fun i => Subtype.ext (congrArg (fun t => t.1 i) e))
    (congrArg (fun t : S.poles A => t.2) e)

instance (a : ℕ) : Mono (S.coreIncl a) :=
  ⟨fun _ _ e => Space.hom_ext fun _ x =>
    S.coreIncl_inj a (congrArg (·.app x) e)⟩

variable {Y' : Space R.k}

/-- A bounded family of marks. -/
def WithinCores (f : Y' ⟶ S.poles) (a : ℕ) : Prop :=
  ∀ ⦃A⦄ (y : Y' A) (i : R.I), (S.coreSub a i).mem ((f.app y).1 i)

lemma withinCores_incl (a : ℕ) : S.WithinCores (S.coreIncl a) a :=
  fun _ y i => (y.1 i).property

namespace WithinCores

variable {S} {f : Y' ⟶ S.poles} {a b : ℕ}

def lift (h : S.WithinCores f a) : Y' ⟶ S.cores a :=
  prod.lift (pi.lift fun i =>
    (S.coreSub a i).lift (f ≫ S.hallSlot _ i) (fun y => h y i)) (f ≫ prod.snd)

@[reassoc (attr := simp)]
lemma lift_incl (h : S.WithinCores f a) : h.lift ≫ S.coreIncl a = f := rfl

lemma mono (h : S.WithinCores f a) (hab : a ≤ b) : S.WithinCores f b :=
  fun _ y i => Within.mono (h y i) hab

end WithinCores

def coreRaise {a b : ℕ} (h : a ≤ b) : S.cores a ⟶ S.cores b :=
  ((S.withinCores_incl a).mono h).lift

@[reassoc (attr := simp)]
lemma coreRaise_incl {a b : ℕ} (h : a ≤ b) :
    S.coreRaise h ≫ S.coreIncl b = S.coreIncl a := rfl

@[simp]
lemma coreRaise_refl {a : ℕ} : S.coreRaise (le_refl a) = 𝟙 _ := rfl

@[reassoc (attr := simp)]
lemma coreRaise_coreRaise {a b c : ℕ} (h : a ≤ b) (k : b ≤ c) :
    S.coreRaise h ≫ S.coreRaise k = S.coreRaise (h.trans k) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
