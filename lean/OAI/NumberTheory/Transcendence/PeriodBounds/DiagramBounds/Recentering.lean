module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PreparationSyntax
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.QuotientDistance

/-!
# Dishware

Package for prescribing SeedTree outputs and their known ancillary factors.
For comparison with the probe readings see SeedPreparation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

structure Recipe where
  menu : Menu
  side : ResidueForm
  pile : Pile

def probeSide (J t : ℝ) : ResidueForm := .perm (.tensor (.tile (t+J)) (.tile J))

def Recipe.refMenu (r : Recipe) (J t : ℝ) : Menu :=
  .known r.pile (.tensor (probeSide J t) r.side)

variable [Digit]

structure SeedPreparation (P : SeedTable) (Y : Type) [Alphabet Y] where
  W : Type
  [alpha : Alphabet W]
  anc : SeedExpr W
  pile : Pile
  meal : SeedTree P (Y × W) pile

attribute [instance] SeedPreparation.alpha

variable {P : SeedTable} {X Y : Type} [Alphabet Y]

def SeedPreparation.recipe (d : SeedPreparation P Y) : Recipe := ⟨d.meal.menu, d.anc.form, d.pile⟩

variable [AddCommGroup Y] (d : SeedPreparation P Y) (q : Probe Y)

def Probe.topper (J t : ℝ) : SeedExpr Y :=
  .perm q.e.symm (.tensor (.tile q.Q (t+J)) (.tile q.K J))

@[simp] lemma Probe.form_topper (J t : ℝ) : (q.topper J t).form = probeSide J t := rfl

def SeedPreparation.ref (J t : ℝ) : SeedTree P (Y × d.W) d.pile :=
  .known _ (.tensor (q.topper J t) d.anc)

@[simp] lemma SeedPreparation.menu_ref (J t : ℝ) : (d.ref q J t).menu = d.recipe.refMenu J t := rfl

variable {A : Arena} (G : Glow A)

/-- Moving with dish-independent recentering depth J. -/
def thaw (J : ℝ) (x : A Y) : G Y := G.record (A.shift x J)

/-- With side dish. -/
def SeedPreparation.serves (J : ℝ) (x : A Y) : G (Y × d.W) :=
  thaw G J x ⊠ d.anc.eval G

variable [Arena.Facts] {J T : ℝ}

omit [Alphabet Y] in
lemma thaw_input (hJ : 0 ≤ J) {x : A Y} (hx : Caps 0 T x) :
    Caps 0 (T+J) (A.shift x J) :=
  (hx.shift J).mono (by simpa) le_rfl
lemma dist_thaw (hJ : 0 ≤ J) {x y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    dist (thaw G J x) (thaw G J y) = dist x y := by
  exact (G.dist_record (thaw_input hJ hx) (thaw_input hJ hy)).trans (A.dist_shift_shift ..)

variable [Alphabet X] [AddCommGroup X]

lemma thaw_pack (hJ : 0 ≤ J) {x : A X} {y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    thaw G J (x ⊠ y : A (X × Y)) = thaw G J x ⊠ thaw G J y := by
  rw [thaw, A.shift_pack]
  exact G.record_pack (thaw_input hJ hx) (thaw_input hJ hy)

lemma thaw_run (e : X ≃+ Y) (hJ : 0 ≤ J) {x : A X} (hx : Caps 0 T x) :
    thaw G J (run e.toEquiv x : A Y) = run e.toEquiv (thaw G J x) := by
  rw [thaw, ← A.run_shift]
  exact G.record_run (thaw_input hJ hx) e

omit [Arena.Facts] in
lemma thaw_anchor {t : ℝ} (ht : 0 ≤ t + J) :
    thaw G J (A.anchor X t) = G.tile X (t+J) := by
  rw [thaw, A.shift_anchor, G.record_anchor X ht]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
