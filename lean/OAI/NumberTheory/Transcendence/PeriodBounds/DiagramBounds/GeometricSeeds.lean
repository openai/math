module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PreparationOrder
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.TemplatePadding

/-!
# Geometric cart of seeds

To spell out the provenance of the arithmetic computation (§11).
A geodesic approximation to the residue,
with a literal arithmetic recipe using those interpolations,
taking recovered seeds in place of ideal ones.

Factors definitions/code out from Combine, Basket, SeedCompilation; credits as there and Tail including OpenAI MSS esp. *Arithmetic estimates*.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena
open scoped Alphabet

def Recipe.single (t : ℝ) : Recipe :=
  ⟨.known .one (.tensor (.tile t) (.tile 0)), .tile 0, .one⟩

def Recipe.relabel (m : Recipe) : Recipe := ⟨.perm m.menu, m.side, m.pile⟩

def Recipe.prod (m n : Recipe) : Recipe :=
  ⟨.perm (.tensor m.menu n.menu), .tensor m.side n.side, m.pile.join n.pile⟩

namespace SeedPreparation

variable [Digit] {P : SeedTable} {X Y : Type} [Alphabet X] [Alphabet Y]

def single (P : SeedTable) (X : Type) [Alphabet X] (t : ℝ) : SeedPreparation P X :=
  ⟨Unit, .tile _ 0, .one, .known _ (.tensor (.tile X t) (.tile _ 0))⟩

@[simp] lemma recipe_single (t : ℝ) : (single P X t).recipe = .single t := rfl

def Slim (d : SeedPreparation P X) : Prop := width d.W ≤ width X

lemma slim_single (t : ℝ) : (single P X t).Slim := by
  change width Unit ≤ _
  rw [width_subsingleton]
  exact width_nonneg _

def relabel (e : X ≃ Y) (d : SeedPreparation P X) : SeedPreparation P Y :=
  ⟨d.W, d.anc, d.pile, .perm (e.prodCongr (.refl _)) d.meal⟩

@[simp] lemma recipe_relabel (e : X ≃ Y) (d : SeedPreparation P X) :
    (relabel e d).recipe = d.recipe.relabel := by
  simp [recipe, relabel, Recipe.relabel]
  exact SeedTree.menu_perm _ _

lemma Slim.relabel {d : SeedPreparation P X} (hd : d.Slim) (e : X ≃ Y) : (relabel e d).Slim :=
  le_trans hd (width_congr e).le

def weave (d : SeedPreparation P X) (b : SeedPreparation P Y) :
    (X ◇ d.W) ◇ Y ◇ b.W ⇝ (X ◇ Y) ◇ d.W ◇ b.W :=
  -- as in Pot.pad (cf `weaveG` in `Schanuel.Circuit.Particle`)
  invG assocG ⨟ (assocG ⨟ idG ⨷ swapG ⨟ invG assocG) ⨷ idG ⨟ assocG

def prod (d : SeedPreparation P X) (b : SeedPreparation P Y) : SeedPreparation P (X × Y) :=
  ⟨d.W × b.W, .tensor d.anc b.anc, d.pile.join b.pile,
    .perm (weave d b) (.tensor d.meal b.meal)⟩

@[simp] lemma recipe_prod (d : SeedPreparation P X) (b : SeedPreparation P Y) :
    (d.prod b).recipe = d.recipe.prod b.recipe := by
  simp [recipe, prod, Recipe.prod]
  exact (SeedTree.menu_perm _ _).trans (congrArg _ (SeedTree.menu_tensor ..))

lemma Slim.prod {d : SeedPreparation P X} {b : SeedPreparation P Y} (hd : d.Slim) (hb : b.Slim) :
    (d.prod b).Slim := by
  change width (d.W × b.W) ≤ width (X × Y)
  rw [width_prod, width_prod]
  exact add_le_add hd hb

variable [AddCommGroup X] [AddCommGroup Y]
  {A : Arena} (G : Glow A) {J T : ℝ}
  {d : SeedPreparation P X} {b : SeedPreparation P Y} {x : A X} {y : A Y}

lemma serves_single {t : ℝ} (ht : 0 ≤ t + J) :
    (single P X (t+J)).serves G J (A.anchor X t) =
      (SeedExpr.tensor (.tile X (t+J)) (.tile Unit 0)).eval G := by
  rw [serves, thaw_anchor G ht]
  conv_rhs => rw [SeedExpr.eval, SeedExpr.eval, max_eq_left ht]
  rfl

variable [Arena.Facts]

lemma serves_relabel (hJ : 0 ≤ J) (hx : Caps 0 T x) (a : X ≃+ Y) :
    run ((a.toEquiv : X ⇝ Y) ⨷ (idG : d.W ⇝ d.W)) (d.serves G J x) =
      (relabel a.toEquiv d).serves G J (run a.toEquiv x) := by
  rw [serves, serves, thaw_run G a hJ hx]
  erw [run_par, run_id]
  rfl

lemma serves_prod (hJ : 0 ≤ J) (hx : Caps 0 T x) (hy : Caps 0 T y) :
    run (weave d b) (d.serves G J x ⊠ b.serves G J y) =
      (d.prod b).serves G J (x ⊠ y) := by
  erw [weave, serves, serves, run_seq, run_seq, run_inv_assoc, run_par,
    run_seq, run_seq, run_id, run_assoc, run_par, run_id, run_swap,
    run_inv_assoc, run_assoc, serves, thaw_pack G hJ hx hy]
  rfl

end SeedPreparation

variable [Digit]

/-- Build a product dish, using every slot once.
Always end with the empty dish (single idle).
Only arithmetic syntax here;
geometric rules at nodes via serves lemmas and packPi.
-/
inductive Stacked {P : SeedTable} :
    {I : Type} → [Finite I] → {X : I → Type} → [∀ i, Alphabet (X i)] →
    (∀ i, SeedPreparation P (X i)) → SeedPreparation P (∀ i, X i) → Prop
  | idle {I : Type} [Finite I] [IsEmpty I] {X : I → Type} [∀ i, Alphabet (X i)]
      (d : ∀ i, SeedPreparation P (X i)) :
      Stacked d (.single P _ 0)
  | split {I : Type} [Finite I] [DecidableEq I] {X : I → Type} [∀ i, Alphabet (X i)]
      (d : ∀ i, SeedPreparation P (X i)) (i : I) (b : SeedPreparation P (∀ j : {j // j ≠ i}, X j)) :
      Stacked (fun j : {j // j ≠ i} => d j) b →
      Stacked d (((d i).prod b).relabel (Equiv.piSplitAt i X).symm)

variable {B : Type} [Fintype B] (I : B → Type) [∀ b, Finite (I b)]
  {R : B → ℕ → Type} {N : ℕ}

open Seating

namespace Basket

variable (T J : ℝ) (p : Plan R N) (t : unitInterval) {A : Arena}

def BoundedBlocks (T : ℝ) (song : BlockStates I R A) : Prop :=
  ∀ b r g, Caps 0 T (song b r g)

def pick : (z : (p.src I).J) → SeedPreparation (p.inputsOf I) ((p.src I).X z)
  | .inl z => p.torch I z t J (J+T)
  | .inr z => @SeedPreparation.single _ _ _ ((p.src I).alpha (.inr z)) ((if z.1 then T else 0)+J)

/-- Seed and anchor dishes, stocked on the source product wire via a reset. -/
def Arranged (s : Sources I R) (d : SeedPreparation (p.inputsOf I) s.Z) : Prop :=
  ∃ (a : (p.src I).Z ≃+ s.Z) (b : SeedPreparation (p.inputsOf I) (p.src I).Z),
    (∀ {A : Arena} (song : BlockStates I R A),
      s.emit T song = run a.toEquiv ((p.src I).emit T song)) ∧
    Stacked (pick I T J p t) b ∧ d = b.relabel a.toEquiv

end Basket

namespace SeedCompilation

structure Stage where
  ε : ℝ
  J : ℝ
  T : ℝ
  s : ℝ
  δ : ℝ
  raw : ResidueForm
  form : ResidueForm
  δ_pos : 0 < δ

def Stage.factor (S : Stage) : ℝ := S.form.leaves

omit [Digit] in
lemma Stage.factor_pos (S : Stage) : 0 < S.factor :=
  Nat.cast_pos.mpr S.form.leaves_pos

variable {I}

/-- Conditions on the song/phase under which the computation is known
to satisfy its geometric estimate. -/
structure Clear (S : Stage) (k : ℝ) (s : Sources I R)
    {A : Arena} (song : BlockStates I R A) : Prop where
  large : S.s ≤ √(Real.log k)
  tune : Basket.BoundedBlocks I S.T song
  self : displacement id (s.emit S.T song) (s.emit S.T song) ≤ S.δ * √(Real.log k)

/-- `d` uses the interpolations of a geometric Pot,
with the source dish substituted. That Pot works with
target residue all by itself, in fact independently
of how the source state is obtained. -/
def Traced
    (S : Stage) (t : unitInterval) (base : Recipe) (k : ℝ)
    {Y : Type} [AddCommGroup Y] [Alphabet Y] (m : SampleProduct I R Y) (p : Plan R N)
    (d : SeedPreparation (p.inputsOf I) Y) : Prop :=
  ∃ (g : SeedPreparation (p.inputsOf I) m.src.Z) (u : PaddedSeed (m.src.Z × g.W) Y),
    Basket.Arranged I S.T S.J p t m.src g ∧
    g.recipe = base ∧ g.Slim ∧
    u.Wrapped S.raw S.J g.anc ∧
    u.pot.form = S.form ∧
    d = u.dish g.pile g.meal ∧
    ∀ {A : Arena} (G : Glow A) {x : A m.src.Z},
      Caps 0 S.T x → S.s ≤ √(Real.log k) →
        displacement id x x ≤ S.δ * √(Real.log k) →
          dist (u.pot.eval G (g.serves G S.J x))
            ((u.dish g.pile g.meal).serves G S.J (m.pat.eval x))
              ≤ S.ε * √(Real.log k)

end SeedCompilation
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
