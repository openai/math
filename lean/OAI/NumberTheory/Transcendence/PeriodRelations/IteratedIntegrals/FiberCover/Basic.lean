module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.ProjectiveLine
public import Mathlib.Topology.Covering.Basic

/-!
# Symmetric fiber maps for exact dimensions

Vocabulary/target for `exact:fibers` in Paper 5.
As there, geometric permutation group means monodromy; we use
ordinary complex monodromy around the unramified locus.

See `FiberCover`, `FiberCover.Fiber`, `FiberCover.Independent`;
`FiberCover.Existence` is for “Such maps exist…”.
`FiberCover.Backing` gives some basic facts to corroborate the reading.
-/

@[expose] public section
noncomputable section
open Function Filter Topology AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

namespace FiberCover

section
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Degree: generic cardinality of fibers. -/
def Degree (f : A → B) (h : ℕ) : Prop :=
  ∀ᶠ t in cofinite, Set.ncard (f ⁻¹' {t}) = h

/-- Not a branch value (evenly covered). -/
def Unramified (f : A → B) (t : B) : Prop :=
  IsEvenlyCovered f t (f ⁻¹' {t})

/-- Full symmetric monodromy: every permutation by lifting a loop. -/
def FullMonodromy (f : A → B) : Prop :=
  ∃ t : B, Unramified f t ∧
  ∀ σ : Equiv.Perm (f ⁻¹' {t}),
    ∃ p : Path t t, (∀ r, Unramified f (p r)) ∧
    ∀ a, ∃ q : Path a.val (σ a).val, ∀ r, f (q r) = p r

end

end FiberCover

open FiberCover in
/-- A map as in `exact:fibers`. Here `pole` says the fiber over
infinity is just x; thus pole divisor h·x by degree.
We use complex degree and monodromy. -/
structure FiberCover (Y : Curve) (x : Y.P) (h : ℕ) where
  f : Y.X ⟶ P1
  size : 3 ≤ h
  degree : Degree (f.pt : Y.C → _) h
  pole (y : Y.C) : f.pt y = P1.infty ↔ y = Y.atC x
  full : FullMonodromy (f.pt : Y.C → _)

namespace FiberCover

/-- Characterizing infinity, for readability. -/
lemma eq_infty (p : P1.C) :
    p = P1.infty ↔ p.val.support ∉ ProjectiveLine.chart (Sp qbar) 0 := by
  constructor
  · rintro rfl
    exact fun h => not_isUnit_zero ((ProjectiveLine.support_mkPt_iff one_ne_zero MixedTate.qfiber 0).mp h)
  · contrapose!
    intro hp
    obtain ⟨z,rfl⟩ := (P1.mem_range_affC_iff _).mpr hp
    exact ProjectiveLine.support_mkPt 0 MixedTate.qfiber z

/-- “Such maps exist…” -/
def Existence : Prop :=
  ∀ {Y : Curve}, 2 ≤ Y.genus →
    ∀ x : Y.P, ∀ h ≥ 2 * Y.genus + 3, Nonempty (FiberCover Y x h)

variable {Y : Curve} {x : Y.P} {h : ℕ} (g : FiberCover Y x h)

/-- The complex map. -/
abbrev fc := (g.f.pt : Y.C → _)

/-- An unramified fiber over an algebraic parameter, with the h points
put in some order. -/
@[ext] structure Fiber where
  t : P1.ratPt
  reg : Unramified g.fc (P1.curve.atC t)
  y : Fin h → Y.P
  inj : Function.Injective y
  all (a : Y.P) : g.f.pt a = t ↔ a ∈ Set.range y

variable (K : IntermediateField ℚ qbar)
local notation "line" => PSpace.rel (Fin 2) (Sp K)
local notation "u" => Sp.map (algebraMap K qbar)
local notation "κ" => PSpace.relCart (Fin 2) u

/-- K-rationality of a parameter. -/
def Rational (t : P1.ratPt) : Prop :=
  ∃ s : (line).ratPt, t.val.hom ≫ (κ).hom = u ≫ s.val.hom

/-- A model of the map over K. -/
structure Model where
  Z : SchFT K
  cart : SFT.Cart u Y.X Z
  map : Z ⟶ line
  comm : cart.Comm κ g.f map

variable {K g}

/-- The automorphism acts on a fiber by the specified permutation. -/
def Model.Acts (M : g.Model K) (σ : qbar ≃ₐ[K] qbar)
    (F : g.Fiber) (p : Equiv.Perm (Fin h)) : Prop :=
  ∀ i, Sp.map σ.toRingEquiv.toRingHom ≫ (F.y i).val.hom ≫ M.cart.hom =
    (F.y (p i)).val.hom ≫ M.cart.hom

/-- Distinct, and Galois independent with full symmetric groups over a
number field. -/
def Independent (g : FiberCover Y x h) (F : ℕ → g.Fiber) : Prop :=
  Function.Injective (fun i => (F i).t) ∧
  ∃ (K : IntermediateField ℚ qbar) (_ : FiniteDimensional ℚ K)
    (M : g.Model K),
    (∀ i, Rational K (F i).t) ∧
    (∀ σ i, ∃ p, M.Acts σ (F i) p) ∧
    ∀ (s : Finset ℕ) (p : ℕ → Equiv.Perm (Fin h)),
      ∃ σ, ∀ i ∈ s, M.Acts σ (F i) (p i)

/-- Distinct fibers chosen from a sequence (equivalently: distinct
parameters, all belonging to the sequence of parameters). The y order
is unconstrained. -/
def Selected (g : FiberCover Y x h) (seq : ℕ → g.Fiber)
    {ι : Type} (F : ι → g.Fiber) : Prop :=
  Function.Injective (fun i => (F i).t) ∧ ∀ i, ∃ n, (F i).t = (seq n).t

/-- Backing for the complex language on maps/fibers. -/
def Backing : Prop :=
  ∀ {Y : Curve} {x : Y.P} {h : ℕ} (g : FiberCover Y x h),
    (𝓝[≠] P1.infty).NeBot ∧
    -- local multiplicity h over ∞ at x
    (∀ U ∈ 𝓝 (Y.atC x),
      ∀ᶠ t in 𝓝[≠] P1.infty,
        Set.ncard (U ∩ g.fc ⁻¹' {t}) = h) ∧
    (∀ t, Unramified g.fc t ↔ Set.ncard (g.fc ⁻¹' {t}) = h) ∧
    (∀ᶠ t in cofinite, Unramified g.fc t) ∧
    IsPathConnected {t | Unramified g.fc t} ∧
    ¬ Unramified g.fc P1.infty ∧
    (∀ t, Unramified g.fc (P1.curve.atC t) ↔ ∃ F : g.Fiber, F.t = t) ∧
    (∀ F : g.Fiber, g.fc ⁻¹' {P1.curve.atC F.t} =
      Set.range (fun i => Y.atC (F.y i))) ∧
    (∀ t, Set.Finite {F : g.Fiber | F.t = t})

/-! ## Elementary helpers -/

lemma pos (g : FiberCover Y x h) : 0 < h :=
  lt_of_lt_of_le (by decide) g.size

namespace Fiber
variable (F G : g.Fiber)

lemma mem (i : Fin h) : g.f.pt (F.y i) = F.t :=
  (F.all _).mpr ⟨_,rfl⟩

lemma atC (i : Fin h) : g.fc (Y.atC (F.y i)) = P1.curve.atC F.t :=
  (SFT.pt_ratMap _ g.f _).trans (by rw [F.mem])

lemma t_ne : P1.curve.atC F.t ≠ P1.infty := by
  intro e
  have same (i) : F.y i = x := Y.atC_injective <| (g.pole _).mp ((F.atC i).trans e)
  have := g.size
  have := F.inj ((same ⟨0,by omega⟩).trans (same ⟨1,by omega⟩).symm)
  simp at this

lemma y_ne (i : Fin h) : F.y i ≠ x :=
  fun e => F.t_ne ((F.atC i).symm.trans ((g.pole _).mpr (congrArg Y.atC e)))

def reorder (σ : Equiv.Perm (Fin h)) : g.Fiber where
  t := F.t
  reg := F.reg
  y := F.y ∘ σ
  inj := F.inj.comp σ.injective
  all a := (F.all a).trans (by rw [σ.surjective.range_comp])

lemma exists_perm (hFG : F.t = G.t) : ∃ σ, G = F.reorder σ := by
  choose p hp using fun i => (F.all _).mp ((G.mem i).trans hFG.symm)
  have : Function.Injective p := by
    intro i j e
    apply G.inj
    rw [← hp i, ← hp j, e]
  let σ := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp this)
  exact ⟨σ, Fiber.ext hFG.symm (funext fun i => (hp i).symm)⟩

end Fiber

lemma finite_t (g : FiberCover Y x h) (t : P1.ratPt) :
    Set.Finite {F : g.Fiber | F.t = t} := by
  by_cases ht : ∃ F : g.Fiber, F.t = t
  · obtain ⟨F,rfl⟩ := ht
    apply (Set.finite_range F.reorder).subset
    intro G (hG : G.t = _)
    obtain ⟨σ,rfl⟩ := F.exists_perm G hG.symm
    exact ⟨σ,rfl⟩
  · push Not at ht
    simp [ht]

lemma tendsto_t (g : FiberCover Y x h) :
    Tendsto (fun F : g.Fiber => F.t) cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton g.finite_t

lemma y_injective {ι : Type} {F : ι → g.Fiber} (hF : Function.Injective (fun i => (F i).t)) :
    Function.Injective (fun p : ι × Fin h => (F p.1).y p.2) := by
  rintro ⟨i,m⟩ ⟨j,n⟩ (e : (F i).y m = (F j).y n)
  obtain rfl := hF (show (F i).t = (F j).t by rw [← (F i).mem m, e, (F j).mem])
  rw [(F i).inj e]

lemma Independent.selected {seq : ℕ → g.Fiber} (hseq : g.Independent seq)
    {ι : Type} (j : ι → ℕ) (hj : Function.Injective j) :
    g.Selected seq (seq ∘ j) :=
  ⟨hseq.1.comp hj, fun i => ⟨j i,rfl⟩⟩

/-- Distinct as points of the model. -/
lemma Model.injective (M : g.Model K) (F : g.Fiber) :
    Function.Injective (fun i => (F.y i).val.hom ≫ M.cart.hom) :=
  fun _ _ e => F.inj ((Y.X.ratEquiv).injective (M.cart.hom_ext e))

lemma Model.Acts.unique {M : g.Model K} {F : g.Fiber}
    {σ : qbar ≃ₐ[K] qbar} {p p' : Equiv.Perm (Fin h)}
    (h : M.Acts σ F p) (h' : M.Acts σ F p') : p = p' :=
  Equiv.ext fun i => M.injective F ((h i).symm.trans (h' i))

end FiberCover

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
