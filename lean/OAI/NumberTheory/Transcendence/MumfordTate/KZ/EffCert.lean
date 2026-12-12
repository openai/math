module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CertIntegral
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffRing
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDeriv
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDet

/-!
# Effective reduction to cubes

Decide integrability and compute a sum of regular cube integrals by
searching rectilinearization certificates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open Geo Effective MeasureTheory

/-- Elementary operations on rational polynomial systems needed here. -/
class PolyAPI : Prop where
  enum : Can (INPUT n m, enumerate (Eqns n m))
  solution : Can (INPUT n m, INPUT p : Eqns n m,
    esa (fun z : BoxSpace n × BoxSpace m => PolyImplicit.Solution p z.1 z.2))

attribute [local effect] PolyAPI.solution

/-! ## Represent a leaf by its components -/

instance repLeaf (n) : ERep (Leaf n) where
  task l := getE l.m ∧ₑ getE l.p ∧ₑ esa l.y ∧ₑ getE l.row

@[effect] theorem leaf_proj : Can (ALL n, INPUT l : Leaf n,
    getE l.m ∧ₑ getE l.p ∧ₑ esa l.y ∧ₑ getE l.row) := by
  eff_intro n (l, h)
  eff_apply h

@[effect] theorem leaf_mk : Can (ALL n, INPUT m, INPUT p, SAINPUT y : BoxSpace n → BoxSpace m,
    INPUT i, getE (Leaf.mk m p y i)) := by
  eff_intro' n m p y i
  eff_rep
  dsimp
  eff

variable [ESATheory]

@[effect] theorem leaf_val : Can (ALL n, INPUT l : Leaf n, esa l.val) := by
  unfold Leaf.val
  esa_eff

@[effect] theorem tile_esa : Can (INPUT n, esa (fun x => x ∈ @tile n)) := by
  simp only [mem_tile, mem_Icc]
  esa_eff

@[effect] theorem box_esa : Can (INPUT n, esa (fun x => x ∈ @box n)) := by
  simp only [mem_box, mem_Ioo]
  esa_eff

/-! ## Certificate checks -/

@[effect] theorem leaf_valid [PolyAPI] :
    Can (INPUT n, INPUT l : Leaf n, esaC l.valid) := by
  unfold Leaf.valid
  esa_eff

@[effect] theorem jac_esa :
    Can (INPUT n, SAINPUT τ : MapBox n, esa (jac τ)) := by
  eff_intro' n τ
  esa_via fun x =>
    (Matrix.of fun i j => fderiv ℝ τ x (Pi.single j 1) i).det
  · esa_eff
  · funext x
    unfold jac
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    rfl

@[effect] theorem pulling_esa :
    Can (INPUT n, SAINPUT τ : MapBox n, SAINPUT f : BoxSpace n → ℝ, esa (pulling f τ)) := by
  unfold pulling
  esa_eff

@[effect] theorem param_esa :
    Can (INPUT n, SAINPUT τ : MapBox n, esaC (Param τ)) := by
  unfold Param InjOn
  esa_eff

@[effect] theorem pole_esa :
    Can (INPUT n, SAINPUT f : BoxSpace n → ℝ, esaC (Pole f)) := by
  unfold Pole
  esa_eff

@[effect] theorem fail_dec :
    Can (INPUT n, SAINPUT τ : MapBox n, SAINPUT f : BoxSpace n → ℝ, getE (Fail f τ)) := by
  eff_intro' n τ f
  eff_apply esa.decide
  unfold Fail
  esa_eff

variable [PolyAPI]

theorem pass_dec :
    Can (INPUT n k, SAINPUT f : BoxSpace n → ℝ,
      ALL t : Fin k → MapBox n, (INPUT i, esa (t i)) ⟶ₑ
      INPUT l : Fin k → Leaf n, getE (Pass f t l)) := by
  eff_intro' n k f t l
  eff_apply esa.decide
  simp only [Pass, EqOn, Pairwise, Function.onFun, Set.disjoint_left]
  esa_eff

/-! ## Enumerating certificates -/

abbrev ChartMap (n : ℕ) := SAMap (BoxSpace n) (BoxSpace n)
abbrev NamedLeaf (n : ℕ) := {l : Leaf n // SA ∅ l.y}

@[effect] theorem enum_leaf : Can (INPUT n, enumerate (NamedLeaf n)) := by
  eff_intro n
  eff_enum fun p : (Σ m, Eqns n m × SAMap (BoxSpace n) (BoxSpace m) × Fin m) =>
    (⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, p.2.2.1.sa⟩ : NamedLeaf n)
  · rintro ⟨⟨m, p, y, i⟩, h⟩
    exact ⟨⟨m, p, ⟨y, h⟩, i⟩, rfl⟩
  · eff [PolyAPI.enum]
  · esa_eff

abbrev GoodCode (n : ℕ) := Σ k, (Fin k → ChartMap n) × (Fin k → NamedLeaf n)

variable {n : ℕ}

def GoodCode.maps (c : GoodCode n) (i : Fin c.1) : MapBox n := c.2.1 i
def GoodCode.leaves (c : GoodCode n) (i : Fin c.1) : Leaf n := c.2.2 i

def Success (f : BoxSpace n → ℝ) (c : GoodCode n) := Pass f c.maps c.leaves

@[effect] theorem dec_success :
    Can (INPUT n, SAINPUT f : BoxSpace n → ℝ, INPUT c, getE (Success f c)) := by
  eff_intro' n f c
  eff_apply pass_dec n c.1 f c.maps c.leaves
  all_goals esa_eff (unfoldVal := GoodCode.maps) (unfoldVal := GoodCode.leaves)

omit [PolyAPI] in
theorem Success.sound {f : BoxSpace n → ℝ} {c} (h : Success f c) :
    Integrable f ∧ (∫ x, f x) = ∑ i, (c.leaves i).integral :=
  Pass.sound h fun i => (c.2.1 i).sa

omit [PolyAPI] in
theorem alternatives {f : BoxSpace n → ℝ} (hf : SA ∅ f) :
    (∃ c, Success f c) ∨ (∃ m : ChartMap n, Fail f m) := by
  rcases certificates hf with ⟨k, t, l, ht, hl, h⟩|⟨τ, hτ, h⟩
  · exact .inl ⟨⟨k, fun i => ⟨_, ht i⟩, fun i => ⟨_, hl i⟩⟩, h⟩
  · exact .inr ⟨⟨τ, hτ⟩, h⟩

@[local effect] theorem dec_integrable :
    Can (INPUT n, SAINPUT f : BoxSpace n → ℝ, getE (Integrable f)) := by
  eff_intro' n f
  eff_or h : (∃ c, Success f c) | h : (∃ m : ChartMap n, Fail f m)
  · exact alternatives (by esa_sa)
  · eff
  · esa_eff
  · eff_true
    exact h.elim fun _ hc => hc.sound.1
  · eff_false
    exact h.elim fun _ hm => hm.not_integrable

theorem search_success :
    Can (INPUT n, SAINPUT f : BoxSpace n → ℝ, ALL _ : Integrable f,
      FIND c, Success f c) := by
  eff_intro' n f hi
  eff_search
  · exact (alternatives (by esa_sa)).resolve_right
      (fun ⟨_, hm⟩ => hm.not_integrable hi)
  · eff
  · eff

/-- Compute a representation of this integral as a sum of cube integrals
of implicit-function branches (one per leaf). -/
theorem cubes :
    Can (INPUT n, SAINPUT f : BoxSpace n → ℝ, ALL _ : Integrable f,
      SOME (k : ℕ) (l : Fin k → Leaf n),
        ensureE ((∀ i, (l i).valid) ∧ (∫ x, f x) = ∑ i, (l i).integral)
          (getE k ∧ₑ getE l)) := by
  eff_intro' n f hi
  eff_obtain c hc := search_success n f hi
  · eff
  · eff
  eff_use c.1
  eff_use c.leaves
  eff_split
  · unfold GoodCode.leaves
    eff
  · exact ⟨fun i => (hc.1 i).2.1, hc.sound.2⟩

/-! ## Enumerate periods -/

@[local effect] theorem dec_integrable_complex :
    Can (INPUT n, SAINPUT f : BoxSpace n → ℂ, getE (Integrable f)) := by
  eff_intro' n f
  eff_via (Integrable (fun x => (f x).re) ∧ Integrable (fun x => (f x).im))
  · esa_eff
  · simp only [← memLp_one_iff_integrable]
    exact propext (memLp_re_im_iff (f := f))

open KZ

@[effect] theorem enum_periodRing : Can (enumerate periodRing) := by
  eff_enum fun s : Σ n, {f : SAMap (BoxSpace n) ℂ // Integrable f} =>
    ⟨_, integral_mem_periodRing s.2.1.sa s.2.2⟩
  · intro z
    obtain ⟨n, f, hf, hi, h⟩ := exists_integrates z.property
    exact ⟨⟨n, ⟨⟨f, hf⟩, hi⟩⟩, Subtype.ext h⟩
  · esa_eff
  · eff_intro s
    eff_rep
    eff_apply kz.intro s.1 s.2.1 _ ⟨s.2.2, rfl⟩
    · eff
    · esa_eff

@[effect] theorem enum_periodField : Can (enumerate periodField) :=
  kzFrac.enum.mp enum_periodRing

end OAI.NumberTheory.Transcendence.Rect
