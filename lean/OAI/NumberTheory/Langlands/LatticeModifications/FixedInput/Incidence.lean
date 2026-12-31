module

public import OAI.NumberTheory.Langlands.LatticeModifications.Contrast

/-!
# Fixed-input example: incidence

Rank two, projective line of first choices; second line
in `Q ⊕ K`. Equations for the graph of exchange and
the extra vertical component, as in §3's lattice calculation
and §15's general framework. Lattice interpretation in
`FixedInput.Exchange`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FixedInput

section

open Contrast AG _root_.CategoryTheory Space

@[expose] public section

variable (k : Type) [Field k]

abbrev X := (basePair k).space
abbrev P : Pair (X k) := (basePair k).next
abbrev Center := (P k).space

/-- Return section. -/
abbrev ret : X k ⟶ Center k := (P k).zero

/-- Ambient of incidence; point (c, z). -/
abbrev Amb := Center k ×ₛ X k
abbrev Square := X k ×ₛ X k

def graph : Center k ⟶ Amb k :=
  prod.lift (𝟙 _) (P k).π

def vert : Square k ⟶ Amb k :=
  prod.map (ret k) (𝟙 _)

def verticalMap : (P k).K.sheaf ⟶ ((basePair k).K.pull (P k).π).sheaf :=
  Grass.ι _ 1 ≫ (QC.pull (P k).π).map (QC.snd _ _)

def diagonalMap :
    ((basePair k).K.pull (prod.fst : Square k ⟶ X k)).sheaf ⟶
      ((basePair k).Q.pull prod.snd).sheaf :=
  (QC.pull prod.fst).map (Grass.ι _ 1) ≫ (QC.pull prod.snd).map (Grass.q _ 1)

variable {k} {A : CommAlgCat.{0} k}

abbrev K (y : X k A) : Submodule A (A × A) := y.pt.kernel
abbrev Q (y : X k A) := (A × A) ⧸ K y
abbrev ell (c : Center k A) : Submodule A (Q c.base × K c.base) := c.pt.kernel

def a (c : Center k A) : ell c →ₗ[A] K c.base :=
  (verticalMap k).appL c

def b (y z : X k A) : K y →ₗ[A] Q z :=
  (diagonalMap k).appL (y, z)

/-- Incidence equation (maps of lines). -/
def Inc (c : Center k A) (z : X k A) : Prop := b c.base z ∘ₗ a c = 0

variable (k) in
structure Equations : Prop where
  vertical {A : CommAlgCat.{0} k} (c : Center k A) :
    a c = 0 ↔ c = (ret k).app c.base
  diagonal {A : CommAlgCat.{0} k} (y z : X k A) :
    b y z = 0 ↔ y = z
  where_a {A : CommAlgCat.{0} k} (c : Center k A) (z : X k A) :
    Function.Bijective (a c) →
      (Inc c z ↔ c.base = z)
  where_b {A : CommAlgCat.{0} k} (c : Center k A) (z : X k A) :
    Function.Bijective (b c.base z) →
      (Inc c z ↔ c = (ret k).app c.base)
  fields {F : Type} [Field F] [Algebra k F]
      (c : Center k (CommAlgCat.of k F)) (z : X k (CommAlgCat.of k F)) :
    Inc c z ↔ c.base = z ∨ c = (ret k).app c.base

end

variable {k : Type} [Field k] {A : CommAlgCat.{0} k}

lemma point_eq {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {d : ℕ} (x y : QuotientPoint R M d) (h : x.kernel ≤ y.kernel) : x = y := by
  have inj := x.hasRank.injective_of_surjective y.hasRank (Submodule.factor_surjective h)
  refine QuotientPoint.ext (h.antisymm ?_)
  intro m hm
  refine (Submodule.Quotient.mk_eq_zero x.kernel).mp (show x.kernel.mkQ m = 0 from inj ?_)
  rw [Submodule.factor_mk, map_zero]
  exact (Submodule.Quotient.mk_eq_zero y.kernel).mpr hm

public lemma ell_ret (y : X k A) (v : Q y × K y) :
    v ∈ ell ((ret k).app y) ↔ v.2 = 0 := Iff.rfl

lemma vertical (c : Center k A) : a c = 0 ↔ c = (ret k).app c.base := by
  constructor
  · intro h
    suffices c.pt = ((ret k).app c.base).pt from congrArg (Grass.Point.mk c.base) this
    apply point_eq
    intro v hv
    refine (ell_ret c.base v).mpr ?_
    change a c ⟨v, hv⟩ = 0
    rw [h]; rfl
  · intro h
    rw [h]
    refine LinearMap.ext fun v => ?_
    exact (ell_ret c.base v.val).mp v.property

lemma diagonal (y z : X k A) : b y z = 0 ↔ y = z := by
  constructor
  · intro h
    suffices y.pt = z.pt from congrArg (Grass.Point.mk y.base) this
    apply point_eq
    intro v hv
    refine (Submodule.Quotient.mk_eq_zero (K z)).mp ?_
    change b y z ⟨v, hv⟩ = 0
    rw [h]; rfl
  · rintro rfl
    exact LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero (K y)).mpr v.property

lemma where_a (c : Center k A) (z : X k A) (h : Function.Surjective (a c)) :
    Inc c z ↔ c.base = z := by
  rw [← diagonal, Inc]
  constructor
  · intro e; apply LinearMap.ext; intro y
    obtain ⟨v, rfl⟩ := h y
    exact LinearMap.congr_fun e v
  · intro e; rw [e, LinearMap.zero_comp]

lemma where_b (c : Center k A) (z : X k A) (h : Function.Injective (b c.base z)) :
    Inc c z ↔ c = (ret k).app c.base := by
  rw [← vertical, Inc]
  constructor
  · intro e; apply LinearMap.ext; intro y
    apply h
    rw [LinearMap.zero_apply, map_zero]
    exact LinearMap.congr_fun e y
  · intro e; rw [e, LinearMap.comp_zero]

public lemma rankK (y : X k A) : HasRank A (K y) 1 :=
  (basePair k).K.isLine y

lemma surj_of_one {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (hR : IsField R) (rank : HasRank R N 1)
    (f : M →ₗ[R] N) (ne : f ≠ 0) : Function.Surjective f := by
  let := hR.toField
  exact surjective_of_nonzero_of_finrank_eq_one rank.finrank ne

set_option backward.isDefEq.respectTransparency.types false in
lemma where_field (h : IsField A) (c : Center k A) (z : X k A) :
    Inc c z ↔ c.base = z ∨ c = (ret k).app c.base := by
  rw [← vertical]
  by_cases e : a c = 0
  · rw [Inc, e, LinearMap.comp_zero]
    simp
  · have surj := @surj_of_one _ _ _ (_) (_) (_) (_) (_) h (rankK c.base) (a c) e
    rw [where_a c z surj, or_iff_left e]

variable (k)

public theorem equations : Equations k where
  vertical := vertical
  diagonal := diagonal
  where_a c z h := where_a c z h.2
  where_b c z h := where_b c z h.1
  fields {F} _ _ c z := where_field (A := CommAlgCat.of k F) (Field.toIsField F) c z


end

/-! ## Degree effect on the volume (statement) -/

open _root_.CategoryTheory Filter AG Space Contrast Euler Vol
open scoped Topology

variable (k : Type) [Field k]

@[expose] public section

/-- Along with `Equations`, identifies graph and vertical components. -/
structure Components : Prop extends Equations k where
  base : IntegralDim (X k) 1
  source : IntegralDim (Center k) 2
  square : IntegralDim (Square k) 2
  closedReturn : ClosedImm (ret k)
  closedGraph : ClosedImm (graph k)
  closedVert : ClosedImm (vert k)
  offReturn : ∃ c : Center k (CommAlgCat.of k k), c ≠ (ret k).app c.base
  offDiagonal : ∃ y z : X k (CommAlgCat.of k k), y ≠ z

variable {k} in
def strict (h : Components k) : Cycle (Amb k) 2 :=
  [⟨_, h.source.toProperDim, graph k, 1⟩]

variable {k} in
def incidence (h : Components k) : Cycle (Amb k) 2 :=
  ⟨_, h.square.toProperDim, vert k, 1⟩ :: strict h

def B : R (X k) := c (basePair k).Q.cls
def A : R (Center k) := c (P k).K.cls

/-- On the final factor, use c₁(Q) (negative subline class). -/
def H (l m t : ℝ) : R (Amb k) :=
  bc prod.fst ((l + t) • A k + (-m) • bc (P k).π (B k)) + t • bc prod.snd (B k)

structure Effect : Prop where
  components : Components k
  degree (l m t : ℝ) :
    integral (incidence components) (dp 2 (H k l m t)) -
    integral (strict components) (dp 2 (H k l m t)) =
      t * (l - m + t)
  volume_ne (l m t : ℝ) (hne : t * (l - m + t) ≠ 0)
    (E : Fin 2 → QC (Amb k)) (hE : ∀ i, (E i).HasRank 1)
    (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) :
    ∀ᶠ j in 𝓝[>] (0 : ℝ),
      volume E (incidence components) (fun _ => 1) (H k l m t) w j ≠
      volume E (strict components) (fun _ => 1) (H k l m t) w j

/-- Tₓ (index 0) and Tᵧ (index 1), pulled to ambient and dualized for `volume_ne`. -/
def directions (i : Fin 2) : QC.Line (Amb k) :=
  let tx := (P k).K.dual.mul (P k).Q
  let ty := ((basePair k).K.dual.mul (basePair k).Q).pull (P k).π
  ((if i = 0 then tx else ty).pull prod.fst).dual

end

end OAI.NumberTheory.Langlands.LatticeModifications.FixedInput
