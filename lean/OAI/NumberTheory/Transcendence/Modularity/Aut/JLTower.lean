module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBasic
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.IsUniformGroup.Basic


@[expose] public section
noncomputable section

open Filter Function
open scoped Pointwise Topology

namespace OAI.NumberTheory.Transcendence.Modularity.JL

variable {G : Type} [Group G] {X : Type}

section
variable [MulAction G X]

variable (X) in
/-- Orbits (level space). -/
abbrev Orb (K : Subgroup G) := MulAction.orbitRel.Quotient K X

namespace Orb

def mk (K : Subgroup G) (x : X) : Orb X K := Quotient.mk _ x

variable {J K : Subgroup G}

lemma mk_surjective : Surjective (mk K : X → _) := Quotient.mk_surjective

lemma mk_eq_mk {x y : X} : mk K x = mk K y ↔ ∃ g ∈ K, g • x = y := by
  rw [eq_comm]
  exact Quotient.eq.trans (MulAction.mem_orbit_iff.trans
    ⟨fun ⟨g, h⟩ ↦ ⟨g, g.property, h⟩, fun ⟨g, h, h'⟩ ↦ ⟨⟨g, h⟩, h'⟩⟩)

lemma mk_smul {g : G} (h : g ∈ K) (x : X) : mk K (g • x) = mk K x :=
  Eq.symm <| mk_eq_mk.mpr ⟨g, h, rfl⟩

def drop (h : J ≤ K) : Orb X J → Orb X K :=
  Quotient.lift (mk K) fun _ _ he ↦ by
    obtain ⟨g, hg, h'⟩ := mk_eq_mk.mp (Quotient.sound he)
    exact mk_eq_mk.mpr ⟨g, h hg, h'⟩

@[simp] lemma drop_mk (h : J ≤ K) (x : X) : drop h (mk J x) = mk K x := rfl

end Orb

variable (X)

/-- Triviality of stabilizers (not necessarily neatness in the
arithmetic-group sense). -/
def Neat (K : Subgroup G) : Prop := ∀ x : X, ∀ g ∈ K, g • x = x → g = 1

abbrev Fix (J : Subgroup G) (g : G) (K : Subgroup G) :=
  {a : Orb X J // ∃ x, Orb.mk J x = a ∧ Orb.mk K (g⁻¹ • x) = Orb.mk K x}

end

/-- Our notation for Γ\G with left action by inverse right translation. -/
abbrev Z (Γ : Subgroup G) := G ⧸ Γ

namespace Z

def mk (Γ : Subgroup G) (x : G) : Z Γ := (↑(x⁻¹) : G ⧸ Γ)

variable {Γ : Subgroup G}

lemma mk_surjective : Surjective (mk Γ) := QuotientGroup.mk_surjective.comp inv_surjective

lemma mk_eq_mk {x y : G} : mk Γ x = mk Γ y ↔ y * x⁻¹ ∈ Γ := by
  rw [eq_comm, mk, mk, QuotientGroup.eq, inv_inv]

lemma mk_mul (x y : G) : mk Γ (x * y) = y⁻¹ • mk Γ x := by
  unfold mk; rw [mul_inv_rev]; rfl

lemma smul_mk (g x : G) : g • mk Γ x = mk Γ (x * g⁻¹) := by rw [mk_mul, inv_inv]

lemma open_mk [TopologicalSpace G] [IsTopologicalGroup G] : IsOpenMap (mk Γ) :=
  QuotientGroup.isOpenMap_coe.comp (Homeomorph.inv _).isOpenMap

end Z

variable [TopologicalSpace G]

/-- The cocompact-discrete condition. -/
structure UnifLat (Γ : Subgroup G) : Prop where
  discrete : DiscreteTopology Γ
  compact : CompactSpace (Z Γ)

namespace UnifLat

open Set

variable [IsTopologicalGroup G] {Γ : Subgroup G}

theorem finite_inter [T2Space G] (h : UnifLat Γ) {C : Set G} (hc : IsCompact C) :
    (C ∩ (Γ : Set G)).Finite := by
  have := h.discrete
  exact (hc.inter_right Subgroup.isClosed_of_discreteTopology).finite <|
    (show IsDiscrete (Γ : Set G) from ⟨h.discrete⟩).mono inter_subset_right

theorem compact_reps [LocallyCompactSpace G] (h : UnifLat Γ) :
    ∃ C : Set G, IsCompact C ∧ ∀ z : Z Γ, ∃ x ∈ C, Z.mk Γ x = z := by
  have := h.compact
  choose x hx using (Z.mk_surjective (Γ := Γ))
  choose c hc hn using fun z => exists_compact_mem_nhds (x z)
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun z => Z.mk Γ '' c z) fun z _ =>
    by simpa only [hx] using Z.open_mk (Γ := Γ) |>.image_mem_nhds (hn z)
  refine ⟨⋃ z ∈ s, c z, s.finite_toSet.isCompact_biUnion (fun z _ => hc z), fun z => ?_⟩
  obtain ⟨i, h'⟩ := mem_iUnion.mp (hs <| mem_univ z)
  obtain ⟨hi, y, hy, e⟩ := mem_iUnion.mp h'
  exact ⟨y, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hy⟩⟩, e⟩

theorem finite_orb (h : UnifLat Γ) {K : Subgroup G} (hk : IsOpen (K : Set G)) :
    Finite (Orb (Z Γ) K) := by
  have := h.compact
  let U (z : Z Γ) := {y : Z Γ | Orb.mk K z = Orb.mk K y}
  have un (z) : U z ∈ 𝓝 z := by
    obtain ⟨x, rfl⟩ := Z.mk_surjective z
    have nh := hk.preimage (continuous_const.mul continuous_id :
      Continuous fun y => x⁻¹ * y) |>.mem_nhds (x := x) (by simp)
    filter_upwards [Z.open_mk (Γ := Γ) |>.image_mem_nhds nh]
    rintro _ ⟨y, (hy : _ ∈ K), rfl⟩
    exact Orb.mk_eq_mk.mpr ⟨_, K.inv_mem hy, by rw [← Z.mk_mul]; simp⟩
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover U (fun z _ => un z)
  refine Finite.of_surjective (fun z : s => Orb.mk K z.val) ?_
  intro a
  obtain ⟨y, rfl⟩ := Orb.mk_surjective a
  obtain ⟨z, hz, e⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact ⟨⟨z, hz⟩, e⟩

variable [T2Space G] [LocallyCompactSpace G]
  {P : Type} [TopologicalSpace P] [T2Space P]

/-- Avoidance by shrinking. If acting elements in a compact set
can only have fixed points on Z for the "good" elements whenever
a local condition holds, then an open relaxation still suffices,
provided goodness per fixed conjugacy class. The hypothesis below
spells out a slightly customized version of this. -/
theorem avoidance (h : UnifLat Γ) {C : Set G} (hc : IsCompact C)
    {p : G → P} (hp : Continuous p) (L : Set P) (good : G → Prop)
    (ok : ∀ r ∈ Γ, ∀ (x y : G), p (x⁻¹ * r * x) ∈ L → good (y⁻¹ * r * y)) :
    ∃ U : Set P, IsOpen U ∧ L ⊆ U ∧
      ∀ g ∈ C, p g ∈ U → ∀ z : Z Γ, g • z = z → good g := by
  obtain ⟨D, hD, hd⟩ := h.compact_reps
  let F := {r ∈ D * C * D⁻¹ ∩ (Γ : Set G) | ¬ ∀ y, good (y⁻¹ * r * y)}
  have hf : F.Finite := (h.finite_inter ((hD.mul hc).mul hD.inv)).subset (sep_subset _ _)
  let bad := ⋃ r ∈ F, (fun x => p (x⁻¹ * r * x)) '' D
  refine ⟨badᶜ, ?_, ?_, ?_⟩
  · exact (hf.isCompact_biUnion (fun r _ => hD.image (hp.comp (by fun_prop)))).isClosed.isOpen_compl
  · intro a ha hb
    obtain ⟨r, hr, x, _, rfl⟩ := mem_iUnion₂.mp hb
    exact hr.2 fun y => ok r hr.1.2 x y ha
  · intro g hg hp z hz
    obtain ⟨x, hx, rfl⟩ := hd z
    rw [Z.smul_mk, Z.mk_eq_mk] at hz
    let r := x * g * x⁻¹
    have hr : r ∈ D * C * D⁻¹ ∩ (Γ : Set G) :=
      ⟨mul_mem_mul (mul_mem_mul hx hg) (inv_mem_inv.mpr hx), by
        change x * g * x⁻¹ ∈ Γ
        simpa only [mul_inv_rev, inv_inv, ← mul_assoc] using hz⟩
    have e : x⁻¹ * r * x = g := by simp [r, mul_assoc]
    by_contra hn
    exact hp <| mem_iUnion₂.mpr
      ⟨r, ⟨hr, fun h' => hn (e ▸ h' x)⟩, x, hx, congrArg p e⟩

theorem neat_of_local [Group P] (h : UnifLat Γ) {K : Subgroup G} (hk : K.IsCO)
    (f : G →* P) (hc : Continuous f) (inj : ∀ r ∈ Γ, f r = 1 → r = 1) :
    ∃ U ∈ 𝓝 (1 : P), ∀ J : Subgroup G, J ≤ K → (J : Set G) ⊆ f ⁻¹' U → Neat (Z Γ) J := by
  obtain ⟨U, ho, h1, hn⟩ := h.avoidance hk.isCompact hc {1} (· = 1) (by
    intro r hr x y eq
    change _ = _ at eq
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at eq
    rw [inj _ hr eq]
    simp)
  exact ⟨U, ho.mem_nhds (h1 rfl), fun J hj hu z g hg => hn _ (hj hg) (hu hg) z⟩

theorem exists_neat [TotallyDisconnectedSpace G] (h : UnifLat Γ)
    {s : Set G} (hs : s ∈ 𝓝 (1 : G)) :
    ∃ J : Subgroup G, J.IsCO ∧ Neat (Z Γ) J ∧ (J : Set G) ⊆ s := by
  obtain ⟨K, hk, hks⟩ := Subgroup.exists_co hs
  obtain ⟨U, hu, hn⟩ := h.neat_of_local hk (MonoidHom.id G) continuous_id (by simp)
  obtain ⟨J, hj, hj'⟩ := Subgroup.exists_co (inter_mem hk.nhds hu)
  exact ⟨J, hj, hn _ (fun _ h => (hj' h).1) (fun _ h => (hj' h).2), fun _ h => hks (hj' h).1⟩

end UnifLat

section
variable [MulAction G X] {R : Type} [CommRing R]

/-- Uniform (right) smoothness for a function. -/
def SmoothFn (G : Type) [Group G] [TopologicalSpace G] [MulAction G X]
    {A : Type*} (f : X → A) : Prop :=
  ∀ᶠ g in 𝓝 (1 : G), ∀ x, f (g • x) = f x

variable (G X R) in
def smoothFns : Submodule R (X → R) where
  carrier := {f | SmoothFn G f}
  zero_mem' := .of_forall fun _ _ => rfl
  add_mem' {_ _} h h' := (h.and h').mono fun _ ⟨h, h'⟩ x => congrArg₂ (· + ·) (h x) (h' x)
  smul_mem' c {_} h := h.mono fun _ h x => congrArg (c • ·) (h x)

variable [IsTopologicalGroup G]

variable (G X R) in
/-- Smooth functions representation. -/
def B : Rep.{0} R G :=
  .of (X := smoothFns G X R) {
    toFun g := {
      toFun f := ⟨fun x => f.1 (g⁻¹ • x), by
        have hf : SmoothFn G f.1 := f.2
        have t : Tendsto (fun k => g⁻¹ * k * g) (𝓝 1) (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := g⁻¹)).mul (tendsto_id (x := (𝓝 (1 : G))))).mul
            (tendsto_const_nhds (x := g))
        exact (t.eventually hf).mono fun k hk x => by
          simpa only [mul_smul, smul_inv_smul] using hk (g⁻¹ • x)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    map_one' := by ext; simp
    map_mul' _ _ := by ext; simp [mul_smul] }

namespace B

lemma ext {f g : B G X R} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

def forget : (B G X R) →ₗ[R] (X → R) :=
  (smoothFns G X R).subtype

lemma forget_eq (f : B G X R) : forget f = f.1 := rfl

lemma smooth (f : B G X R) : SmoothFn G f.1 := f.2

lemma action (g : G) (f : B G X R) (x : X) :
    ((B G X R).ρ g f).1 x = f.1 (g⁻¹ • x) := rfl

lemma action_Z {Γ : Subgroup G} (g : G) (f : B G (Z Γ) R) (x : G) :
    ((B G (Z Γ) R).ρ g f).1 (Z.mk Γ x) = f.1 (Z.mk Γ (x * g)) := by
  rw [Z.mk_mul]; rfl

lemma action_invariant (f : B G X R) :
    ∀ᶠ g in 𝓝 (1 : G), (B G X R).ρ g f = f :=
  (smooth f).mono fun g h => ext fun x => by
    rw [action, ← h (g⁻¹ • x), smul_inv_smul]

end B
end

end OAI.NumberTheory.Transcendence.Modularity.JL
