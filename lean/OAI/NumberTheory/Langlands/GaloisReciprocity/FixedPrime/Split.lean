module

public import Mathlib.Analysis.Normed.Field.Basic
public import OAI.NumberTheory.Langlands.RootsBase
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Ring.Lemmas
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Order
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# A splitting open set by counting distinct eigenvalues
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.FixedPrime

open Extensions

open Filter Topology FRep

variable {k G : Type} [NormedField k] [IsAlgClosed k]
  [Group G] [TopologicalSpace G] {X : FRep k G}

private theorem close (h : X.IsContinuous) (g : G) (x : k) (hx : x ∈ X.roots g)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝 g, ∃ y ∈ X.roots u, dist x y < ε := by
  classical
  let B := Module.Free.chooseBasis k X
  have c : Continuous fun u => (X.charpoly u).eval x := by
    unfold FRep.charpoly
    simp_rw [LinearMap.charpoly_def, Matrix.eval_charpoly]
    exact (continuous_const.sub (h.matrix B)).matrix_det
  filter_upwards [c.norm.continuousAt.eventually (gt_mem_nhds (a := ε ^ X.dim) (by
    dsimp only
    rw [(Polynomial.mem_roots (X.charpoly_monic g).ne_zero).mp hx, norm_zero]
    exact pow_pos he _))] with u hu
  by_contra! hno
  apply hu.not_ge
  rw [X.charpoly_eq, ← X.card_roots u]
  clear hu
  generalize X.roots u = S at hno ⊢
  induction S using Multiset.induction with
  | empty => simp
  | cons y s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul]
    rw [pow_succ', ← dist_eq_norm]
    refine mul_le_mul (hno y (by simp)) (ih fun z hz => hno z (by simp [hz]))
      (pow_nonneg he.le _) dist_nonneg

private abbrev support (X : FRep k G) (g : G) : Set k := {x | x ∈ X.roots g}

@[expose] def count (X : FRep k G) (g : G) : ℕ :=
  Nat.card ({x | x ∈ X.roots g} : Set k)

private theorem track (h : X.IsContinuous) (g : G) :
    ∀ᶠ u in 𝓝 g, ∃ f : support X g → support X u,
      Function.Injective f ∧ ∃ ε : ℝ,
        ∀ x : support X g, dist x.1 (f x).1 < ε ∧
          ∀ z : support X g, dist z.1 (f x).1 < ε → z = x := by
  have : Finite (support X g) := (X.roots g).finite_toSet
  have gap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y : support X g,
      x ≠ y → ε + ε < dist x.1 y.1 := by
    simp only [eventually_all]
    intro x y hxy
    apply mem_nhdsWithin_of_mem_nhds
    exact (continuous_id.add continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using dist_pos.mpr (Subtype.coe_injective.ne hxy)))
  obtain ⟨ε, sep, he⟩ := (gap.and self_mem_nhdsWithin).exists
  have step (x : support X g) : ∀ᶠ u in 𝓝 g, ∃ y : support X u, dist x.1 y.1 < ε := by
    filter_upwards [close h g x.1 x.2 he] with u hu
    obtain ⟨y, hy, e⟩ := hu
    exact ⟨⟨y, hy⟩, e⟩
  filter_upwards [eventually_all.mpr step] with u hu
  choose f hf using hu
  have uniq (x z : support X g) (h : dist z.1 (f x).1 < ε) : z = x :=
    by_contra fun ne => (sep z x ne).not_ge
      ((dist_triangle z.1 (f x).1 x.1).trans
        (add_le_add h.le (by rw [dist_comm]; exact (hf x).le)))
  exact ⟨f, fun {x y} e => uniq y x (by rw [← e]; exact hf x), ε,
    fun x => ⟨hf x, uniq x⟩⟩

/-- In an open set, a maximum of the distinct eigenvalue count is attained
on any given dense subset (thanks to lower semicontinuity). -/
theorem peak (h : X.IsContinuous) {U : Set G} (ho : IsOpen U) (hne : U.Nonempty)
    {S : Set G} (d : Dense S) :
    ∃ g ∈ S, g ∈ U ∧ (∀ u ∈ U, count X u ≤ count X g) := by
  classical
  have b : BddAbove (count X '' U) := by
    refine ⟨X.dim, ?_⟩
    rintro _ ⟨g, _, rfl⟩
    rw [count, show {x | x ∈ X.roots g} = (↑(X.roots g).toFinset : Set k) from by ext; simp]
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    simpa [X.card_roots] using (X.roots g).toFinset_card_le
  obtain ⟨y, hy, ey⟩ := Nat.sSup_mem (hne.image _) b
  obtain ⟨g, hg, gy, f, inj, _⟩ :=
    d.inter_nhds_nonempty (inter_mem (ho.mem_nhds hy) (track h y))
  have : Finite (support X g) := (X.roots g).finite_toSet
  exact ⟨g, hg, gy, fun u hu => (le_csSup b ⟨u, hu, rfl⟩).trans
    (ey.symm.le.trans (Nat.card_le_card_of_injective f inj))⟩

variable {K : Type} [Field K] [Algebra K k]

variable (K) in
@[expose] def Splits (X : FRep k G) (g : G) : Prop :=
  ∀ x ∈ X.roots g, x ∈ Set.range (algebraMap K k)

/-- At such a maximum with eigenvalues already over K, the same holds nearby:
there are the same number of distinct eigenvalues, one per small ball;
Galois must preserve each. -/
theorem neighborhood [IsGalois K k] [CharZero k] (h : X.IsContinuous) {g : G}
    (mx : ∀ᶠ u in 𝓝 g, count X u ≤ count X g) (sp : Splits K X g)
    (tr : ∀ u, X.char u ∈ Set.range (algebraMap K k))
    (iso : ∀ σ : Gal(k/K), Isometry σ) :
    ∀ᶠ u in 𝓝 g, Splits K X u := by
  filter_upwards [mx, track h g] with u m t
  obtain ⟨f, inj, ε, e⟩ := t
  have : Finite (support X u) := (X.roots u).finite_toSet
  have surj := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj, (Nat.card_le_card_of_injective f inj).antisymm m⟩).2
  intro y hy
  obtain ⟨x, hx⟩ := surj ⟨y, hy⟩
  have dx : dist x.1 y < ε := by simpa [hx] using (e x).1
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  have r : σ y ∈ X.roots u := by
    have chars : (X.map σ.toRingHom).char = X.char := by
      ext v
      obtain ⟨a, ha⟩ := tr v
      rw [char_map, ← ha]
      exact σ.commutes a
    rw [← roots_eq_of_char_eq chars, roots_map]
    exact Multiset.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨z, hz⟩ := surj ⟨_, r⟩
  have fix := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mp (sp x x.2) σ
  have eq : x = z := by
    apply (e z).2 x
    rw [hz]
    change dist x.1 (σ y) < ε
    rwa [← fix, (iso σ).dist_eq]
  exact congrArg Subtype.val (hz.symm.trans (eq ▸ hx))

omit [TopologicalSpace G] in
theorem Splits.generated {g : G} (s : Splits K X g) {Y}
    (t : X.TensorGenerated Y) : Splits K Y g := by
  induction t with
  | self => exact s
  | one =>
    intro x hx
    rw [roots_one, Multiset.mem_singleton] at hx
    exact ⟨1, by rw [map_one, hx]⟩
  | prod _ _ a b =>
    intro x hx
    rw [roots_prod, Multiset.mem_add] at hx
    exact hx.elim (a x) (b x)
  | tensor _ _ a b =>
    intro x hx
    rw [roots_tensor, Multiset.mem_tensor] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := a y hy
    obtain ⟨z, rfl⟩ := b z hz
    exact ⟨_, map_mul _ y z⟩
  | dual _ a =>
    intro x hx
    rw [roots_dual, Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := a y hy
    exact ⟨_, map_inv₀ _ y⟩
  | sub _ e a => exact fun x hx => a x (Multiset.mem_of_le (e.roots_le g) hx)

end OAI.NumberTheory.Langlands.GaloisReciprocity.FixedPrime
