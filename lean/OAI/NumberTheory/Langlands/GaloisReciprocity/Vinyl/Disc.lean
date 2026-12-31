module

public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.PNT.PNTDensity

/-!
# Finite tables: the reduced disc on a finite quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
open Function _root_.Filter

variable {R : Type} {G : Type} [Group G]

/-- Translation row (indexed here by inverse label). -/
def line (f : G → R) (x : G) : G → R := fun y => f (y * x)

/-- Right translate module. -/
def rows [CommRing R] (f : G → R) : Submodule R (G → R) :=
  Submodule.span R (Set.range (line f))

/-- A reduced Galois table.
The projection from absolute Galois is continuous and surjective
(`GField.continuous_proj`, `GField.surjective_proj`). -/
structure Disc (R : Type) where
  F : GField
  c : F.G → R
  cyclic (x y) : c (x * y) = c (y * x)
  distinct : Injective (line c)

namespace Disc
variable (d : Disc R)

def pair (x y : d.F.G) : R := d.c (x⁻¹ * y)

def play (x : AbsGal ℚ) : R := d.c (d.F.proj x)

/-- The class value at the jth power of arithmetic Frobenius. -/
def sound (v : FinPlace ℚ) (j : ℤ) : R :=
  d.play ((v.loc.galMap (AbsGal.aFrob _)) ^ j)

/-- Inertia maps trivially in this finite quotient. -/
def Unram (v : FinPlace ℚ) : Prop :=
  ∀ x, AbsGal.degree _ x = 1 → d.F.proj (v.loc.galMap x) = 1

structure Small [CommRing R] (r N : ℕ) : Prop where
  bound : Nat.card (rows d.c) ≤ Nat.card R ^ r
  exp (x : d.F.G) : x ^ N = 1

def Even : Prop := ∀ x, d.c x⁻¹ = d.c x

lemma pair_symm (h : d.Even) (x y) : d.pair x y = d.pair y x := by
  unfold pair
  rw [← h, mul_inv_rev, inv_inv]

lemma pair_eq (x) : d.pair x = line d.c x⁻¹ :=
  funext fun _ => d.cyclic _ _

lemma pair_injective : Injective d.pair := by
  intro x y h
  rw [pair_eq, pair_eq] at h
  exact inv_injective (d.distinct h)

lemma pair_rows [CommRing R] :
    Submodule.span R (Set.range d.pair) = rows d.c := by
  rw [show d.pair = _ from funext d.pair_eq]
  change Submodule.span _ (Set.range (line d.c ∘ Inv.inv)) = _
  rw [inv_surjective.range_comp]
  rfl

lemma order [CommRing R] [Finite R] {r N} (h : d.Small r N) :
    Nat.card d.F.G ≤ Nat.card R ^ r := by
  refine le_trans ?_ h.bound
  exact Nat.card_le_card_of_injective
    (fun x => ⟨line d.c x, Submodule.subset_span ⟨_, rfl⟩⟩)
    fun _ _ e => d.distinct (congrArg Subtype.val e)

lemma locally : IsLocallyConstant d.play :=
  fun s => (isOpen_discrete (d.c ⁻¹' s)).preimage d.F.continuous_proj

lemma play_mul (x y) : d.play (x * y) = d.play (y * x) := by
  simp only [play, map_mul]
  exact d.cyclic _ _

lemma conj (x y) : d.play (x * y * x⁻¹) = d.play y := by
  rw [d.play_mul, ← mul_assoc, inv_mul_cancel, one_mul]

lemma even_iff : d.Even ↔ ∀ x, d.play x⁻¹ = d.play x := by
  simp only [play, map_inv]
  exact d.F.surjective_proj.forall

lemma proj_eq (x y) :
    d.F.proj x = d.F.proj y ↔ ∀ z, d.play (z * x) = d.play (z * y) := by
  simp only [play, map_mul]
  refine ⟨fun e _ => by rw [e], fun h => d.distinct (funext fun g => ?_)⟩
  obtain ⟨z, rfl⟩ := d.F.surjective_proj g
  exact h z

lemma trivial (x) :
    d.F.proj x = 1 ↔ ∀ z, d.play (z * x) = d.play z := by
  simpa using d.proj_eq x 1

lemma unram_iff (v : FinPlace ℚ) :
    d.Unram v ↔ ∀ x, AbsGal.degree _ x = 1 →
      ∀ z, d.play (z * v.loc.galMap x) = d.play z := by
  simp [Unram, d.trivial]

lemma record {v : FinPlace ℚ} (h : d.Unram v)
    (σ : AbsGal v.Comp) (n : ℤ) (hs : (AbsGal.degree _ σ).toAdd = n) :
    d.play (v.loc.galMap σ) = d.sound v n := by
  simp only [sound, play]
  congr 1
  rw [← map_zpow]
  apply div_eq_one.mp
  rw [← map_div, ← map_div]
  apply h
  rw [map_div, map_zpow, div_eq_one]
  apply Multiplicative.toAdd.injective
  simp [hs]

end Disc

/-- Two spans of rows have the same size, when rows and columns are
ascribed along surjections. -/
lemma card_via [CommRing R] {X X' Y Y' : Type}
    (k : X → Y → R) (k' : X' → Y' → R)
    (a : X' → X) (ha : Surjective a) (b : Y' → Y) (hb : Surjective b)
    (h : ∀ x y, k' x y = k (a x) (b y)) :
    Nat.card (Submodule.span R (Set.range k)) = Nat.card (Submodule.span R (Set.range k')) := by
  let L := LinearMap.funLeft R R b
  have hl : Injective L := by
    intro x y e
    funext z
    obtain ⟨w, rfl⟩ := hb z
    exact congrFun e w
  have e : k' = L ∘ k ∘ a := funext fun x => funext fun y => h x y
  rw [e, Set.range_comp, ha.range_comp, ← Submodule.map_span]
  exact Nat.card_congr (Submodule.equivMapOfInjective L hl _).toEquiv

namespace Disc
variable (d : Disc R)

lemma card_play [CommRing R] : Nat.card (rows d.play) = Nat.card (rows d.c) := by
  symm
  exact card_via _ _ _ d.F.surjective_proj _ d.F.surjective_proj
    (fun x y => congrArg d.c (map_mul _ y x))

lemma small_iff [CommRing R] (r N : ℕ) :
    d.Small r N ↔ Nat.card (rows d.play) ≤ Nat.card R ^ r ∧
      ∀ x z, d.play (z * x ^ N) = d.play z := by
  rw [card_play]
  simp only [← d.trivial, map_pow]
  refine ⟨fun h => ⟨h.bound, fun x => h.exp _⟩, fun h => ⟨h.1, fun x => ?_⟩⟩
  obtain ⟨y, rfl⟩ := d.F.surjective_proj x
  exact h.2 y

theorem play_injective : Injective (@play R) := by
  intro d e h
  have f : d.F = e.F := by
    apply GField.toLField_injective
    apply LField.U_injective
    ext x
    rw [← d.F.proj_eq_one, ← e.F.proj_eq_one, d.trivial, e.trivial, h]
  rcases d with ⟨F, c, _⟩
  rcases e with ⟨G, b, _⟩
  cases f
  congr
  funext x
  obtain ⟨y, rfl⟩ := F.surjective_proj x
  exact congrFun h y

/-- Two discs agreeing at cofinitely many arithmetic Frobenius samples
agree, *including* their quotient field. -/
theorem unique [PNT.FrobeniusDensity] (e : Disc R)
    (h : ∀ᶠ v in cofinite, d.sound v 1 = e.sound v 1) :
    d = e := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  apply play_injective
  funext x
  have t := PNT.FrobeniusDensity.dense_arithmetic (degreeOne_le_cofinite h)
  change x ∈ {x | d.play x = e.play x}
  refine closure_minimal ?_ (isClosed_eq d.locally.continuous e.locally.continuous) (t x)
  rintro _ ⟨v, hv, g, rfl⟩
  rw [Set.mem_ofPred, conj, conj]
  simpa [sound] using hv

end Disc

open Set in
private theorem quotient (f : AbsGal ℚ → R)
    (lc : IsLocallyConstant f) (cyc : ∀ x y, f (x*y) = f (y*x)) :
    ∃ F : GField, ∀ x, F.proj x = 1 ↔ ∀ z, f (z * x) = f z := by
  let K : Subgroup (AbsGal ℚ) :=
    { carrier := {x | ∀ z, f (z * x) = f z}
      one_mem' := fun z => by simp
      mul_mem' := fun hx hy z => by rw [← mul_assoc, hy, hx]
      inv_mem' := fun {x} hx z => by
        rw [← hx (z * x⁻¹), inv_mul_cancel_right] }
  have kn : K.Normal := ⟨fun x hx y z => by
    rw [← mul_assoc, cyc _ y⁻¹, ← mul_assoc z, ← mul_assoc y⁻¹, hx, cyc,
      mul_inv_cancel_right]⟩
  have ko : IsOpen (K : Set (AbsGal ℚ)) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have op : IsOpen {p : AbsGal ℚ × AbsGal ℚ | f (p.1 * p.2) = f p.1} :=
      (lc.comp_continuous (continuous_fst.mul continuous_snd)).prodMk
        (lc.comp_continuous continuous_fst) {q | q.1 = q.2}
    obtain ⟨u, v, -, ov, hu, hv, h⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := x)) op (by rintro ⟨z, y⟩ ⟨-, rfl⟩; exact hx z)
    exact mem_of_superset (ov.mem_nhds (hv rfl)) fun y hy z =>
      @h (z,y) ⟨hu trivial, hy⟩
  exact ⟨.fixed ⟨K,ko⟩ kn, fun x => by rw [GField.proj_eq_one, GField.U_fixed]; rfl⟩

theorem pressing (f : AbsGal ℚ → R)
    (lc : IsLocallyConstant f) (cyc : ∀ x y, f (x*y) = f (y*x)) :
    ∃ d : Disc R, d.play = f := by
  obtain ⟨F, h⟩ := quotient f lc cyc
  have e (x y) : F.proj x = F.proj y ↔ ∀ z, f (z*x) = f (z*y) := by
    rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul, h]
    refine ⟨fun p z => ?_, fun p z => ?_⟩
    · simpa [← mul_assoc] using p (z*y)
    · rw [← mul_assoc, p, inv_mul_cancel_right]
  choose s hs using F.surjective_proj
  let c := f ∘ s
  have hc (x) : c (F.proj x) = f x := by
    simpa [c] using (e _ _).mp (hs (F.proj x)) 1
  refine ⟨⟨F, c, ?_, ?_⟩, funext hc⟩
  · intro a b
    obtain ⟨x, rfl⟩ := F.surjective_proj a
    obtain ⟨y, rfl⟩ := F.surjective_proj b
    rw [← map_mul, ← map_mul, hc, hc, cyc]
  · intro a b h
    obtain ⟨x, rfl⟩ := F.surjective_proj a
    obtain ⟨y, rfl⟩ := F.surjective_proj b
    refine (e _ _).mpr fun z => ?_
    rw [← hc, ← hc, map_mul, map_mul]
    exact congrFun h (F.proj z)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
