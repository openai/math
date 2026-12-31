module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Box.Moves
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Blade
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Koszul segments and convoy

Part of the grid construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Cube Filter Box

variable {n k : ℕ} {t u h : ℚ} {s r : Vtx (n+1)}

def sprout (h : ℚ) (s : Vtx (n+1)) (j : Fin (n+1)) : ℚ :=
  if s j then h else 0

lemma sprout_bot : sprout h (⊥ : Vtx (n+1)) = 0 := by
  ext
  simp [sprout]

lemma sprout_nn (hh : 0 ≤ h) (s : Vtx (n+1)) (j) : 0 ≤ sprout h s j := by
  unfold sprout
  split <;> simp [hh]

lemma sum_sprout : ∑ j, sprout h s j = level s • h := by
  rw [level, Finset.sum_smul]
  simp [sprout, ite_smul]

/-- Segments traversed from the source cell. Kept opaque as reduction of a
concrete chip index set is expensive. -/
def band (h : ℚ) (x : idx n k t) : Vtx (n+1) → Finset (Keys (n+1) k) :=
  Classical.choose (@exists_eq _ (sectionAt k h (point n k t x)))

lemma band_eq (h : ℚ) (x : idx n k t) : band h x = sectionAt k h (point n k t x) :=
  Classical.choose_spec (@exists_eq _ (sectionAt k h (point n k t x)))

lemma band_bot (x : idx n k t) : band h x ⊥ = ∅ := by
  simp [band_eq, sectionAt]

lemma band_mono (x : idx n k t) (hs : s ≤ r) :
    band h x s ⊆ band h x r := by
  simp only [band_eq, sectionAt]
  apply Finset.monotone_filter_right
  rintro j _ ⟨a, b⟩
  exact ⟨Bool.le_iff_imp.mp (hs _) a, b⟩

lemma band_disjoint (x : idx n k t) (s : Vtx (n+1)) :
    Disjoint (keys n k t x) (band h x s) := by
  simp only [keys, band_eq, sectionAt, Finset.disjoint_left, Finset.mem_filter]
  exact fun _ p q => p.2.not_ge q.2.2.1

lemma band_union {x : idx n k t} {y : idx n k u}
    (hy : Shifts _ _ (sprout h s) x y) :
    keys n k t x ∪ band h x s = keys n k u y := by
  ext j
  simp only [keys, band_eq, sectionAt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, ← hy j.1]
  by_cases a : s j.1
  · simp only [sprout, a, true_and, ↓reduceIte]
    omega
  · simp [sprout, a, count]

lemma band_diff {v : ℚ} {x : idx n k t} {y : idx n k u} {z : idx n k v}
    (hy : Shifts _ _ (sprout h s) x y) (hz : Shifts _ _ (sprout h r) x z) :
    band h x r \ band h x s = keys n k v z \ keys n k u y := by
  rw [← band_union hy, ← band_union hz]
  ext j
  by_cases a : j ∈ keys n k t x
  · simp [a, Finset.disjoint_left.mp (band_disjoint x r) a]
  · simp [a]

lemma shifts_diff {v : ℚ} {x : idx n k t} {y : idx n k u} {z : idx n k v}
    (hr : s ≤ r)
    (hy : Shifts _ _ (sprout h s) x y) (hz : Shifts _ _ (sprout h r) x z) :
    Shifts _ _ (sprout h r - sprout h s) y z := by
  intro j
  rw [Pi.sub_apply, ← hz, ← hy]
  simp only [sprout]
  have le := hr j
  revert le
  cases s j <;> cases r j <;> simp [count]

variable (n t)

lemma ample (hh : 0 ≤ h) :
    ∀ᶠ k in atTop, ∀ x : idx n k t, ∀ j, point n k t x j + count k h ≤ span k := by
  let u := t + ∑ j, sprout h (⊤ : Vtx (n+1)) j
  filter_upwards [moves (sprout_nn hh ⊤) (rfl : t + ∑ _, _ = u), point_le n u] with k hk hp
  intro x j
  obtain ⟨y,hy⟩ := hk x
  have e : sprout h (⊤ : Vtx (n+1)) j = h := by simp [sprout]
  have d := hy j
  rw [e] at d
  exact d.le.trans (hp y j)

lemma band_card (hh : 0 ≤ h) : ∀ᶠ k in atTop, ∀ s, ∀ x : idx n k t,
    ((band h x s).card : ℚ) = (level s : ℚ) * h * k.factorial := by
  refine eventually_all.mpr fun s => ?_
  let u := t + ∑ j, sprout h s j
  filter_upwards [moves (sprout_nn hh s) (t := t) rfl, keys_card n t, keys_card n u,
    total_exact t, total_exact u] with k hk kc kc' kt kt'
  intro x
  obtain ⟨y, hy⟩ := hk x
  have a := Finset.card_union_of_disjoint (band_disjoint (h := h) x s)
  rw [band_union hy, kc', kc] at a
  rw [a, Nat.cast_add, kt] at kt'
  have : u = t + (level s : ℚ) * h := by simp [u, sum_sprout]
  rw [this, add_mul, ← add_assoc, add_right_inj] at kt'
  exact kt'

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

open Box Cube

namespace Blade

variable (b : Blade e n) (t h : ℚ)

/-- Starting location of a cell, before tensoring on the rank-one pedestal. -/
@[instance_reducible]
def start (i : I) (x : idx n (b.g.k i) t) : Atom (M.N i) Grade :=
  ⟨((b.g.box t i).term x).g, b.g.aux i⟩

@[instance_reducible]
def spray : Convoy M D (n+1) where
  base := ⟨fun i => ⟨_, b.start t i⟩, b.θ t⟩
  fee := b.θ h
  hop i x := (b.g.rack i).hop (band h x)

variable {h}

lemma sound (hh : 0 ≤ h) :
    ∀ᶠ i in e.st.U.f, ∀ x,
      ((b.spray t h).hop i x).Sound ∧
      ((b.spray t h).hop i x).HasWidth ((b.θ h).year i) := by
  filter_upwards [b.lic.sound, b.lic.width, b.lic.grows.eventually (band_card n t hh)]
    with i hs hw hc
  intro x
  refine ⟨⟨hs.rank, ?_, fun j s => hs.id j _, fun j _ _ _ a b =>
    hs.seq j (band_mono x a) (band_mono x b)⟩, ?_⟩
  · change deg ((b.g.rack i).bag (band h x ⊥)) = 0
    simp [band_bot, Rack.bag, deg_empty]
  · intro s
    change deg (undeg (deg ((b.g.rack i).bag (band h x s)))) = _ ∧
      (undeg (deg ((b.g.rack i).bag (band h x s)))).width = _
    have num (a : ℚ) :
        a * (b.g.k i).factorial * mesh (b.g.k i) = a := by
      have : ((b.g.k i).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      unfold mesh; field_simp
    rw [undeg_deg, bag_width _ hs hw, hc, smul_smul, num, mul_smul,
      ← year, Nat.cast_smul_eq_nsmul]
    exact ⟨rfl,rfl⟩

lemma motion (hh : 0 < h) (m) (hm : (b.spray t h).Selects e.st.U m) :
    e.loom.motion (b.θ h) m := by
  classical
  let base (i : I) :=
    if a : ∃ x, (b.spray t h).hop i x = m i then point n (b.g.k i) t a.choose else 0
  refine b.lic.motion h hh base ?_ m ?_
  · filter_upwards [hm, b.lic.grows.eventually (ample n t hh.le)] with i ha fit
    simp only [base, dite_eq_left ha]
    exact fit _
  · filter_upwards [hm] with i ha
    unfold Rail.slice
    simp only [base, dite_eq_left ha]
    rw [← band_eq h ha.choose]
    exact ha.choose_spec.symm

variable (h) {s r : Vtx (n+1)}

def skipBand (i : I) (j : M.Mask i) (s r : Vtx (n+1))
    (x : (((b.spray t h).board.obj s).box i).idx) :
    Ent (M.R i) (M.bench i).A
      ((((b.spray t h).board.obj s).box i).term x)
      ((((b.spray t h).board.obj r).box i).term x) :=
  ((b.g.rack i).walk j _ _).wl (b.start t i x)

lemma spray_map (le : s ≤ r) (i : I) (j : M.Mask i) :
    ((b.spray t h).board.map le).val i j =
      Mat.rows (p := ((b.spray t h).board.obj s).box i)
        (q := ((b.spray t h).board.obj r).box i) id (b.skipBand t h i j s r) :=
  rfl

lemma legal (a : e.Basic) (le : s ≤ r) :
    e.loom.Legal ((b.spray t h).board.map le) := by
  have pass (G : Guard M) (good : G.Good e.st.U)
      (hg : ∀ᶠ i in e.st.U.f, ∀ j w, G.accepts i ((b.g.rack i).grab j w)) :
      G.OK e.st.U ((b.spray t h).board.map le) := by
    filter_upwards [good, hg] with i gi hi
    intro j x y
    rw [spray_map]
    by_cases hxy : id x = y
    · subst y
      rw [Mat.rows_same]
      exact guarded_walk _ _ gi (hi j) ..
    · rw [Mat.rows_ne]
      · exact gi.zero ..
      · exact hxy
  have u : ((b.spray t h).board.map le).Uses e.st.U b.r :=
    pass (Guard.ofRegion b.r) (Eventually.of_forall fun _ => Guard.coherent_ofRegion _) b.lic.support
  exact ⟨u.mono b.lic.region, pass e.guard (a.guard.mono fun _ => And.left) b.lic.guard⟩

lemma tag {u : ℚ} (hu : t + ∑ j, sprout h s j = u) :
    ((b.spray t h).board.obj s).tag = (b.sheet u).tag := by
  change b.θ t + level s • b.θ h = b.θ u
  rw [← hu, sum_sprout, map_add, map_nsmul]

lemma fit {i : I} (hi : (b.g.rack i).Sound) {u : ℚ} {x : idx n (b.g.k i) t}
    {y : idx n (b.g.k i) u} (hy : Shifts _ _ (sprout h s) x y) :
    ((((b.spray t h).board.obj s).box i).term x) = (b.g.box u i).term y := by
  have d := bag_disjoint _ hi (band_disjoint (h := h) x s)
  suffices (deg (b.g.anchor i) + deg ((b.g.rack i).bag (keys n _ t x))) +
      deg ((b.g.rack i).bag (band h x s)) =
      deg (b.g.anchor i) + deg ((b.g.rack i).bag (keys n _ u y)) by
    exact congrArg (fun g => Atom.mk g (b.g.aux i ⊗ₒ (b.g.rack i).ped)) this
  rw [add_assoc, ← deg_union d, ← band_union hy]
  unfold Rack.bag
  rw [Finset.union_biUnion]

lemma tends (s : Vtx (n+1)) :
    Tendsto (weight M ((b.spray t h).board.obj s).box) e.st.U.f (𝓝 1) :=
  b.weight_one t

end Blade

/-- The parcel check is hereditary in subpackets. -/
lemma ok_sub {p q : Sheet M.N D} (hq : e.program.ok q) (ht : p.tag = q.tag)
    (sub : ∀ᶠ i in e.st.U.f, ∀ x, ∃ y, (p.box i).term x = (q.box i).term y)
    {c : ℝ} (hw : Tendsto (weight M p.box) e.st.U.f (𝓝 c)) : e.program.ok p := by
  change e.loom.OK q at hq
  have hu := hq.usage.mono (B := p.box.use) (by
    filter_upwards [sub] with i hi
    apply Batch.use_subset
    intro x
    obtain ⟨y, hy⟩ := hi x
    rw [hy]
    exact Batch.subset_use ..)
  refine ⟨{
    approaches := by rw [ht]; exact hq.approaches
    allowed := hu.toAllowed
    term := ?_
    usage := hu
    bound := bounded_above hw
  }, trivial⟩
  rw [ht]
  filter_upwards [sub, hq.term] with i hi ht
  intro x
  obtain ⟨y, hy⟩ := hi x
  rw [hy]
  exact ht y

lemma Blade.candidate (b : Blade e n) (t : ℚ) {h : ℚ} (hh : 0 < h)
    (a : e.Basic) : e.loom.Candidate (b.spray t h) where
  motion := b.motion t hh
  sound := b.sound t hh.le
  legal := b.legal t h a
  ok s := by
    refine ok_sub (b.ok _) (b.tag _ _ rfl) ?_ (b.tends t h s)
    filter_upwards [b.lic.sound, b.lic.grows.eventually
      (moves (sprout_nn hh.le s) (t := t) rfl)] with i hi hm
    intro x
    obtain ⟨y,hy⟩ := hm x
    exact ⟨y, b.fit t h hi hy⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon
