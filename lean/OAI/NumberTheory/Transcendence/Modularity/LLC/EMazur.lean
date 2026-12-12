module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.EDomAW
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CAngle
public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiSymbols
public import OAI.NumberTheory.Transcendence.Modularity.Galois


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith Arith.Local Pat

/-- The pieces relevant to the Mazur equation. -/
structure MazurAmbient (R : Type*) [CommRing R] (q : Nat.Primes) where
  V : Lvl → Type*
  [add : ∀ m, AddCommGroup (V m)]
  [mod : ∀ m, Module R (V m)]
  pull : ∀ {m n g}, Dom m n g → V m →ₗ[R] V n
  gal : ∀ m, GQp q → V m →ₗ[R] V m

attribute [instance] MazurAmbient.add MazurAmbient.mod

variable {R : Type*} [CommRing R] {q : Nat.Primes} (A : MazurAmbient R q)

/-- Fixed under inertia and Iwahori. -/
structure MazurAmbient.Fixed {m} (x : A.V m) : Prop where
  inertia : ∀ g ∈ inertia q, A.gal m g x = x
  iw : ∀ g, ∀ hg : g ∈ GLq.I q, A.pull (Dom.single_I m hg) x = x

/-- Mazur equation interface. -/
structure MazurData where
  graph (m : DLvl q 1) : Submodule R (A.V m × (Fin 2 → A.V m.low))
  unique {m y} : (0, y) ∈ graph m → y = 0
  fixed_graph {m x y} : (x, y) ∈ graph m → A.Fixed x
  pull_graph {m n : DLvl q 1} {g} (h : Dom m n g) (hg : g q = 1) {x y} :
    (x, y) ∈ graph m →
    (A.pull h x, fun i => A.pull (h.low (hg.symm ▸ one_mem _)) (y i)) ∈ graph n
  reflects_graph {m n : DLvl q 1} (h : m ≤ n) {x y} :
    A.Fixed x → (A.pull (Dom.one h) x, y) ∈ graph n → ∃ z, (x, z) ∈ graph m
  variation_graph {m n : DLvl q 1} {g} (h : Dom m n g) :
    g q = 1 → angle m g = 1 → ∀ {x}, A.Fixed x →
    ∃ y, (A.pull h x - A.pull (Dom.one h.le) x, y) ∈ graph n
  fricke_graph {m x} : (x, 0) ∈ graph m →
    A.pull (m.dom_fricke one_lt_two).inv (A.gal m (Frob q) x) =
      -(q.val • A.pull (Dom.one (m.le_setDepth one_lt_two.le)) x)

namespace MazurData

variable {A} (M : MazurData A)

/-- The domain of the pair of restriction maps. -/
def D (m : DLvl q 1) : Submodule R (A.V m) :=
  (M.graph m).map (LinearMap.fst ..)

variable {m n : DLvl q 1} {g : GLAd}

lemma mem_D {x} : x ∈ M.D m ↔ ∃ y, (x, y) ∈ M.graph m := by
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    exact ⟨(x, y), h, rfl⟩

lemma graph_unique {x y z} (hy : (x, y) ∈ M.graph m) (hz : (x, z) ∈ M.graph m) :
    y = z :=
  sub_eq_zero.mp (M.unique (by simpa using sub_mem hy hz))

/-- The pair of restriction maps to lower level. -/
def r (m : DLvl q 1) : M.D m →ₗ[R] (Fin 2 → A.V m.low) where
  toFun x := (M.mem_D.mp x.property).choose
  map_add' x y := M.graph_unique (M.mem_D.mp (x + y).property).choose_spec
    (add_mem (M.mem_D.mp x.property).choose_spec (M.mem_D.mp y.property).choose_spec)
  map_smul' a x := M.graph_unique (M.mem_D.mp (a • x).property).choose_spec
    (Submodule.smul_mem _ a (M.mem_D.mp x.property).choose_spec)

lemma graph_r (x : M.D m) : (x.val, M.r m x) ∈ M.graph m :=
  (M.mem_D.mp x.property).choose_spec

lemma fixed (x : M.D m) : A.Fixed x.val :=
  M.fixed_graph (M.graph_r x)

lemma pull_mem (h : Dom m n g) (hg : g q = 1) {x} (hx : x ∈ M.D m) :
    A.pull h x ∈ M.D n :=
  M.mem_D.mpr ⟨_, M.pull_graph h hg (M.graph_r ⟨x, hx⟩)⟩

lemma r_pull (h : Dom m n g) (hg : g q = 1) (x : M.D m) (i) :
    M.r n ⟨A.pull h x.val, M.pull_mem h hg x.2⟩ i =
      A.pull (h.low (hg.symm ▸ one_mem _)) (M.r m x i) :=
  congrFun (M.graph_unique
    (M.graph_r ⟨_, M.pull_mem h hg x.2⟩) (M.pull_graph h hg (M.graph_r x))) i

lemma reflects (h : m ≤ n) {x} (hx : A.Fixed x) (hmem : A.pull (Dom.one h) x ∈ M.D n) :
    x ∈ M.D m :=
  M.mem_D.mpr (M.reflects_graph h hx (M.graph_r ⟨_, hmem⟩))

lemma variation (h : Dom m n g) (hg : g q = 1) (ha : angle m g = 1) {x} (hx : A.Fixed x) :
    A.pull h x - A.pull (Dom.one h.le) x ∈ M.D n :=
  M.mem_D.mpr (M.variation_graph h hg ha hx)

lemma fricke {x : M.D m} (hx : M.r m x = 0) :
    A.pull (m.dom_fricke one_lt_two).inv (A.gal m (Frob q) x.val) =
      -(q.val • A.pull (Dom.one (m.le_setDepth one_lt_two.le)) x.val) :=
  M.fricke_graph (hx ▸ M.graph_r x)

end MazurData

section

variable (R : Type) [CommRing R]

abbrev mazurPar (σ : ∀ m, Representation R GQ (Par (K m) R)) (q : Nat.Primes) :
    MazurAmbient R q where
  V m := Par (K m) R
  pull h := Par.pull _ h.2
  gal m g := σ m (loc q g)

end

/-- Mazur data at every prime away from p, for `𝔽_p` parabolic classes. -/
def HasMazur (p : Nat.Primes) (σ : ∀ m, Representation (ZMod p) GQ (Par (K m) (ZMod p))) :=
  ∀ q, q ≠ p → Nonempty (MazurData (mazurPar (ZMod p) σ q))

/-! ## Stability under scalar extension

When extending scalars, we extend the graph submodule.
To transfer even infinitary fixed-point conditions, allow expansions
with linearly independent coefficients, so they can be read off.
-/

namespace MazurAmbient

variable {S : Type*} [CommRing S] [Algebra R S] (B : MazurAmbient S q)

/-- Scalar extension preserving independent linear combinations. -/
structure Extension where
  f : ∀ m, A.V m →ₛₗ[algebraMap R S] B.V m
  pull : ∀ {m n g} (h : Dom m n g) (x), B.pull h (f m x) = f n (A.pull h x)
  gal : ∀ m g x, B.gal m g (f m x) = f m (A.gal m g x)
  span : ∀ m, Submodule.span S (Set.range (f m)) = ⊤
  detect : ∀ (m) {n} {c : Fin n → S}, LinearIndependent R c → ∀ (x : Fin n → A.V m),
    ∑ i, c i • f m (x i) = 0 → ∀ i, x i = 0

namespace Extension

variable {A B} (e : A.Extension B)

lemma detect_eq (m) {n} {c : Fin n → S} (hc : LinearIndependent R c) (x y : Fin n → A.V m)
    (h : ∑ j, c j • e.f m (x j) = ∑ j, c j • e.f m (y j)) (i) :
    x i = y i :=
  sub_eq_zero.mp (e.detect m hc (fun j => x j - y j)
    (by simp only [map_sub, sub_self, smul_sub, Finset.sum_sub_distrib, h]) i)

lemma fixed_sum_iff (m) {n} {c : Fin n → S} (hc : LinearIndependent R c)
    (x : Fin n → A.V m) :
    B.Fixed (∑ i, c i • e.f m (x i)) ↔ ∀ i, A.Fixed (x i) := by
  constructor
  · intro h i
    constructor
    · intro g hg
      exact e.detect_eq m hc (fun j => A.gal m g (x j)) x
        (by simpa only [map_sum, map_smul, e.gal] using h.inertia g hg) i
    · intro g hg
      exact e.detect_eq m hc (fun j => A.pull (.single_I m hg) (x j)) x
        (by simpa only [map_sum, map_smul, e.pull] using h.iw g hg) i
  · intro h
    exact ⟨fun g hg => by simp only [map_sum, map_smul, e.gal, fun i => (h i).inertia g hg],
      fun g hg => by simp only [map_sum, map_smul, e.pull, fun i => (h i).iw g hg]⟩

end Extension
end MazurAmbient

namespace MazurData

variable {S : Type*} [CommRing S] [Algebra R S]
variable [IsDomain R] [IsPrincipalIdealRing R] [Module.IsTorsionFree R S]

/-- Decomposition with independent coefficients; as in
`ATower.exists_cx` for `ℤ_p → ℂ`. -/
lemma independent_expansion
    {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module R U] [Module S W]
    (f : U →ₛₗ[algebraMap R S] W) {x : W} (hx : x ∈ Submodule.span S (Set.range f)) :
    ∃ (n : ℕ) (c : Fin n → S) (u : Fin n → U), LinearIndependent R c ∧ x = ∑ i, c i • f (u i) := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let P := Submodule.span R (Set.range a)
  have : Module.Finite R P := Module.Finite.span_of_finite _ a.finite_range
  let b := Module.finBasis R P
  let z j : P := ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨_, P.subtype ∘ b, fun i => ∑ j ∈ a.support, b.repr (z j) i • j,
    b.linearIndependent.map' _ (by simp), ?_⟩
  simp only [map_sum, Finset.smul_sum, f.map_smulₛₗ, smul_smul, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  change P.subtype (z j) = _
  conv_lhs => rw [← b.sum_repr (z j), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Algebra.smul_def, mul_comm]

lemma independent_expansion₂
    {U W U' W' : Type*} [AddCommGroup U] [AddCommGroup W] [Module R U] [Module S W]
    [AddCommGroup U'] [AddCommGroup W'] [Module R U'] [Module S W']
    (f : U →ₛₗ[algebraMap R S] W) (g : U' →ₛₗ[algebraMap R S] W')
    {x : W} (hx : x ∈ Submodule.span S (Set.range f))
    {y : W'} (hy : y ∈ Submodule.span S (Set.range g)) :
    ∃ (n : ℕ) (c : Fin n → S) (u : Fin n → U) (v : Fin n → U'), LinearIndependent R c ∧
      x = ∑ i, c i • f (u i) ∧ y = ∑ i, c i • g (v i) := by
  let h : U × U' →ₛₗ[algebraMap R S] W × W' :=
    { toFun := Prod.map f g
      map_add' := fun _ _ => Prod.ext (map_add f ..) (map_add g ..)
      map_smul' := fun _ _ => Prod.ext (f.map_smulₛₗ ..) (g.map_smulₛₗ ..) }
  obtain ⟨n, c, u, hc, he⟩ := independent_expansion h (x := (x, y)) (by
    change _ ∈ Submodule.span S (Set.range (Prod.map f g))
    rw [Set.range_prodMap, Submodule.span_prod_eq]
    · exact ⟨hx, hy⟩
    · exact ⟨0, map_zero f⟩
    · exact ⟨0, map_zero g⟩)
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at he
  exact ⟨n, c, fun i => (u i).1, fun i => (u i).2, hc, he⟩

variable {A} (M : MazurData A) {B : MazurAmbient S q} (e : A.Extension B)
variable {m n : DLvl q 1}

/-- Map from graph elements. -/
def graphBase (m) : M.graph m →ₛₗ[algebraMap R S] (B.V m × (Fin 2 → B.V m.low)) where
  toFun z := (e.f m z.val.1, fun i => e.f m.low (z.val.2 i))
  map_add' _ _ := Prod.ext (map_add ..) (funext fun _ => map_add ..)
  map_smul' _ _ := Prod.ext ((e.f _).map_smulₛₗ ..) (funext fun _ => (e.f _).map_smulₛₗ ..)

def graphSpan (m : DLvl q 1) : Submodule S (B.V m × (Fin 2 → B.V m.low)) :=
  Submodule.span S (Set.range (M.graphBase e m))

lemma graphSpan_repr {x y} (h : (x, y) ∈ M.graphSpan e m) :
    ∃ (n : ℕ) (c : Fin n → S) (u : Fin n → A.V m) (v : Fin n → Fin 2 → A.V m.low),
      LinearIndependent R c ∧ (∀ i, (u i, v i) ∈ M.graph m) ∧
      x = ∑ i, c i • e.f m (u i) ∧ y = ∑ i, c i • (fun j => e.f m.low (v i j)) := by
  obtain ⟨n, c, u, hc, he⟩ := independent_expansion _ h
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at he
  exact ⟨n, c, fun i => (u i).val.1, fun i => (u i).val.2, hc, fun i => (u i).property, he⟩

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.IsTorsionFree R S] in
lemma graphSpan_sum {ι : Type*} [Fintype ι] (c : ι → S)
    (u : ι → A.V m) (v : ι → Fin 2 → A.V m.low)
    (h : ∀ i, (u i, v i) ∈ M.graph m) :
    (∑ i, c i • e.f m (u i), ∑ i, c i • (fun j => e.f m.low (v i j))) ∈ M.graphSpan e m := by
  suffices s : ∑ i, c i • M.graphBase e m ⟨_, h i⟩ ∈ M.graphSpan e m from
    Set.mem_of_eq_of_mem (by rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]; exact ⟨rfl, rfl⟩) s
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self _))

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.IsTorsionFree R S] in
lemma graphSpan_sum' {ι : Type*} [Fintype ι] (c : ι → S) (u : ι → A.V m)
    (h : ∀ i, ∃ v, (u i, v) ∈ M.graph m) :
    ∃ y, (∑ i, c i • e.f m (u i), y) ∈ M.graphSpan e m := by
  choose v hv using h
  exact ⟨_, M.graphSpan_sum e c u v hv⟩

lemma graphSpan_reflects (h : m ≤ n) {x y} (hx : B.Fixed x)
    (hy : (B.pull (Dom.one h) x, y) ∈ M.graphSpan e n) :
    ∃ z, (x, z) ∈ M.graphSpan e m := by
  obtain ⟨k, c, u, w, hc, rfl, he⟩ := independent_expansion₂
    (e.f m) (M.graphBase e n) (x := x) (by rw [e.span]; exact trivial) hy
  rw [Prod.ext_iff, Prod.fst_sum] at he
  have ht := e.detect_eq n hc (fun i => A.pull (Dom.one h) (u i))
    (fun i => (w i).val.1) (by
      simp only [map_sum, map_smul, e.pull] at he
      exact he.1)
  rw [e.fixed_sum_iff m hc] at hx
  exact M.graphSpan_sum' e c u (fun i => M.reflects_graph h (y := (w i).val.2) (hx i)
    (by rw [ht]; exact (w i).property))

lemma graphSpan_fricke {x} (h : (x, 0) ∈ M.graphSpan e m) :
    B.pull (m.dom_fricke one_lt_two).inv (B.gal m (Frob q) x) =
      -(q.val • B.pull (Dom.one (m.le_setDepth one_lt_two.le)) x) := by
  obtain ⟨k, c, u, v, hc, hu, rfl, hv⟩ := M.graphSpan_repr e h
  have hz (i) : v i = 0 := by
    funext j
    exact e.detect _ hc (fun i => v i j)
      (by simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hv.symm j) i
  simp only [hz] at hu
  simp only [map_sum, map_smul, e.gal, e.pull, Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [M.fricke_graph (hu i), map_neg, map_nsmul, smul_neg, smul_comm _ q.val]

/-- Extend the Mazur equation data along scalar extension. -/
def extend (M : MazurData A) (e : A.Extension B) : MazurData B where
  graph := M.graphSpan e
  unique {m y} h := by
    obtain ⟨k, c, u, v, hc, hg, hu, rfl⟩ := M.graphSpan_repr e h
    have he := e.detect m hc u hu.symm
    simp only [he] at hg
    exact Finset.sum_eq_zero fun i _ => by
      funext j
      have : v i = 0 := M.unique (hg i)
      simp only [Pi.smul_apply, this, Pi.zero_apply, map_zero, smul_zero]
  fixed_graph h := by
    obtain ⟨k, c, u, v, hc, hg, rfl, _⟩ := M.graphSpan_repr e h
    exact (e.fixed_sum_iff _ hc u).mpr fun i => M.fixed_graph (hg i)
  pull_graph {m n g} h hg _ _ hz := by
    obtain ⟨k, c, u, v, hc, hu, rfl, rfl⟩ := M.graphSpan_repr e hz
    refine Set.mem_of_eq_of_mem ?_ (M.graphSpan_sum e c _ _ fun i => M.pull_graph h hg (hu i))
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp only [map_sum, map_smul, e.pull]
    · simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, e.pull]
  reflects_graph h _ _ hx hy := M.graphSpan_reflects e h hx hy
  variation_graph {m n g} h hg ha x hx := by
    obtain ⟨k, c, u, hc, rfl⟩ := independent_expansion (e.f m) (x := x) (by rw [e.span]; trivial)
    rw [e.fixed_sum_iff m hc] at hx
    simp only [map_sum, map_smul, e.pull, ← Finset.sum_sub_distrib, ← smul_sub, ← map_sub]
    exact M.graphSpan_sum' e c _ fun i => M.variation_graph h hg ha (hx i)
  fricke_graph h := M.graphSpan_fricke e h

lemma extend_graph {x y} (h : (x, y) ∈ M.graph m) :
    (e.f m x, fun i => e.f m.low (y i)) ∈ (M.extend e).graph m :=
  Submodule.subset_span (R := S) (Set.mem_range_self (f := M.graphBase e m) ⟨_, h⟩)

lemma extend_mem {x} (h : x ∈ M.D m) :
    e.f m x ∈ (M.extend e).D m := by
  obtain ⟨y, hy⟩ := M.mem_D.mp h
  exact (M.extend e).mem_D.mpr ⟨_, M.extend_graph e hy⟩

lemma extend_r (x : M.D m) :
    (M.extend e).r m ⟨e.f m x.val, M.extend_mem e x.2⟩ =
      fun i => e.f m.low (M.r m x i) :=
  (M.extend e).graph_unique ((M.extend e).graph_r _) (M.extend_graph e (M.graph_r x))

end MazurData

end OAI.NumberTheory.Transcendence.Modularity.LLC
