module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Countable towers of proper surjections
-/

public section
noncomputable section

open Filter Topology

namespace OAI.Topology.Langlands.WeilChain

variable {E : ℕ → Type} [∀ n, Group (E n)]
  (t : ∀ n, E (n+1) →* E n)

def limit : Subgroup (∀ n, E n) where
  carrier := {x | ∀ n, t n (x (n+1)) = x n}
  one_mem' n := map_one _
  mul_mem' {x y} hx hy n := by rw [Pi.mul_apply, map_mul, hx n, hy n]; rfl
  inv_mem' {x} hx n := by rw [Pi.inv_apply, map_inv, hx n]; rfl

def proj (n) : limit t →* E n where
  toFun x := x.val n
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem step (x : limit t) (n) :
    t n (proj t (n+1) x) = proj t n x :=
  x.prop n

theorem ext {x y : limit t} (h : ∀ n, proj t n x = proj t n y) : x = y :=
  Subtype.ext (funext h)

theorem surjective (h : ∀ n, Function.Surjective (t n)) (n) :
    Function.Surjective (proj t n) := by
  induction n generalizing E with
  | zero =>
    intro x
    choose s hs using h
    let y : ∀ n, E n := Nat.rec x s
    exact ⟨⟨y, fun n => hs n (y n)⟩, rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨y, hy⟩ := ih (E := fun k => E (k+1))
      (fun k => t (k+1)) (fun k => h (k+1)) x
    let z (k) : E k := Nat.casesOn k (t 0 (y.val 0)) y.val
    refine ⟨⟨z, ?_⟩, hy⟩
    intro k; cases k
    · rfl
    · exact y.prop _

private theorem comp_step (n) :
    t n ∘ proj t (n+1) = proj t n :=
  funext (fun x => step t x n)

theorem proj_eq_of_le {n m} (h : n ≤ m) {x y}
    (e : proj t m x = proj t m y) : proj t n x = proj t n y := by
  induction h using Nat.decreasingInduction with
  | self => exact e
  | of_succ k _ ih => rw [← step t x k, ← step t y k, ih]

variable {D : Type*} [Group D]

def lift (q : ∀ n, D →* E n) (h : ∀ n x, t n (q (n+1) x) = q n x) : D →* limit t where
  toFun x := ⟨fun n => q n x, fun n => h n x⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

@[simp] theorem proj_lift (q : ∀ n, D →* E n) (h) (n) (x) :
    proj t n (lift t q h x) = q n x := by rfl

variable [∀ n, TopologicalSpace (E n)]

theorem continuous (n) : Continuous (proj t n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem tendsto_iff {X : Type*} {f : X → limit t} {l : Filter X} {x : limit t} :
    Tendsto f l (𝓝 x) ↔ ∀ n, Tendsto (fun a => proj t n (f a)) l (𝓝 (proj t n x)) :=
  (tendsto_subtype_rng).trans tendsto_pi_nhds

theorem proper [∀ n, T2Space (E n)] (h : ∀ n, IsProperMap (t n)) (n) : IsProperMap (proj t n) := by
  induction n with
  | succ n ih =>
    exact isProperMap_of_comp_of_t2 (continuous _ _) (h n).continuous (comp_step t n ▸ ih)
  | zero =>
    rw [isProperMap_iff_ultrafilter_of_t2]
    refine ⟨continuous _ _, ?_⟩
    intro F x hx
    have ex (n) : ∃ y, Tendsto (proj t n) ↑F (𝓝 y) := by
      induction n with
      | zero => exact ⟨x, hx⟩
      | succ n ih =>
        obtain ⟨y, hy⟩ := ih
        exact (isProperMap_iff_ultrafilter_of_t2.mp (h n)).2
          (𝒰 := F.map (proj t (n+1))) (y := y)
          (tendsto_map'_iff.mpr (by rw [comp_step]; exact hy))
    choose y hy using ex
    have hy' (n) : t n (y (n+1)) = y n := by
      have ht := ((h n).continuous.tendsto _).comp (hy (n+1))
      rw [comp_step] at ht
      exact tendsto_nhds_unique ht (hy n)
    exact ⟨⟨y, hy'⟩, tendsto_id'.mp ((tendsto_iff t).mpr hy)⟩

/-- Convergence via exact approximations. -/
theorem approx {w : limit t} {x : ℕ → limit t}
    (h : ∀ᶠ n in atTop, proj t n (x n) = proj t n w) :
    Tendsto x atTop (𝓝 w) := by
  rw [tendsto_iff]
  intro m
  refine (tendsto_congr' ?_).mpr tendsto_const_nhds
  exact (h.and (eventually_ge_atTop m)).mono fun n hn => proj_eq_of_le t hn.2 hn.1

theorem continuous_lift [TopologicalSpace D] (q : ∀ n, D →* E n) (h)
    (hq : ∀ n, Continuous (q n)) : Continuous (lift t q h) :=
  (continuous_pi hq).subtype_mk _

theorem dense_lift (q : ∀ n, D →* E n) (h)
    (hq : ∀ n, Function.Surjective (q n)) : DenseRange (lift t q h) := by
  intro y
  choose x hx using fun n => hq n (proj t n y)
  have ht : Tendsto (fun n => lift t q h (x n)) atTop (𝓝 y) :=
    approx t (.of_forall hx)
  exact mem_closure_of_tendsto ht (.of_forall fun _ => ⟨_, rfl⟩)

variable [TopologicalSpace D]

/-- Any other cone to a compact limit. -/
theorem dense_compact [∀ n, T2Space (E n)] {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [CompactSpace Γ]
    (p : ∀ n, Γ →* E n) (hp : ∀ n x, t n (p (n+1) x) = p n x)
    (pc : ∀ n, Continuous (p n)) (ps : ∀ n, Function.Surjective (p n))
    (pe : ∀ x, (∀ n, p n x = 1) → x = 1)
    (q : ∀ n, D →* E n) (hq : ∀ n x, t n (q (n+1) x) = q n x)
    (qc : ∀ n, Continuous (q n)) (qs : ∀ n, Function.Surjective (q n)) :
    ∃ f : D →* Γ, Continuous f ∧ DenseRange f ∧ ∀ n x, p n (f x) = q n x := by
  have emb := (continuous_lift t p hp pc).isClosedEmbedding (by
    rw [injective_iff_map_eq_one]
    intro x hx
    exact pe x fun n => by rw [← proj_lift t p hp, hx, map_one])
  have ps' : Function.Surjective (lift t p hp) := by
    intro y
    have h := dense_lift t p hp ps y
    rw [emb.isClosed_range.closure_eq] at h
    exact h
  let e := MulEquiv.ofBijective (lift t p hp) ⟨emb.injective, ps'⟩
  have ce : Continuous e.symm := by
    rw [emb.isEmbedding.continuous_iff, show lift t p hp ∘ e.symm = id from
      funext (e.apply_symm_apply)]
    exact continuous_id
  refine ⟨e.symm.toMonoidHom.comp (lift t q hq), ce.comp (continuous_lift t q hq qc),
    e.symm.surjective.denseRange.comp (dense_lift t q hq qs) ce, ?_⟩
  intro n x
  exact congrArg (proj t n) (e.apply_symm_apply _)

end OAI.Topology.Langlands.WeilChain

namespace OAI.Topology.Langlands.WeilChain

theorem continuous_of_ker {G G' : Type*} [Group G] [Group G']
    [TopologicalSpace G] [TopologicalSpace G']
    [IsTopologicalGroup G] [IsTopologicalGroup G']
    (f : G →* G') (h : IsOpen (f.ker : Set G)) : Continuous f :=
  continuous_of_continuousAt_one f ((tendsto_congr'
    (show f =ᶠ[𝓝 1] fun _ => (1:G') from h.mem_nhds f.ker.one_mem)).mpr (by
      rw [map_one]; exact tendsto_const_nhds))

theorem dense_ker {E : ℕ → Type} [∀ n, Group (E n)] (t : ∀ n, E (n+1) →* E n)
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (p : ∀ n, Γ →* E n) (hp : ∀ n x, t n (p (n+1) x) = p n x)
    (pc : ∀ n, IsOpen ((p n).ker : Set Γ)) (ps : ∀ n, Function.Surjective (p n))
    (pe : ∀ x, (∀ n, p n x = 1) → x = 1)
    (q : ∀ n, D →* E n) (hq : ∀ n x, t n (q (n+1) x) = q n x)
    (qc : ∀ n, IsOpen ((q n).ker : Set D)) (qs : ∀ n, Function.Surjective (q n)) :
    ∃ f : D →* Γ, Continuous f ∧ DenseRange f ∧ ∀ n x, p n (f x) = q n x := by
  let : ∀ n, TopologicalSpace (E n) := fun _ => ⊥
  have : ∀ n, DiscreteTopology (E n) := fun _ => ⟨rfl⟩
  exact dense_compact t p hp (fun _ => continuous_of_ker _ (pc _)) ps pe
    q hq (fun _ => continuous_of_ker _ (qc _)) qs

end OAI.Topology.Langlands.WeilChain
