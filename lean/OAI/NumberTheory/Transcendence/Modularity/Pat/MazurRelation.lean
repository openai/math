module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurDescent
public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurAngle
public import OAI.NumberTheory.Transcendence.Modularity.LLC.EMazur

/-!
# The Mazur relation

Keep separate relations for the two outputs; the target index here is
independent of any Galois multiplicity-space index. Work on symbols,
taking union over all levels of the given q-depth. The concrete
descent proceeds by checking:

1. Equivariance of the relation for shifts away from q;
2. its domain contains any symbol with Iwahori/inertia invariance
   and good residual eigenconditions;
3. a row in both kernels restricts, at sufficiently high level,
   to the kernel of the geometric restriction map.

Only (2) needs surjectivity of symbol-to-parabolic restriction.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

namespace Pat.MZ

open Nat (Primes)
open Arith Arith.Local Filter LLC

variable {p q : Primes} {ρ : Res p}

abbrev Actions (p : Primes) := ∀ m, Representation (kBar p) GQ (Par (K m) (kBar p))
abbrev Geom (σ : Actions p) (q : Primes) := MazurData (mazurPar (kBar p) σ q)

variable {σ : Actions p} (M : Geom σ q)
variable {m n : DLvl q 1} {x y : Sym p} {i : Fin 2}

abbrev project {m : Lvl} {x : Sym p} (hx : x ∈ SymAt p m) :=
  Scalar.restrict ⟨_, hx⟩

lemma project_zero (m : Lvl) : project (SymAt p m).zero_mem = 0 :=
  map_zero (Scalar.restrict (K := K m) (R := kBar p))

lemma project_shift {m n : Lvl} {g : GLAd} (hg : Dom m n g) (hx : x ∈ SymAt p m) :
    project (shift_mem hg hx) = Par.pull g hg.2 (project hx) :=
  Scalar.restrict_pull g hg.2 ⟨_, hx⟩

lemma project_mono {m n : Lvl} (hle : m ≤ n) (hx : x ∈ SymAt p m) :
    project (SymAt_mono hle hx) = Par.pull 1 (Dom.one hle).2 (project hx) := by
  rw [← project_shift (Dom.one hle)]
  simp only [project, shiftOp, map_one, Module.End.one_apply]

def relAt (m : DLvl q 1) (i : Fin 2) : Rel p :=
  let U := (M.graph m).map (LinearMap.prodMap LinearMap.id (LinearMap.proj i))
  (U.comap (LinearMap.prodMap Scalar.restrict Scalar.restrict)).map
    (LinearMap.prodMap (SymAt p m).subtype (SymAt p m.low).subtype)

lemma mem_relAt :
    (x, y) ∈ relAt M m i ↔
    ∃ (hx : x ∈ SymAt p m) (hy : y ∈ SymAt p m.low), ∃ z,
      (project hx, z) ∈ M.graph m ∧ z i = project hy := by
  constructor
  · rintro ⟨⟨⟨_, hx⟩, ⟨_, hy⟩⟩, ⟨⟨_, z⟩, h, e⟩, e'⟩
    cases e'; cases (congrArg Prod.fst e)
    exact ⟨hx, hy, z, h, congrArg Prod.snd e⟩
  · rintro ⟨hx, hy, z, h, e⟩
    exact ⟨(⟨_, hx⟩, ⟨_, hy⟩), ⟨_, h, Prod.ext rfl e⟩, rfl⟩

lemma shift_relAt {g : GLAd} (hd : Dom m n g) (hq : g q = 1)
    (h : (x, y) ∈ relAt M m i) : (shiftOp p g x, shiftOp p g y) ∈ relAt M n i := by
  obtain ⟨hx, hy, z, h, e⟩ := (mem_relAt M).mp h
  have hd' := hd.low (hq.symm ▸ one_mem _)
  refine (mem_relAt M).mpr ⟨shift_mem hd hx, shift_mem hd' hy, fun j =>
    Par.pull _ hd'.2 (z j), ?_, ?_⟩
  · rw [project_shift hd hx]
    exact M.pull_graph hd hq h
  · rw [project_shift hd' hy, ← e]

lemma relAt_mono (i) : Monotone fun m => relAt M m i := by
  rintro m n hle ⟨x, y⟩ h
  simpa only [shiftOp, map_one, Module.End.one_apply] using
    shift_relAt M (n := n) (Dom.one hle) rfl h

def rel (i : Fin 2) : Rel p := ⨆ m, relAt M m i

lemma mem_rel :
    (x, y) ∈ rel M i ↔ ∃ m, (x, y) ∈ relAt M m i :=
  Submodule.mem_iSup_of_directed _ (relAt_mono M i).directed_le

lemma good_rel (i) : GoodRel q (rel M i) where
  shift h g hq := by
    obtain ⟨m, h⟩ := (mem_rel M).mp h
    obtain ⟨n, hd⟩ := (m.eventually_dom (hq.symm ▸ one_mem _)).exists
    exact (mem_rel M).mpr ⟨n, shift_relAt M hd hq h⟩
  low h := by
    obtain ⟨m, h⟩ := (mem_rel M).mp h
    obtain ⟨-, hy, -⟩ := (mem_relAt M).mp h
    exact ⟨_, hy⟩
  boundary h := by
    obtain ⟨m, h⟩ := (mem_rel M).mp h
    obtain ⟨_, hy, z, h, e⟩ := (mem_relAt M).mp h
    rw [project_zero] at h
    rw [M.unique h] at e
    exact ⟨_, hy, e.symm⟩

lemma ker_relAt (hx : x ∈ SymAt p m)
    (h : ∀ i, (x, 0) ∈ relAt M m i) :
    (project hx, 0) ∈ M.graph m := by
  choose hx' hz z hz' e using fun i => (mem_relAt M).mp (h i)
  have : z 0 = 0 := by
    funext i
    rw [M.graph_unique (hz' 0) (hz' i), e i, project_zero]
    rfl
  exact this ▸ hz' 0

lemma eventual_kernel (h : ∀ i, (x, 0) ∈ rel M i) :
    ∀ᶠ m : DLvl q 1 in atTop, ∀ hx : x ∈ SymAt p m, (project hx, 0) ∈ M.graph m := by
  choose n hn using fun i => (mem_rel M).mp (h i)
  filter_upwards [eventually_all.mpr fun i => eventually_ge_atTop (n i)] with m hm hx
  exact ker_relAt M hx (fun i => relAt_mono M i (hm i) (hn i))

/-! ## Entering the relation -/

def domain (i) := (rel M i).map (LinearMap.fst ..)

lemma mem_domain : x ∈ domain M i ↔ ∃ y, (x, y) ∈ rel M i :=
  ⟨by rintro ⟨⟨_, _⟩, h, rfl⟩; exact ⟨_, h⟩, by rintro ⟨_, h⟩; exact ⟨_, h, rfl⟩⟩

abbrev Fixed (σ : Actions p) (q : Primes) {m : Lvl}
    (hx : x ∈ SymAt p m) :=
  (mazurPar (kBar p) σ q).Fixed (project hx)

variable (hs : ∀ m, Function.Surjective
  (Scalar.restrict (K := K m) (R := kBar p)))
include hs

lemma mem_domain_of_D (hx : x ∈ SymAt p m)
    (hd : project hx ∈ M.D m) (i) : x ∈ domain M i := by
  obtain ⟨z, hz⟩ := M.mem_D.mp hd
  obtain ⟨⟨y, hy⟩, e⟩ := hs _ (z i)
  exact (mem_domain M).mpr ⟨_, (mem_rel M).mpr
    ⟨m, (mem_relAt M).mpr ⟨hx, hy, z, hz, e.symm⟩⟩⟩

lemma diff_domain (hx : x ∈ SymAt p m) (h : Fixed σ q hx)
    {g : GLAd} (hq : g q = 1) (ha : angle m.lvl.val g = 1) (i) :
    shiftOp p g x - x ∈ domain M i := by
  obtain ⟨n, hd⟩ := (m.eventually_dom (hq.symm ▸ one_mem _)).exists
  have hv := M.variation hd hq ha h
  let z : SymAt p n := ⟨_, shift_mem hd hx⟩
  let w : SymAt p n := ⟨_, SymAt_mono hd.le hx⟩
  apply mem_domain_of_D M hs (m := n) (z - w).prop
  change Scalar.restrict (z - w) ∈ _
  rw [map_sub, show Scalar.restrict z = _ from project_shift hd hx,
    show Scalar.restrict w = _ from project_mono hd.le hx]
  exact hv

lemma eis_domain (hx : x ∈ SymAt p m) (h : Fixed σ q hx)
    {v : Primes} (hne : v ≠ q) (hv : v.val ≡ 1 [MOD m.lvl.val]) (i) :
    eis p v x ∈ domain M i := by
  have diff (g : GLq v) (hd : g.det = GLq.πq v) :=
    diff_domain M hs hx h (R.single_ne GLq.K hne.symm g)
      (angle_single_eq_one hv hd) i
  rw [eis_apply, T, GLAd.opT_def, LinearMap.add_apply, add_smul, add_sub_add_comm, one_smul]
  refine add_mem ?_ (diff _ (G2.det_d ..))
  have e : (v.val : kBar p) • x = ∑ _j : Fin v.val, x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [e, GLAd.opU_def, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun _ _ => diff _ (by rw [map_mul, G2.det_n, G2.det_a, one_mul])

lemma eigen_domain [FrobeniusDensity] (hρ : ρ.Good) (hx : x ∈ SymAt p m)
    (h : Fixed σ q hx) (he : Eigen ρ x) (i) :
    ∃ y, (x, y) ∈ rel M i := by
  obtain ⟨v, ⟨hne, hev⟩, hc, hn⟩ := exists_aux hρ m ((eventually_cofinite_ne q).and he)
  apply (mem_domain M).mp
  rw [← (domain M i).smul_mem_iff hn, ← hev.eis_eval]
  exact eis_domain M hs hx h hne hc i

end Pat.MZ
end OAI.NumberTheory.Transcendence.Modularity
