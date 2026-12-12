module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurRelation
public import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr

/-!
# Frobenius obstruction on upper eigen-symbols

If a residual family on the upper side of the geometric relation is
nonzero, transforms with the Iwahori test, and carries the residual
Galois action after restriction to parabolic classes, then either:

* the spherical test on the lower side also occurs on residual
  eigen-symbols; or
* Frobenius acts as scalar on the residual representation.

Here inertia is assumed to act trivially at the lowering prime.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

namespace Pat.MZ

open Nat (Primes)
open Arith Arith.Local Filter LLC

variable {p q : Primes} {ρ : Res p}

/-- A pair transforming by the residual representation. -/
def Columns (ρ : Res p) {V : Type} [AddCommGroup V] [Module (kBar p) V]
    (α : Representation (kBar p) GQ V) (x : Fin 2 → V) :=
  ∀ (g : GQ) i, α g (x i) = ∑ j, (ρ.toBar g).val j i • x j

def Pull (σ : Actions p) :=
  ∀ {m n g} (hg : Dom m n g) a x,
    σ n a (Par.pull g hg.2 x) = Par.pull g hg.2 (σ m a x)

namespace Columns
section

variable {V : Type} [AddCommGroup V] [Module (kBar p) V]
variable {α : Representation (kBar p) GQ V} {x y : Fin 2 → V}

lemma independent (hx : Columns ρ α x) (hρ : ρ.Good) (hn : x ≠ 0) :
    LinearIndependent (kBar p) x := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have ha : ρ.toBar.AbsIrr := hρ.absIrr.map _
  have rel (a : GR.Mat (kBar p)) : ∑ i, c i • ∑ j, a j i • x j = 0 := by
    induction a using ha.induction with
    | rep g => simp only [← hx g, ← map_smul, ← map_sum, hc, map_zero]
    | zero => simp
    | add _ _ h h' =>
      simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add, h, h', zero_add]
    | smul z a h =>
      simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
        smul_comm (c _) z, h, smul_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have : c i • x j = 0 := by
    simpa [-Fin.sum_univ_two, Matrix.single, ite_and, ite_smul] using rel (Matrix.single j i 1)
  exact (smul_eq_zero.mp this).resolve_right hj

lemma faithful (hx : Columns ρ α x) (hρ : ρ.Good) (hn : x ≠ 0)
    (a b : GQ) (he : ∀ i, α a (x i) = α b (x i)) :
    ρ a = ρ b := by
  refine Units.ext (Matrix.ext fun j i => (algebraMap (ZMod p) (kBar p)).injective ?_)
  have hi := he i
  rw [hx, hx] at hi
  exact Fintype.linearIndependent_iffₛ.mp (hx.independent hρ hn)
    (fun j => (ρ.toBar a).val j i) (fun j => (ρ.toBar b).val j i) hi j

lemma scalar (hx : Columns ρ α x) (hy : Columns ρ α y)
    (hρ : ρ.Good) (hn : y ≠ 0)
    (f : GQ) (c : kBar p) (hc : c ≠ 0)
    (h : ∀ i, α f (x i) = c • y i) :
    ∃ z, (ρ f).val = (z : ZMod p) • (1 : GR.Mat (ZMod p)) := by
  have hn' : x ≠ 0 := by
    rintro rfl
    exact hn (funext fun i => (smul_eq_zero.mp ((h i).symm.trans (map_zero _))).resolve_left hc)
  have eq (g : GQ) : ρ (f * g) = ρ (g * f) := by
    refine hx.faithful hρ hn' _ _ fun i => ?_
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      h, map_smul, hx, map_sum, hy, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h, smul_comm]
  obtain ⟨z, hz⟩ := hρ.absIrr.schur (ρ f).val
    (fun g => by simpa using congrArg Units.val (eq g))
  exact ⟨z, by rw [← hz, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

lemma inertia (hx : Columns ρ α x) (hr : (ρ.loc q).Unram)
    (g) (hg : g ∈ Arith.Local.inertia q) (i) :
    α (loc q g) (x i) = x i := by
  have : ρ.toBar (loc q g) = 1 := hr.map (algebraMap _ (kBar p)) g hg
  rw [hx, this]
  simp [-Fin.sum_univ_two, Matrix.one_apply]

end

end Columns

variable {σ : Actions p}

lemma Columns.pull (hp : Pull σ) {m n g} {x}
    (hx : Columns ρ (σ m) x) (hg : Dom m n g) :
    Columns ρ (σ n) (fun i => Par.pull g hg.2 (x i)) :=
  fun a i => by rw [hp hg, hx]; simp only [map_sum, map_smul]

def Galois (ρ : Res p) (σ : Actions p) (m : Lvl) (x : Fin 2 → Sym p) :=
  ∃ h : ∀ i, x i ∈ SymAt p m, Columns ρ (σ m) (fun i => project (h i))

lemma Galois.mono (hp : Pull σ) {m n : Lvl} {x}
    (hx : Galois ρ σ m x) (hle : m ≤ n) : Galois ρ σ n x := by
  obtain ⟨h, hx⟩ := hx
  refine ⟨fun i => SymAt_mono hle (h i), ?_⟩
  simpa only [project_mono hle (h _)] using hx.pull hp (Dom.one hle)

variable {m : DLvl q 1} (M : Geom σ q)

def ScalarF (ρ : Res p) (q : Primes) :=
  ∃ c : ZMod p, (ρ (FrobQ q)).val = c • (1 : GR.Mat (ZMod p))

variable [FrobeniusDensity] [ParBoundary]

lemma kernel_scalar (hp : Pull σ) (hρ : ρ.Good) (hne : q ≠ p)
    {x : Fin 2 → Sym p} (hx : Galois ρ σ m x) (he : ∀ i, Eigen ρ (x i))
    (hn : x ≠ 0) (hk : ∀ i, ∀ h : x i ∈ SymAt p m, (project h, 0) ∈ M.graph m) :
    ScalarF ρ q := by
  obtain ⟨h, hx⟩ := hx
  let l := m.setDepth 2
  have d := (m.dom_fricke one_lt_two).inv
  have d' := Dom.one d.le
  have hn' : (fun i => Par.pull 1 d'.2 (project (h i))) ≠ 0 := by
    intro he'
    refine hn (funext fun i => Boundary.eigen_zero (m := l) ?_ (he i) hρ)
    exact ⟨_, (project_mono d'.le (h i)).trans (congrFun he' i)⟩
  refine (hx.pull hp d).scalar (hx.pull hp d') hρ hn' (FrobQ q) (-q.val) ?_ ?_
  · rw [Ne, neg_eq_zero, CharP.cast_eq_zero_iff _ p.val,
      Nat.prime_dvd_prime_iff_eq p.prop q.prop]
    exact fun e => hne (Subtype.ext e.symm)
  · intro i
    rw [hp d, neg_smul, Nat.cast_smul_eq_nsmul]
    exact M.fricke_graph (hk i (h i))

lemma rel_scalar (hp : Pull σ) (hρ : ρ.Good) (hne : q ≠ p)
    {x : Fin 2 → Sym p} (hx : Galois ρ σ m x) (he : ∀ i, Eigen ρ (x i))
    (hn : x ≠ 0) (hk : ∀ i j, (x i, 0) ∈ rel M j) :
    ScalarF ρ q := by
  obtain ⟨n, hle, hk'⟩ := ((eventually_ge_atTop m).and (eventually_all.mpr
    fun i => eventual_kernel M (hk i))).exists
  exact kernel_scalar M hp hρ hne (m := n) (hx.mono hp hle) he hn hk'

structure Upper (ρ : Res p) (σ : Actions p) (m : DLvl q 1) (t : Test (kBar p) GLAd) where
  x : Fin 2 → t.IX → Sym p
  columns (i) : (t.iwRestrict q).AreColumns (rep p) (x i)
  eigen (i j) : Eigen ρ (x i j)
  gal (j) : Galois ρ σ m (fun i => x i j)
  ne : x ≠ 0

variable {t : Test (kBar p) GLAd} (U : Upper ρ σ m t)

include M U in
theorem obstruction [GLq.Hecke]
    (hf : ∀ n, Module.Finite (kBar p) (SymAt p n))
    (hs : ∀ n, Function.Surjective (Scalar.restrict (K := K n) (R := kBar p)))
    (hp : Pull σ) (hρ : ρ.Good) (hne : q ≠ p) (hr : (ρ.loc q).Unram)
    (ht : Nice q t) (hn : Absent ρ t) :
    ScalarF ρ q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp U.ne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  refine rel_scalar M hp hρ hne (m := m) (U.gal j)
    (fun a => U.eigen a j) (fun hz => hj (congrFun hz i)) ?_
  intro a k
  refine (good_rel M k).vanish hf hρ ht hn (U.eigen a) (U.columns a) ?_ j
  intro b
  obtain ⟨hx, hc⟩ := U.gal b
  refine eigen_domain M hs hρ (m := m) (hx a) ?_ (U.eigen a b) k
  refine ⟨fun g hg => hc.inertia hr g hg a, ?_⟩
  intro g hg
  have hfix := (U.columns a).fixedAt ht.single_iw b
  change Par.pull _ (Dom.single_I m hg).2 (project (hx a)) = _
  rw [← project_shift (Dom.single_I m hg)]
  exact congrArg Scalar.restrict (Subtype.ext ((GLAd.mem_fixedAt _).mp hfix g hg))

end Pat.MZ
end OAI.NumberTheory.Transcendence.Modularity
