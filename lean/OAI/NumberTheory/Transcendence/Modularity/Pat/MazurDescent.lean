module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurBasic
public import OAI.NumberTheory.Transcendence.Modularity.Pat.ShellRealization
import OAI.NumberTheory.Transcendence.Modularity.LLC.FAwayK

/-!
# Descending eigen-symbols

An abstract criterion for promoting an Iwahori residual system to
a spherical one, across a linear relation (later: one piece of the
geometric restriction map). The hypotheses allow a kernel consisting
of weak boundary classes; i.e., classes which restrict to zero as
parabolic classes at *some* level of the tower, possibly depending on
the class.

Assume no descent of the residual system. Then every family of eigen-symbols
transforming with Iwahori test, in the relation's domain, lies in the
relation's kernel on the upper side.

Proof: choose lifts and apply an auxiliary operator killing all weak
boundaries on the lifts' fixed level; this produces a literal family of
eigen-symbols transforming with the spherical test.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

namespace Pat.MZ

open Nat (Primes)
open Arith Arith.Local Filter LLC

variable {p q : Primes} {ρ : Res p}

/-- A spherical-q test. -/
structure Nice {R : Type} [CommRing R] (q : Primes) (t : Test R GLAd) : Prop where
  le : t.H ≤ GLAd.K
  single (g) : g ∈ GLq.K q → GLAd.single q g ∈ t.ker

lemma exists_dlvl {H : Subgroup GLAd} (ho : IsOpen (H : Set GLAd)) {d : ℕ}
    (h : ∀ g ∈ GLq.Kp q d, GLAd.single q g ∈ H) :
    ∃ m : DLvl q d, K m ≤ H := by
  obtain ⟨m, -, hm⟩ := (DLvl.awayK_basis q d).mem_iff.mp
    ((ho.preimage continuous_subtype_val).mem_nhds
      (H.one_mem : (1 : GLAd.Away {q}).val ∈ H))
  refine ⟨m, fun g hg => ?_⟩
  let x := GLAd.single q (g q)
  have hx := (mem_K ..).mp hg q
  have hx' : x ∈ K m := (single_mem_K ..).mpr hx
  let y : GLAd.Away {q} := ⟨g * x⁻¹, (R.mem_away ..).mpr (by simp [x, GLAd.single])⟩
  have hy0 : y.val ∈ K m := show g * x⁻¹ ∈ K m from mul_mem hg (inv_mem hx')
  have hy : g * x⁻¹ ∈ H := @hm y hy0
  rw [m.depth] at hx
  simpa [x] using mul_mem hy (h _ hx)

namespace Nice

variable {R S : Type} [CommRing R] [CommRing S] {t : Test R GLAd} (ht : Nice q t)
include ht

lemma map (f : R →+* S) : Nice q (t.map f) :=
  ⟨ht.le, fun g hg => t.ker_le_map_ker f (ht.single g hg)⟩

lemma single_iw (g) (hg : g ∈ GLq.I q) : GLAd.single q g ∈ (t.iwRestrict q).ker :=
  (t.iwRestrict_mem_ker ..).mpr
    ⟨ht.single _ (GLq.K0_le q 1 hg), by simpa [GLAd.single]⟩

lemma exists_level : ∃ m : DLvl q 1, K m ≤ (t.iwRestrict q).ker :=
  exists_dlvl (t.iwRestrict q).ker_open fun _ hg =>
    ht.single_iw _ (GLq.Kp_le_K0 q 1 hg)

/-- Split off the q-part of a test-group element. -/
lemma split (g : t.H) :
    ∃ g' : (t.iwRestrict q).H, g'.val q = 1 ∧
      (t.iwRestrict q).ρ g' = t.ρ g ∧
      ∃ k ∈ GLq.K q, g.val = g'.val * GLAd.single q k := by
  let k := g.val q
  have hk := (GLAd.mem_K _).mp (ht.le g.prop) q
  obtain ⟨hh, he⟩ := t.mem_ker.mp (inv_mem (ht.single k hk))
  let u : t.H := ⟨_, hh⟩
  have eq : (g * u).val q = 1 := by simp [u, k, GLAd.single]
  refine ⟨⟨_, (t.iwRestrict_mem ..).mpr ⟨(g*u).prop, eq.symm ▸ one_mem _⟩⟩,
    eq, ?_, k, hk, (inv_mul_cancel_right ..).symm⟩
  exact (map_mul t.ρ g u).trans (by rw [show t.ρ u = 1 from he, mul_one])

end Nice

def Absent (ρ : Res p) (t : Test (kBar p) GLAd) :=
  ∀ x : t.IX → Sym p, (∀ i, IsSymbol (x i)) →
    t.AreColumns (rep p) x → (∀ i, Eigen ρ (x i)) → x = 0

abbrev Rel (p : Primes) := Submodule (kBar p) (Sym p × Sym p)

structure GoodRel (q : Primes) (P : Rel p) : Prop where
  shift {x y} : (x, y) ∈ P → ∀ g, g q = 1 → (shiftOp p g x, shiftOp p g y) ∈ P
  low {x y} : (x, y) ∈ P → ∃ m : DLvl q 0, y ∈ SymAt p m
  boundary {y} : (0, y) ∈ P → ∃ m, Boundary y m

variable {P : Rel p} {t : Test (kBar p) GLAd}
variable {m : Lvl} {v : Primes}
variable {x y : Sym p}

lemma pair_sum_mem {ι : Type*} [Fintype ι] {x y : ι → Sym p} (h : ∀ i, (x i, y i) ∈ P) :
    (∑ i, x i, ∑ i, y i) ∈ P := by rw [prod_mk_sum]; exact P.sum_mem fun i _ => h i

lemma pair_smul_mem (a : kBar p) (h : (x, y) ∈ P) : (a • x, a • y) ∈ P :=
  P.smul_mem a h

lemma GoodRel.single (hP : GoodRel q P) (h : (x, y) ∈ P) (hne : v ≠ q) (g) :
    (shiftOp p (GLAd.single v g) x, shiftOp p (GLAd.single v g) y) ∈ P :=
  hP.shift h _ (R.single_ne _ hne.symm _)

lemma GoodRel.opT (hP : GoodRel q P) (h : (x, y) ∈ P) (hne : v ≠ q) :
    (T p v x, T p v y) ∈ P := by
  simp only [T, GLAd.opT_def, GLAd.opU_def, LinearMap.add_apply, LinearMap.sum_apply]
  rw [← Prod.mk_add_mk]
  exact add_mem (pair_sum_mem fun _ => hP.single h hne _) (hP.single h hne _)

lemma GoodRel.opS (hP : GoodRel q P) (h : (x, y) ∈ P) (hne : v ≠ q) :
    (S p v x, S p v y) ∈ P :=
  hP.single h hne _

lemma GoodRel.op_eis (hP : GoodRel q P) (h : (x, y) ∈ P) (hne : v ≠ q) :
    (eis p v x, eis p v y) ∈ P :=
  sub_mem (hP.opT h hne) (pair_smul_mem (v.val+1) h)

/-- Forward transport at a level by the auxiliary Eisenstein operator. -/
def Clean (P : Rel p) (m : Lvl) (v : Primes) :=
  ∀ ⦃x y y'⦄, (x, y) ∈ P → y ∈ SymAt p m →
    (x, y') ∈ P → y' ∈ SymAt p m → eis p v y = eis p v y'

lemma GoodRel.exists_clean [ParBoundary] [FrobeniusDensity] (hP : GoodRel q P)
    (hρ : ρ.Good) (hf : Module.Finite (kBar p) (SymAt p m))
    {Q : Primes → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ v, Q v ∧ eps ρ v ≠ 0 ∧ Clean P m v := by
  let B := SymAt p m ⊓ P.comap (LinearMap.inr ..)
  have fin : Module.Finite (kBar p) B :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective (show B ≤ SymAt p m from inf_le_left))
  obtain ⟨v, hv, hne, e⟩ := exists_eis_zero hρ fin (fun _ hy => hP.boundary hy.2) h
  refine ⟨v, hv, hne, fun x y y' hy hy1 hy' hy1' => ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  apply e
  exact ⟨sub_mem hy1 hy1', show (0, y-y') ∈ P by simpa using sub_mem hy hy'⟩

lemma GoodRel.eigen [GLq.Hecke] (hP : GoodRel q P)
    (h : (x, y) ∈ P) (he : Eigen ρ x) (hy : y ∈ SymAt p m) (hc : Clean P m v) :
    Eigen ρ (eis p v y) := by
  filter_upwards [he, ae_HasK m, eventually_cofinite_ne q] with w hw hk hn
  constructor
  · rw [← eis_T, ← map_smul]
    exact hc (hP.opT h hn) (T_mem hk hy)
      (by rw [hw.1]; exact pair_smul_mem _ h) (Submodule.smul_mem _ _ hy)
  · rw [← eis_S]
    exact hc (hP.opS h hn) (S_mem _ hy) (by rw [hw.2]; exact h) hy

variable {x y : t.IX → Sym p}

lemma GoodRel.columns [GLq.Hecke] (hP : GoodRel q P)
    (h : ∀ i, (x i, y i) ∈ P) (ht : Nice q t)
    (hx : (t.iwRestrict q).AreColumns (rep p) x) (hy : ∀ i, y i ∈ SymAt p m)
    (hc : Clean P m v) (hv : HasK m v) (hq : HasK m q) :
    t.AreColumns (rep p) (fun i => eis p v (y i)) := by
  intro g i
  have hg := ht.le g.prop
  change shiftOp p g (eis p v (y i)) = ∑ j, t.ρ g j i • eis p v (y j)
  simp only [← eis_shift hv hg (hy i), ← map_smul, ← map_sum]
  obtain ⟨g', hne, e, k, hk, hg'⟩ := ht.split g
  have shift : shiftOp p g (y i) = shiftOp p g' (y i) := by
    unfold shiftOp
    rw [hg', map_mul, Module.End.mul_apply,
      (GLAd.mem_fixedAt _).mp (hq.sym (hy i)) _ hk]
  apply hc (x := shiftOp p g' (x i))
  · rw [shift]; exact hP.shift (h i) g' hne
  · exact shift_mem (Dom.k m hg) (hy i)
  · have hx' : shiftOp p g' (x i) = ∑ j, t.ρ g j i • x j := by
      rw [← e]
      exact hx g' i
    rw [hx']
    exact pair_sum_mem fun j => pair_smul_mem _ (h j)
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j)

theorem GoodRel.vanish [GLq.Hecke] [ParBoundary] [FrobeniusDensity]
    (hP : GoodRel q P)
    (hf : ∀ m, Module.Finite (kBar p) (SymAt p m))
    (hρ : ρ.Good) (ht : Nice q t) (hn : Absent ρ t)
    (he : ∀ i, Eigen ρ (x i))
    (hx : (t.iwRestrict q).AreColumns (rep p) x)
    (h : ∀ i, ∃ y, (x i, y) ∈ P) (i) :
    (x i, 0) ∈ P := by
  choose y h using h
  choose n hn' using fun j => hP.low (h j)
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun j => eventually_ge_atTop (n j)).exists
  have hy j : y j ∈ SymAt p m := SymAt_mono (hm j) (hn' j)
  obtain ⟨v, ⟨hvq, hkv, hev⟩, hne, hc⟩ := hP.exists_clean hρ (hf m)
    ((eventually_cofinite_ne q).and ((ae_HasK m).and (he i)))
  have e := hn _ (fun j => (eis_mem hkv (hy j)).1)
    (hP.columns h ht hx hy hc hkv (.low m))
    (fun j => hP.eigen (h j) (he j) (hy j) hc)
  have e' : eis p v (y i) = 0 := congrFun e i
  rw [← P.smul_mem_iff hne, Prod.smul_mk, smul_zero, ← hev.eis_eval, ← e']
  exact hP.op_eis (h i) hvq

end Pat.MZ
end OAI.NumberTheory.Transcendence.Modularity
