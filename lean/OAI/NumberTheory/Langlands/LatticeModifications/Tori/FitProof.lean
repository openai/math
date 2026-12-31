module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Fit
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.MGL.BasicMap
import OAI.NumberTheory.Langlands.BasicTop
import OAI.NumberTheory.Langlands.MGL.Characters
import OAI.NumberTheory.Langlands.Adele.StrongApprox

/-!
# Fit from additive strong approximation

We prove the needed density directly via root generation (not the full
strong approximation theorem). Right multiplication by a root at a
diagonal place can be passed through the apartment via conjugation, at the
cost of changing its parameter; at that point approximate the parameter
adèle by rational plus a correction at a free place.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

open scoped Pointwise
open _root_.NumberField MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

variable {S : Set (Place F)}

private lemma apt_mul {g h : G} (a : apartment S g) (b : apartment S h) :
    apartment S (g * h) := by
  intro v hv
  rw [map_mul]
  exact diag.range.mul_mem (a _ hv) (b _ hv)

private lemma apt_single {v : Place F} (x : MGL n v.Comp)
    (hx : v ∉ S → x ∈ diag.range) : apartment S (single v x) := by
  intro w hw
  obtain rfl | h := eq_or_ne w v
  · simpa using hx hw
  · rw [eval_single_of_ne h]
    exact diag.range.one_mem

set_option quotPrecheck false in
local notation "C" => closure (Set.range rat * {g : G | apartment S g})
set_option quotPrecheck false in
local notation "P" => fun g ↦ ∀ y ∈ C, y * g ∈ C

private lemma p_ext (g : G)
    (h : ∀ (r : MGL n F) a, apartment S a → rat r * a * g ∈ C) : P g := by
  intro y hy
  refine (isClosed_closure.preimage (f := fun x ↦ x * g) (by fun_prop)).closure_subset_iff.mpr
    ?_ hy
  rintro _ ⟨_, ⟨r, rfl⟩, a, ha, rfl⟩
  exact h r a ha

private lemma p_apt {g : G} (hg : apartment S g) : P g := by
  apply p_ext
  intro r a ha
  rw [mul_assoc]
  exact subset_closure (Set.mul_mem_mul (Set.mem_range_self r) (apt_mul ha hg))

variable (dense : ∀ v : Place F,
    Dense (Set.range (algebraMap F (Adele F)) + Set.range (Adele.single v))) (hS : S.Nonempty)
include dense hS

omit dense hS in
private lemma root_single {i j : Fin n} (h : i ≠ j) (v : Place F) (x : v.Comp) :
    root h (Adele.single v x) = single v (root h x) := by
  apply ext_eval
  intro w
  have aux (t : Adele F) : eval w (root h t) = root h (t w) :=
    map_root (Adele.eval w).toRingHom h t
  obtain rfl | h := eq_or_ne w v <;> simp [*]

private lemma c_root {i j : Fin n} (h : i ≠ j) (r : MGL n F)
    (a : G) (ha : apartment S a) (x : Adele F) :
    rat r * root h x * a ∈ C := by
  obtain ⟨v, hv⟩ := hS
  refine (isClosed_closure.preimage (f := fun y ↦ rat r * root h y * a)
    (by fun_prop)).closure_subset_iff.mpr ?_ (dense v x)
  rintro _ ⟨_, ⟨t, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
  simp only [Set.mem_preimage, root_add, root_single]
  have e : root h (algebraMap F (Adele F) t) = rat (root h t) := (map_root _ h t).symm
  rw [e, ← mul_assoc, ← map_mul, mul_assoc]
  exact subset_closure (Set.mul_mem_mul (Set.mem_range_self _)
    (apt_mul (apt_single _ (fun e ↦ absurd hv e)) ha))

private lemma p_root (v : Place F) {i j : Fin n} (h : i ≠ j) (x : v.Comp) :
    P (single v (root h x)) := by
  by_cases hv : v ∈ S
  · exact p_apt (apt_single _ fun e ↦ absurd hv e)
  apply p_ext
  intro r a ha
  obtain ⟨d, hd⟩ := ha v hv
  let y := (d i / d j).val * x
  have e : a * single v (root h x) = root h (Adele.single v y) * a := by
    rw [root_single]
    apply ext_eval; intro w
    obtain rfl | h := eq_or_ne w v
    · simp only [map_mul, eval_single, ← hd, diag_mul_root, y]
    · simp [h]
  rw [mul_assoc, e, ← mul_assoc]
  exact c_root dense hS h r a ha _

private lemma p_all (g : G) : P g := by
  have mul (a b) (ha : P a) (hb : P b) : P (a * b) := by
    intro y hy
    rw [← mul_assoc]
    exact hb _ (ha y hy)
  refine adelic_induction g ?_ mul ?_
  · intro v a
    refine diag_root_induction a ?_ ?_ ?_
    · exact fun d ↦ p_apt (apt_single _ fun _ ↦ ⟨d, rfl⟩)
    · exact fun _ _ h x ↦ p_root dense hS v h x
    · intro a b ha hb
      rw [map_mul]
      exact mul _ _ ha hb
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun y ↦ isClosed_iInter (fun _ ↦
      isClosed_closure.preimage (f := fun x ↦ y * x) (by fun_prop)))

omit dense hS in
public theorem fit_of_strongApprox (additive : ∀ {F : Type} [Field F] [NumberField F]
    (v : Place F), Dense (Set.range (algebraMap F (Adele F)) + Set.range (Adele.single v))) :
    Fit where
  dense {n F _ _} S hS g := by
    rw [← one_mul g]
    apply p_all additive hS g
    refine subset_closure ⟨_, ⟨1, rfl⟩, 1, ?_, by simp⟩
    intro v hv
    rw [map_one]
    exact diag.range.one_mem

omit dense hS in
public theorem fit : Fit := by
  apply fit_of_strongApprox
  intro F _ _ v
  refine (Adele.dense_diagonal_single v).mono ?_
  rintro _ ⟨a,b,rfl⟩
  exact Set.add_mem_add (Set.mem_range_self _) (Set.mem_range_self _)

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
