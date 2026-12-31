module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.Perfection
import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.GaugeNear
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil
import Mathlib.Tactic.Abel

/-! # Digits on congruence subgroups -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {l u : ℕ}
    {A B : CommAlgCat.{0} k}
namespace Orbits
open Gauge

section
variable {R : Type} [CommRing R] [PerfectRing R p] [ZeroCast R p]
    {X : Mat p n E R}

lemma pow_one_more {z} (hz : 0 < z) (h : (X-1).Fil z) : (X^p-1).Fil (z+1) := by
  have approx (m : ℕ) : (X^m-1).Fil z ∧ (X^m-1-m • (X-1)).Fil (z+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have a := ih.1.mul h
      rw [pow_succ, show X^m * X - 1 = (X^m-1) + (X-1) + (X^m-1)*(X-1) by
        rw [mul_sub,mul_one,sub_mul,one_mul]; abel]
      refine ⟨(ih.1.add h).add (a.weaken (by omega)), ?_⟩
      rw [succ_nsmul]
      convert ih.2.add (a.weaken (by omega)) using 1
      abel
  have g := (MatFamily.fil_smul_pz (a := 1) (b := z+1) (x := X-1)).mpr (by simpa)
  rw [Laurent.pz_one,Nat.cast_smul_eq_nsmul] at g
  simpa using (approx p).2.add g

lemma power_one (h : (X-1).Fil 1) (m : ℕ) : (X^(p^m)-1).Fil (1+m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ,pow_mul,Nat.cast_succ,← add_assoc]
    exact pow_one_more (by omega) ih

@[expose] def delta (g : Gauge n E (WittVector p R)) : Mat p n E R :=
  matrix (laurent g) - 1

lemma delta_surj (h : X.Fil 1) : ∃ g, delta g = X := by
  obtain ⟨H,e,b⟩ := of_near (X := X+1) (by simpa)
  obtain ⟨g,rfl⟩ := bounded_zero_iff.mp b
  exact ⟨g, by rw [delta,e,add_sub_cancel_right]⟩
end

section
variable [PerfectRing A p]

/-- k subsumed in A; use trunc variant with A explicit as needed. -/
lemma trunc_one (u : ℕ) (g : Gauge n E (WittVector p A)) :
    jetPerf.trunc u g = 1 ↔ (delta g).Fil u := by
  rw [← jetPerf.raw.injective.eq_iff,jetPerf.raw_trunc,map_one,Gauge.trunc_eq_one_iff]
  rfl

lemma trunc_eq (u : ℕ) (g g' : Gauge n E (WittVector p A)) :
    jetPerf.trunc u g = jetPerf.trunc u g' ↔ (delta g - delta g').Fil u := by
  rw [← jetPerf.raw.injective.eq_iff,jetPerf.raw_trunc,jetPerf.raw_trunc,Gauge.trunc_eq_iff,
    delta,delta,sub_sub_sub_cancel_right]

lemma jet_power (le : 1 ≤ (u : ℕ∞)) (a : jetPerf p k n E u A)
    (h : (jetPerf.lower le).app a = 1) : a ^ (p^u) = 1 := by
  obtain ⟨g,rfl⟩ := jetPerf.trunc_surj (zero_lt_one.trans_le le) a
  rw [jetPerf.lower_trunc] at h
  rw [← map_pow,trunc_one,delta,map_pow,map_pow]
  exact (power_one ((trunc_one 1 g).mp h) u).weaken (by omega)

omit [PerfectRing k p] in
lemma delta_map [PerfectRing B p] (g : Gauge n E (WittVector p A)) (φ : A ⟶ B) :
    delta (map (WittVector.map φ.hom.toRingHom) g) = base φ (delta g) := by
  rw [delta,delta,laurent_map,map_sub,map_one]
  rfl

end

variable {z : ℤ}

@[expose] def IsInkJet (f : Strip p k n E z u ⟶ jetPerf p k n E u) : Prop :=
  ∀ g : Gauge n E (WittVector p k), (delta g).Fil z →
    f.app (shadow z u (delta g)) = jetPerf.trunc u g

lemma ink_jet (hz : 1 ≤ z) (u : ℕ) :
    ∃ f : Strip p k n E z u ⟶ jetPerf p k n E u, IsInkJet f := by
  let F : (Strip p k n E z u).BasePts → (jetPerf p k n E u).BasePts :=
    fun x => jetPerf.trunc u (delta_surj ((ink_fil x).weaken hz)).choose
  have d (x) (g : Gauge n E (WittVector p k)) :
      F x = jetPerf.trunc u g ↔ (ink x - delta g).Fil u := by
    rw [show F x = _ from rfl,trunc_eq,(delta_surj ((ink_fil x).weaken hz)).choose_spec]
  obtain ⟨f,e⟩ := pad.regular F (by
    intro A _ x
    obtain ⟨g,hg⟩ := delta_surj ((ink_fil x).weaken hz)
    refine ⟨jetPerf.trunc u g, fun φ => ?_⟩
    rw [jetPerf.map_trunc,d,ink_map,← hg,← delta_map,sub_self]
    exact MatFamily.zero_fil _)
  exact ⟨f,fun g h => (congrFun e.symm _).trans ((d ..).mpr (ink_sub _ h))⟩

lemma shadow_delta (hz : 1 ≤ z) (x : (Strip p k n E z u).BasePts) :
    ∃ g, (delta g).Fil z ∧ shadow z u (delta g) = x := by
  obtain ⟨g,e⟩ := delta_surj ((ink_fil x).weaken hz)
  exact ⟨g,by rw [e]; exact ⟨ink_fil x,shadow_ink x⟩⟩

lemma IsInkJet.injective (hz : 1 ≤ z)
    {f : Strip p k n E z u ⟶ jetPerf p k n E u} (h : IsInkJet f) :
    Function.Injective (f.app : (Strip p k n E z u).BasePts → _) := by
  intro x y
  obtain ⟨g,hg,rfl⟩ := shadow_delta hz x
  obtain ⟨a,ha,rfl⟩ := shadow_delta hz y
  rw [h _ hg,h _ ha,trunc_eq,shadow_eq _ hg ha]
  exact id

lemma kdim_lower [Finite E] [SceneAPI k] [PadDimAPI p k] [Scene (jetPerf p k n E u)]
    (le : (l : ℕ∞) ≤ u) (hl : 0 < l) :
    kdim ((jetPerf.lower le).app ⁻¹' {1} : Set (jetPerf p k n E u).BasePts) =
      Nat.card (Band (n := n) (E := E) (fun _ => (l : ℤ)) (fun _ => (u : ℤ))) := by
  have hz : 1 ≤ (l : ℤ) := by omega
  obtain ⟨f,h⟩ := ink_jet (p := p) (k := k) (n := n) (E := E) hz u
  rw [← PadDimAPI.dimension (p := p) (k := k), ← kdim_univ]
  apply KSet.univ.bij f
  refine ⟨?_,fun _ _ _ _ e => h.injective hz e,?_⟩
  · intro x _
    obtain ⟨g,hg,rfl⟩ := shadow_delta hz x
    rw [h _ hg,Set.mem_preimage,jetPerf.lower_trunc,Set.mem_singleton_iff,trunc_one]
    exact hg
  · intro a ha
    have hu : 0 < (u : ℕ∞) := lt_of_lt_of_le (by exact_mod_cast hl) le
    obtain ⟨g,rfl⟩ := jetPerf.trunc_surj hu a
    rw [Set.mem_preimage,jetPerf.lower_trunc,Set.mem_singleton_iff,trunc_one] at ha
    exact ⟨_,trivial,h _ ha⟩

end Orbits
end OAI.NumberTheory.Langlands.LatticeModifications
