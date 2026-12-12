module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Recipe
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.GoodProof
import OAI.NumberTheory.Transcendence.Modularity.GalEC.TraceTwo
import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelTateForm
import OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof

/-!
# Local recipe for integral j
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Arith Arith.Local IsLocalRing WeierstrassCurve

-- Variant of Pt.from_fixed
private lemma Pt.from_forall_fixed {k K : Type} [Field k] [Field K]
    (E : EC k) (i : k →+* K) {G : Type} (f : G → K →+* K)
    (hg : ∀ z, (∀ g, f g z = z) → z ∈ Set.range i)
    (P : (E.map i).Pt) (h : ∀ g, P.val.map (f g) = P.val) :
    ∃ P' : E.Pt, P'.map i = P := by
  obtain rfl|hp := eq_or_ne P 0
  · exact ⟨0,by simp⟩
  have ha := isAff_iff.mpr hp
  obtain ⟨x,hx⟩ := hg _ fun _ => by rw [← ha.x_map]; unfold Pt.x; rw [val_map,h]
  obtain ⟨y,hy⟩ := hg _ fun _ => by rw [← ha.y_map]; unfold Pt.y; rw [val_map,h]
  have he := (E.toAffine.map_equation i.injective x y).mp (by rw [hx,hy]; exact ha.eqn)
  refine ⟨E.aff x y he, ?_⟩
  have he' := E.isAff_aff x y he
  exact (rep_aff.mpr
    ⟨he'.map i, by rw [he'.x_map,x_aff,hx], by rw [he'.y_map,y_aff,hy]⟩).unique ha.rep

open GoodProof

variable (T : FiniteInput) {p q : Nat.Primes}

include T

lemma exists_unram_of_trace (E : EC ℚ_[q])
    (ht : Recipe.Unip (E.trTate p (S := Qpbar q))) (n : ℕ) :
    ∃ P : (E.map (Unram.incl q)).Pt, addOrderOf P = p.val ^ (n+1) := by
  obtain ⟨P,hP,h⟩ := exists_point_of_inertia_trace E p
    (T.basis _ p (unit_charZero ..)).some ht n
  let F := E.map (Unram.incl q)
  let i := algebraMap (unram q) (Qpbar q)
  obtain ⟨x,hx⟩ := Pt.from_forall_fixed F i (fun g : inertia q => g.1.toRingHom)
    (fun z hz => ⟨⟨z,(mem_unram q).mpr fun g hg => hz ⟨g,hg⟩⟩,rfl⟩)
    P (fun g => congrArg Pt.val (h _ g.2))
  refine ⟨x, ?_⟩
  rw [← addOrderOf_injective (F.mapPt i) (Pt.map_injective i.injective)]
  exact (congrArg _ hx).trans hP

namespace Equation
open Unram

variable (e : Equation q)

lemma good_of_trace (he : Economical ℚ_[q] e.M) (hj : ‖e.generic.j‖ ≤ 1)
    (hne : q ≠ p) (hp : p.val = 2 ∨ p.val = 5)
    (ht : Recipe.Unip (e.t p)) : IsUnit e.M.Δ := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, p.val ^ (n+1) = 4 ∨ p.val ^ (n+1) = 5 := by
    rcases hp with h|h
    · exact ⟨1,.inl (by rw [h]; decide)⟩
    · exact ⟨0,.inr (by rw [h]; decide)⟩
  obtain ⟨P,hP⟩ := exists_unram_of_trace T e.generic ht n
  have hu : IsUnit (↑(p.val ^ (n+1)) : O q) := by
    rw [← isUnit_map_iff (algebraMap (O q) (OBar q)), map_natCast, Nat.cast_pow]
    exact (unit_OBar hne).pow _
  obtain ⟨N,⟨w⟩⟩ := LLC.TNF.good_reduction hn hu _ P hP
    ⟨⟨Unram.incl q e.generic.j, (norm_incl _).le.trans hj⟩,
      (WeierstrassCurve.map_j e.generic.1 (Unram.incl q)).symm⟩
  exact (e.unram_semistable he N.1 (.inl N.isUnit_Δ) w.c w.equation).1 N.isUnit_Δ

lemma fits_good (hne : q ≠ p) (hd : IsUnit e.M.Δ) : e.Fits p := by
  have : e.M.IsElliptic := ⟨hd⟩
  let M : EC ℤ_[q] := ⟨e.M⟩
  obtain ⟨b⟩ := T.basis (e.generic.map (algebraMap _ (Qpbar q))) p (unit_charZero ..)
  have hu : Recipe.Unip (e.t p) := by
    intro g hg
    have h : e.generic.galTate p g = 1 := good_unram T M hne g hg
    rw [t, trTate, LinearMap.trace_eq_matrix_trace _ b, h, LinearMap.toMatrix_one]
    simp
  have hf : e.t p (Frob q) = M.modelTrace := (good_Frob T M hne).1
  have red_eq : redPair e.reduction = (M.modelTrace, (q.val : ℤ)) := redPair_trace M
  rw [Fits, red, red_eq]
  simp only [Int.cast_natCast, ← hf]
  apply Recipe.Fits.good hu
  rw [hf]
  have hq : (1 : ℤ) < q.val := by exact_mod_cast q.2.one_lt
  have hn : M.modelTrace ^ 2 ≠ ((q.val : ℤ) + 1) ^ 2 := by
    apply ne_of_lt
    nlinarith [modelTrace_sq_le T M]
  exact_mod_cast hn

lemma fits_bounded (he : Economical ℚ_[q] e.M) (hj : ‖e.generic.j‖ ≤ 1)
    (hne : q ≠ p) (hp : p.val = 2 ∨ p.val = 5) : e.Fits p := by
  by_cases hd : IsUnit e.M.Δ
  · exact fits_good T e hne hd
  · exact e.additive hd (mt (e.delta_of_c4 hj) hd) (mt (good_of_trace T e he hj hne hp) hd)

end Equation
end OAI.NumberTheory.Transcendence.Modularity.EC
