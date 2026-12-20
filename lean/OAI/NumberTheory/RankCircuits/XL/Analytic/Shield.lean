module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Pattern
import OAI.NumberTheory.RankCircuits.XL.Auto.FG

/-!
# Representatives and finite-level finiteness

Light horizontal representatives and Kummer classes. Inject into
parabolic characters via the loop relation.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped Manifold

variable {p : Primes} {w v : V p} {f g : QG → Divs p}
variable {N k : ℕ} {x y : X} {F G : ℍ → ℂ}

namespace FieldChart

structure Shield (N k : ℕ) (w : V p) (x : X) : Prop where
  rep : Rep (p.val^k) w x
  horiz : Horiz (full N) (p.val^k) x
  light : Light x

lemma shield_of (rep : Rep (p.val^k) w x)
    (hx : Horiz (full N) (p.val^k) x) :
    ∃ y, Shield N k w y := by
  obtain ⟨d,md,l,dn,l'⟩ := denominator_one x
  refine ⟨_,rep.shift dn,hx.mul (.nth (full_mono (one_dvd N) md) dn),?_⟩
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (pp_nz p k)
  rw [e,pow_succ',← mul_assoc]
  exact l'.mul (l.pow i)

lemma shield_for [ReturnLaw] (hN : 3 ≤ N) (h : At N w)
    (hk : (p.val^k : ℕ) • w = 0) :
    ∃ y, Shield N k w y := by
  obtain ⟨_,rep,hx⟩ := h.rep hN hk
  exact shield_of rep hx

lemma Shield.root (s : Shield N k w x) : ∃ F, Rooted N (p.val^k) x F :=
  Rooted.make (pp_nz p k) s.horiz s.light

variable [NeZero N]


lemma Shield.character [Weighted] (s : Shield N k w x) :
    ∃ f, Par N f ∧ Low N k f ∧ Loop w f := by
  obtain ⟨F,r⟩ := s.root
  obtain ⟨f,pf,l,d⟩ := r.pattern
  exact ⟨f,pf,l,d.loop r s.rep⟩

lemma loop_total [Weighted] (w : V p) :
    ∃ M, M ≠ 0 ∧ ∃ f, Par M f ∧ Loop w f := by
  obtain ⟨M,hM,k,x,rep,h⟩ := at_cover w
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨_,s⟩ := shield_of rep h
  obtain ⟨f,pf,_,d⟩ := s.character
  exact ⟨M,hM.ne',f,pf,d⟩

variable (p N)

-- As in Auto.gamma_bound, use finite submonoid generators.
lemma finite_shield [Weighted] (k : ℕ) :
    Set.Finite {w : V p | ∃ x, Shield N k w x} := by
  obtain ⟨s,e,hs⟩ := (Submonoid.fg_iff _).mp
    ((Subgroup.fg_iff_submonoid_fg _).mp (GammaQ_fg N))
  have m {γ} : γ ∈ Submonoid.closure s ↔ γ ∈ GammaQ N := by rw [e]; rfl
  let W := {w : V p | ∃ x, Shield N k w x}
  choose f hf lf l using (fun i : W => i.property.choose_spec.character)
  let cod := {x : Divs p | (p.val^k : ℕ) • x = 0}
  have : Finite s := hs
  have : Finite cod := Divs.finite_torsion p k
  let g (i : W) (a : s) : cod := ⟨f i a,lf i _ (m.mp (Submonoid.subset_closure a.prop))⟩
  change Finite W
  apply Finite.of_injective g
  intro i j eq
  apply Subtype.ext
  apply ((l i).unique (l j)).mpr
  filter_upwards [eventually_GammaQ N] with γ hg
  rw [← m] at hg
  induction hg using Submonoid.closure_induction with
  | mem a ha => exact congrArg Subtype.val (congrFun eq ⟨a,ha⟩)
  | one =>
      have h (i : W) : f i 1 = 0 := (hf i).vanishes _ (one_mem _) (↑(0:ℚ)) (one_smul ..)
      exact (h i).trans (h j).symm
  | mul a b ha hb ea eb =>
      rw [(hf i).mul a (m.mp ha) b (m.mp hb),(hf j).mul a (m.mp ha) b (m.mp hb),ea,eb]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
