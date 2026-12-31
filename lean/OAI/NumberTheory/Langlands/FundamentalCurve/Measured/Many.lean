module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Atlas rings have many units and totally separated spectrum
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open TopologicalSpace

namespace Patch

variable {R : Type} [CommRing R] (P : Patch R)
  {ι : Type} (s : Finset ι) (u : ι → P.Tile)

lemma mass_inter (u) {t l r} (d : Split t l r) :
    P.mass (t ⊓ u) = P.mass (l ⊓ u) + P.mass (r ⊓ u) := by
  rw [← d.sup, inf_sup_right, P.mass_sup]
  exact d.disjoint.mono inf_le_left inf_le_left

lemma exists_atom (x : P.X) :
    ∃ v : P.Tile, x ∈ v ∧ ∀ i ∈ s, x ∈ u i ∧ v ≤ u i ∨ x ∉ u i ∧ Disjoint v (u i) := by
  classical
  let a i := if x ∈ u i then u i else (u i)ᶜ
  refine ⟨s.inf a, ?_, ?_⟩
  · induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty]; trivial
    | insert i s _ ih =>
      rw [Finset.inf_insert]
      refine ⟨?_, ih⟩
      change x ∈ a i
      unfold a
      split <;> assumption
  intro i hi
  have h := Finset.inf_le (f := a) hi
  by_cases hm : x ∈ u i
  · exact .inl ⟨hm, by simpa [a,hm] using h⟩
  · exact .inr ⟨hm, le_compl_iff_disjoint_right.mp (by simpa [a,hm] using h)⟩

open Classical in
lemma sum_mass_le {n : ℕ} (h : ∀ x, (s.filter (x ∈ u ·)).card ≤ n) :
    ∑ i ∈ s, P.mass (u i) ≤ n := by
  let Q t (_ : t ≤ ⊤) := ∑ i ∈ s, P.mass (t ⊓ u i) ≤ n * P.mass t
  suffices hh : Q ⊤ le_rfl by simpa [Q,P.mass_top] using hh
  refine tile_induction Q ?_ ?_ ?_
  · simp [Q]
  · intro t l r _ d hl hr
    dsimp only [Q]
    simp_rw [P.mass_inter _ d]
    rw [Finset.sum_add_distrib, ← d.sup, P.mass_sup d.disjoint, mul_add]
    exact add_le_add hl hr
  · intro x _
    obtain ⟨v,xv,hv⟩ := P.exists_atom s u x
    refine ⟨v,xv, fun t _ ht => ?_⟩
    calc
      ∑ i ∈ s, P.mass (t ⊓ u i)
          = ∑ i ∈ s, if x ∈ u i then P.mass t else 0 := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            rcases hv i hi with ⟨hx,hle⟩ | ⟨hx,hd⟩
            · rw [ite_eq_left hx, inf_of_le_left (ht.trans hle)]
            · rw [ite_eq_right hx, (hd.mono_left ht).eq_bot, P.mass_bot]
      _ = ↑(s.filter (x ∈ u ·)).card * P.mass t := by simp [← Finset.sum_filter]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h x) (P.nonneg _)

end Patch

namespace Atlas

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {P : Patch R}
  (A : Atlas R P) (s : P.Tile)

lemma badTile (a : A.F s) :
    ∃ (t : P.Tile) (h : t ≤ s), A.res h a = 0 ∧ (t = ⊥ → IsUnit a) := by
  by_cases ha : IsUnit a
  · exact ⟨⊥,bot_le,Subsingleton.elim ..,fun _ => ha⟩
  rw [unit_iff] at ha
  push Not at ha
  obtain ⟨x,hx,ha⟩ := ha
  obtain ⟨t,h,xt,h0⟩ := A.smaller_zero ha
  exact ⟨t,h,h0,fun e => (show x ∈ (⊥ : P.Tile) from e ▸ xt).elim⟩

lemma card_le {n} (u : Fin n → A.F s) (hu : Ideal.span (Set.range u) = ⊤)
    (x) (hx : x ∈ s) (z : Finset k)
    (h : ∀ c ∈ z, A.atPt x hx (∑ i, c ^ i.val • u i) = 0) :
    z.card ≤ n := by
  by_contra! hh
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := z) (by simpa using hh.le)
  have h0 : (fun i => A.atPt x hx (u i)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      ((algebraMap k (A.K x)).injective.comp (Subtype.val_injective.comp e.injective))
    intro j
    have hc := h _ (e j).property
    rw [map_sum] at hc
    simp_rw [map_smul,Algebra.smul_def,map_pow] at hc
    exact hc
  have hker : ⊤ ≤ RingHom.ker (A.atPt x hx) := by
    rw [← hu, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact congrFun h0 i
  have : A.atPt x hx 1 = 0 := hker trivial
  exact one_ne_zero ((map_one _).symm.trans this)

public theorem many [Uncountable k] : Trop.ManyUnits k (A.F s) := by
  classical
  intro n u hu
  let a (c : k) := ∑ i, c ^ i.val • u i
  choose t h h0 hb using fun c => A.badTile s (a c)
  have hs : Summable (fun c => P.mass (t c)) := by
    refine summable_of_sum_le (fun _ => P.nonneg _) (c := (n:ℝ)) (fun z => ?_)
    apply P.sum_mass_le
    intro x
    by_cases hx : x ∈ s
    · apply A.card_le s u hu x hx
      intro c hc
      change A.atPt x hx (a c) = 0
      rw [← A.at_res (h c) x (Finset.mem_filter.mp hc).2, h0, map_zero]
    · rw [Finset.filter_false_of_mem (fun c _ hm => hx (h c hm))]
      exact Nat.zero_le _
  intro hf
  have : (Set.univ : Set k).Countable := by
    apply (hf.countable.union hs.countable_support).mono
    intro c _
    by_cases hc : t c = ⊥
    · exact .inl (hb c hc)
    · exact .inr (P.pos hc).ne'
  exact Set.not_countable_univ this


lemma regular (a : A.F s) : ∃ b, a*b*a = a := by
  let Q t (h : t ≤ s) := ∃ b, A.res h a * b * A.res h a = A.res h a
  suffices Q s le_rfl by
    dsimp only [Q] at this
    rw [A.id] at this
    exact this
  refine tile_induction Q ⟨0,Subsingleton.elim ..⟩ ?_ ?_
  · rintro t l r h d ⟨b,hb⟩ ⟨c,hc⟩
    obtain ⟨f,hl,hr⟩ := A.glue d b c
    refine ⟨f,A.res_ext d ?_ ?_⟩
    · rw [map_mul,map_mul,hl,res_res,hb]
    · rw [map_mul,map_mul,hr,res_res,hc]
  · intro x hx
    by_cases hz : A.atPt x hx a = 0
    · obtain ⟨u,g,xu,h0⟩ := A.smaller_zero hz
      refine ⟨u,xu,fun t _ h => ⟨0, ?_⟩⟩
      rw [← A.res_res g h, h0,map_zero,mul_zero]
    · obtain ⟨u,g,xu,ha⟩ := A.smaller_unit hz
      obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ha
      refine ⟨u,xu,fun t _ h => ⟨A.res h b, ?_⟩⟩
      rw [← A.res_res g h, ← map_mul,hb,map_one,one_mul]

open PrimeSpectrum in
public instance : TotallySeparatedSpace (PrimeSpectrum (A.F s)) := by
  have h (a : A.F s) : IsClopen (basicOpen a : Set (PrimeSpectrum (A.F s))) := by
    obtain ⟨b,hb⟩ := A.regular s a
    have : basicOpen a = basicOpen (a*b) :=
      le_antisymm (by nth_rw 1 [← hb]; exact basicOpen_mul_le_left ..)
        (basicOpen_mul_le_left ..)
    rw [this]
    apply isClopen_basicOpen_of_mul_add _ (1 - a*b) _ (by simp)
    rw [mul_sub,mul_one,← mul_assoc,hb,sub_self]
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y hxy
  have : ¬∀ a, a ∈ x.asIdeal ↔ a ∈ y.asIdeal := fun he =>
    hxy (PrimeSpectrum.ext (SetLike.ext he))
  obtain ⟨a,ha⟩ := not_forall.mp this
  by_cases hx : a ∈ x.asIdeal
  · have hy : a ∉ y.asIdeal := fun hy => ha (iff_of_true hx hy)
    exact ⟨_, (h a).compl, fun hh => hh hx, fun hh => hh hy⟩
  · have hy : a ∈ y.asIdeal := not_not.mp fun hy => ha (iff_of_false hx hy)
    exact ⟨_, h a, hx, fun hh => hh hy⟩

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
