module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Standard
public import OAI.NumberTheory.Langlands.AG.GD.Mirror
import OAI.NumberTheory.Langlands.AG.PaneSES
import Mathlib.RingTheory.WittVector.Complete

/-! Elementary diagonal rule for panels. -/

@[expose] public section

noncomputable section
open CategoryTheory Matrix

namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open AG LatticeModifications.Lat

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] {X : Space k}
    {G : GD X} {s : GhostSystem p G n}
    {A : CommAlgCat.{0} k} [PerfectRing A p]
    {L M : s.Lat} {H : Fin n → Prop} [DecidablePred H]

local notation "res" => WittVector.constantCoeff

def Stripe (H : Fin n → Prop) [DecidablePred H] (L M : s.Lat) : Prop :=
  ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A),
    ∃ g : MatUnit n (Ghost p A),
      g.val = diagonal (fun i ↦ if H i then (p : Ghost p A) else 1) ∧
      M.atPt x = gauge g (L.atPt x)

namespace Stripe

variable (hs : Stripe H L M) (h : L.Standard)

include hs h

private lemma image (x : X A) (v : Vec p n A) :
    v ∈ (M.atPt x).sub ↔ ∃ a : Fin n → WittVector p A,
      ∀ i, algebraMap _ _ ((if H i then (p : WittVector p A) else 1) * a i) = v i := by
  obtain ⟨g,hg,hm⟩ := hs A x
  rw [hm, h A x, gauge, mem_transport]
  constructor
  · rintro ⟨w, hw, rfl⟩
    choose a ha using mem_std.mp hw
    refine ⟨a, fun i ↦ ?_⟩
    rw [map_mul, ha, MatUnit.aut_apply, hg, mulVec_diagonal]
    by_cases hi : H i <;> simp [hi]
  · rintro ⟨a, ha⟩
    refine ⟨fun i ↦ algebraMap _ _ (a i), mem_std.mpr (fun i ↦ ⟨_, rfl⟩), ?_⟩
    funext i
    rw [MatUnit.aut_apply, hg, mulVec_diagonal, ← ha]
    by_cases hi : H i <;> simp [hi]

lemma le : M ≤ L := by
  intro A inst x v hv
  obtain ⟨a,ha⟩ := (image hs h x v).mp hv
  rw [h A x]
  exact mem_std.mpr (fun i ↦ ⟨_, ha i⟩)

omit hs h in
private lemma divides (x : WittVector p A) : (p : WittVector p A) ∣ x ↔ res x = 0 := by
  cases subsingleton_or_nontrivial A
  · exact ⟨fun _ ↦ Subsingleton.elim .., fun _ ↦ ⟨0, by ext; apply Subsingleton.elim⟩⟩
  · have := ZeroCast.charP (R := A) p
    rw [← Ideal.mem_span_singleton]
    exact WittVector.mem_span_p_iff_coeff_zero_eq_zero x

lemma member (x : X A) (v : (L.atPt x).sub) :
    v.val ∈ (M.atPt x).sub ↔ ∀ i, H i → res (h.coord x v i) = 0 := by
  rw [image hs h]
  constructor
  · rintro ⟨a,ha⟩ i hi
    refine (divides _).mp ⟨a i, Ghost.witt_injective p A ?_⟩
    rw [h.val, ← ha i, ite_eq_left hi]
  · intro ha
    have d (i) : (if H i then (p : WittVector p A) else 1) ∣ h.coord x v i := by
      split
      · exact (divides _).mpr (ha i ‹_›)
      · exact one_dvd _
    choose a e using d
    exact ⟨a, fun i ↦ by rw [← e, h.val]⟩

lemma receipt [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]
    (P : G.Pane H) (hc : Ink s P.src) :
    ∃ hd : Down (Fintype.card {i // H i}) L M, Nonempty (L.quot M hd.le ≅ P.high.eqc) := by
  let f := (h.rule hc).postMap P.srcHigh
  have hf (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) :
      Function.Surjective (f.app x) := by
    intro w
    obtain ⟨v, hv⟩ := h.rule_surj hc x (fun i ↦ if hi : H i then w ⟨i,hi⟩ else 0)
    refine ⟨v, funext fun i ↦ ?_⟩
    exact (congrFun hv i).trans (dite_eq_left i.property)
  have ker (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) (v : (L.atPt x).sub) :
      v.val ∈ (M.atPt x).sub ↔ f.app x v = 0 := by
    rw [member hs h]
    exact ⟨fun e ↦ funext fun i ↦ e _ i.property, fun e i hi ↦ congrFun e ⟨i,hi⟩⟩
  obtain ⟨M', hd, hk⟩ := f.exists_door hf P.high.hasRank
  have e : M' = M := by
    apply le_antisymm
    · intro A _ x v hv
      exact (ker A x ⟨v,hd.le x hv⟩).mpr ((hk A x _).mp hv)
    · intro A _ x v hv
      exact (hk A x ⟨v,le hs h x hv⟩).mpr ((ker A x _).mp hv)
  subst M'
  exact ⟨hd, (f.exists_doorIso hf P.high.hasRank M hd (fun A _ x v ↦ (ker A x v).mp)).nonempty⟩

end Stripe
end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
