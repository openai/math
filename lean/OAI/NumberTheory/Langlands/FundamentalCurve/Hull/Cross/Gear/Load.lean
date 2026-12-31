module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Gear

/-!
# Identifying batched scanner cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

variable {G : Ac.{0}} [Abel G] [Space G] {X : G} {n : Type} [Fintype n]
    [Division] [TorsionData] [Phases]

namespace Gear
variable {b : Bundle n X} (z : Gear b)
variable {I J : Type} [Fintype I] [Fintype J]
variable {q : I → Query n J} {p} {s : Stripe I n} {S r}
    (h : Enters b q p s S r)

include h

open scoped Classical in
lemma slot (i : I) (c : P) {g : P → K0} (hg : g ∈ code (s.d-1) (s.u i - c))
    (x : El X) :
    ∃ y, ∀ (a : I × J),
      (Col.copies (I × J) X).proj a ((s.inc S z.A ≫ₐ (z.sleeve r).hom) y) =
      if a.1 = i then
        b.V (r a) (g (S.pt a.2) • b.F p (S.pt a.2+c) x)
      else 0 := by
  let w k := if k = i then g else 0
  have hw k : w k ∈ code (s.d-1) (s.u k - c) := by
    unfold w
    split
    · subst k; exact hg
    · exact Submodule.zero_mem _
  obtain ⟨f,l⟩ := z.stars.lift h.panel h.stripe (z.rowMatch h).denominators (fun _ => c) hw
  refine ⟨f (z.e.hom x), ?_⟩
  rintro ⟨k,j⟩
  rw [← Mor.seq_apply,Mor.seq_assoc,sleeve_proj,Mor.seq_apply,Mor.seq_apply,Mor.seq_apply]
  have e := Mor.congr ((z.rowMatch h).commute (S.pt j+c)) x
  rw [Mor.seq_apply,Mor.seq_apply] at e
  have t := Mor.congr (l k j) (z.e.hom x)
  simp only [Mor.seq_apply,z.scalar,Space.scalar_apply,Space.map_smul,e] at t
  rw [t,Space.map_smul]
  by_cases hi : k=i <;> simp [w,hi]

variable [UnaryLaws]

lemma loaded :
    batch (fun i => b.scanner J (q i)) ≤ (s.inc S z.A ≫ₐ (z.sleeve r).hom).range := by
  classical
  intro v hv
  choose x hx using fun i => show ∃ x, b.map (q i) x = rowOut X I J i v from mem_batch.mp hv i
  let d i := (q i).actual b.T
  have hd i : 0 < d i := (h.good i).pos
  have hw i t : Sample.weight (d i) t ∈
      code (s.d-1) (s.u i - Sample.offset (d i) (s.u i) t) := by
    rw [← h.degree i]
    exact Sample.weight_code (hd i) _ t
  choose y e using fun i t => z.slot h i _ (hw i t) (bipro.proj (fun _ => X) t (x i))
  refine ⟨∑ i, ∑ t, y i t, ?_⟩
  apply pack_ext (Col.copies (I × J) X)
  rintro ⟨i,j⟩
  simp only [Mor.map_sum,e]
  rw [Finset.sum_eq_single i _ (by simp)]
  · simp only [ite_true, ← Mor.map_sum]
    rw [← rowOut_proj,Mor.seq_apply,← hx,b.proj_map,h.twist,h.probe,h.pts,h.loc]
    simp [d,Sample.column,bipro.desc_apply]
  · intro i' _ hi
    simp [Ne.symm hi]

lemma load [TorsionLaws] (sharp : Sharp G) :
    batch (fun i => b.scanner J (q i)) = (s.inc S z.A ≫ₐ (z.sleeve r).hom).range := by
  refine sharp (z.loaded h) ?_
  intro ℓ
  have a i : ℓ.sb (b.scanner J (q i)) = (s.d.toNat:ℝ) * ℓ X := by
    rw [Bundle.scanner, ← Length.rk, ℓ.rk_monic (z.valid.map_monic (h.good i)),
      Sample.Source, Length.apply_bipro]
    simp [h.degree]
  rw [← Length.rk, ℓ.rk_monic ((z.shortStripe h).1.seq (z.sleeve _).hom_monic),
    z.inLength h,length_batch]
  simp [a]

end Gear

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
