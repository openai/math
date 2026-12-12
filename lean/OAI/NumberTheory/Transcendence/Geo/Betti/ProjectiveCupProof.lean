module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ProjectiveCup
public import OAI.NumberTheory.Transcendence.Geo.PD.CupPD
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
import OAI.NumberTheory.Transcendence.Geo.Betti.FinitePt
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Geo.Along.An

/-! # Nonvanishing of cup products via duality on a linear subspace
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Betti

open PSpace

/-- Duality detects classes by cupping (rational version). -/
lemma CupPD.eq_zero_of_cup [Cell.HBFinite] (pd : CupPD)
    {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K)
    [IsProper X.π] [Smooth X.π] {d : ℕ} (hd : ∀ x, X.π.rdim x = d)
    {i j : ℤ} (e : i+j=2*d) {y : cohom ℚ (X.pt (Sp.pt s)) j}
    (h : ∀ x, cupH e x y = 0) : y = 0 := by
  obtain ⟨vol,hv⟩ := pd s X d inferInstance inferInstance hd
  apply (isBaseChange_extendH_pt ℚ ℂ X (Sp.pt s) j).isBC.field_injective
  rw [map_zero]
  apply (hv i j e).1
  rw [map_zero]
  refine (isBaseChange_extendH_pt ℚ ℂ X (Sp.pt s) i).algHom_ext _ _ fun x => ?_
  change vol (cupH e _ _) = 0
  rw [← extendH_cupH,h,map_zero,map_zero]

private lemma supported {S : Scheme.{0}} {s : S.pt ℂ} (h : ProjectiveData s)
    {ι : Type} [Finite ι] {i : ℤ}
    {x : cohom ℚ ((rel ι S).pt s) i} (hx : x ≠ 0) :
    0 ≤ i ∧ Even i ∧ i < 2*Nat.card ι := by
  by_contra hn
  exact hx ((h.subsingleton i hn).elim _ _)

theorem ProjectiveCup.assemblyStep [Cell.HBFinite] :
    ProjectiveRanks → CupPD → ProjectiveCup := by
  intro h pd S s ι _ i j k e hk x y hx hy hz
  obtain ⟨hi,ei,li⟩ := supported (h s) hx
  obtain ⟨hj,ej,-⟩ := supported (h s) hy
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, k = 2*d := ⟨k.toNat/2, by
    rw [Int.even_iff] at ei ej
    omega⟩

  let := Fintype.ofFinite ι
  obtain ⟨l⟩ : Nonempty (Fin (d+1) ↪ ι) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega)
  let X := rel (Fin (d+1)) (Sp ℂ)
  let t := Sp.pt (RingHom.id ℂ)
  let b := (relCart (Fin (d+1)) s.hom).ptHomeo (show s.hom.pt t = s from s.map_id)
  let f : C(X.pt t, (rel ι S).pt s) := ((relEmb S l).an s).comp b
  have bij (m : ℤ) (hm : m ≤ 2*d) : Function.Bijective (pullH ℚ f m) := by
    rw [pullH_comp]
    exact (pullH_bijective ℚ _ b.isHomeomorph m).comp ((h s).bijective l m (by
      rw [Nat.card_fin]
      omega))

  apply hy
  apply (bij j (by omega)).1
  rw [map_zero]
  apply pd.eq_zero_of_cup (RingHom.id ℂ) X _ e
  · intro z
    obtain ⟨z,rfl⟩ := (bij i (by omega)).2 z
    rw [← pullH_cupH]
    have : ℚ ∙ x = (⊤ : Submodule ℚ _) :=
      (finrank_eq_one_iff_of_nonzero x hx).mp (((h s).finrank ι i).trans (ite_eq_left ⟨hi,ei,li⟩))
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (this.ge (Submodule.mem_top (x := z)))
    rw [map_smul, LinearMap.smul_apply, hz, smul_zero, map_zero]
  · intro z
    simp [X, rdim_rel]

end OAI.NumberTheory.Transcendence.Betti
