module

public import OAI.NumberTheory.ShaAV.Polar.Bertini
public import OAI.NumberTheory.ShaAV.Smooth.Arc
import OAI.NumberTheory.ShaAV.Polar.Growth
import OAI.NumberTheory.ShaAV.Polar.Avoid
import OAI.NumberTheory.ShaAV.Polar.Eliminate
import OAI.NumberTheory.ShaAV.Polar.Jacobian
import OAI.NumberTheory.ShaAV.Smooth.DPol
import OAI.NumberTheory.ShaAV.AV.Equations
import OAI.NumberTheory.ShaAV.PV.Forms
import OAI.NumberTheory.ShaAV.AG.CI.BaseFree
import OAI.NumberTheory.ShaAV.AG.CI.Transverse


namespace SAV.Polar

open MvPolynomial

lemma equations_nonempty (X : PV) : Nonempty (Equations X) := by
  choose d hd using fun p : X.equations => PV.equations_homogeneous p.property
  exact ⟨{
    ι := X.equations
    f := Subtype.val
    degree := d
    hom := hd
    van := fun p => PV.equations_eval p.property
    test := fun x j v => by
      rw [X.mem_tangent_of_generators X.span_equations
        (fun _ hp => PV.equations_homogeneous hp)]
      simp
  }⟩

/-- One exponent per variety. -/
lemma certificate [SmoothKit] (X : AV) :
    ∃ C : ℕ, ∀ {d : ℕ} {T : Type} [Fintype T] (F : Family X (Fin X.g) T d),
      ∃ p : MvPolynomial (Fin X.g × T) ℂ, p ≠ 0 ∧ p.totalDegree ≤ (d + 2) ^ C ∧
        ∀ a, eval a p ≠ 0 → F.Good a := by
  obtain ⟨E⟩ := equations_nonempty X
  obtain ⟨B, hB⟩ := (Set.finite_range E.degree).bddAbove
  obtain ⟨c, hc, span⟩ := X.exists_baseFree
  let n := Fintype.card X.ι
  let D := fun d => d + 1 + n * (B + d)
  have hD : Growth D :=
    .add (.add .id (.const 1)) (.mul (.const n) (.add (.const B) .id))
  have hg : Growth (fun d => (c * D d + 1) ^ n * (n + 1)) :=
    .mul (.pow (.add (.mul (.const c) hD) (.const 1)) n) (.const _)
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, ?_⟩
  intro d T _ F
  obtain ⟨a, ha⟩ := F.exists_good E fun x => by
    rw [Fintype.card_fin]
    exact X.finrank_tangent (by simp)
  have hpos : 0 < D d := by unfold D; omega
  obtain ⟨p, hp, hd, hp'⟩ := eliminate (D := D d) X F.GoodAt
    (fun _ _ h => F.detect E B (fun e => hB ⟨e, rfl⟩) h) a ha
    (c * D d) (Nat.le_mul_of_pos_left _ hc)
    (fun _ => span hpos le_rfl)
  exact ⟨p, fun h => hp (by rw [h, map_zero]), hd.trans (hC d), hp'⟩

public instance instBertiniTheory [SmoothKit] : BertiniTheory where
  bertini X := by
    obtain ⟨C, hC⟩ := certificate X
    refine ⟨C, ?_⟩
    intro d T _ f u hf hu hfree v hv s hs hsep hsize
    choose P hP heP using fun j => X.mem_forms.mp (hf j)
    choose Q hQ heQ using fun i => X.mem_forms.mp (hu i)
    let F : Family X (Fin X.g) T d := {
      u := Q
      f := P
      hu := hQ
      hf := hP
      free := fun x => by
        simp only [← X.ev_apply, heQ]
        exact hfree x
    }
    obtain ⟨p, hp, hd, hp'⟩ := hC F
    obtain ⟨a, ha, ha'⟩ := avoid v hv s hs hsep p hp (hd.trans_lt hsize)
    refine ⟨Function.curry a, fun j i => ha (j, i), fun b hb x hx => ?_⟩
    let c := Function.uncurry b
    have hgood := hp' c (ha' c (fun t => hb t.1 t.2))
    have he (j) : X.ev (F.P c j) = f j + ∑ i, b j i • u i := by
      simp [Family.P, F, c, heP, heQ]
    obtain ⟨k, hk, hk'⟩ := hgood x (fun j => by rw [← X.ev_apply, he]; exact hx j)
    exact (X.transverseAt_iff_chart (F.hom c) he hx hk).mpr hk'

end SAV.Polar
