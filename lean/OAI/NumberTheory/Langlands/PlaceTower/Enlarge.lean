module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationInterval
import all OAI.NumberTheory.Langlands.PlaceTowerComp

/-! # Choosing local coordinates for the interval theorem -/

namespace OAI.NumberTheory.Langlands.PlaceTower
open Filter ArithmeticIntersections.First

-- Same induction as in PlaceTowerComp.exists_of_chain but starting
-- with a specified chart.
private theorem based (K : ℕ → GField) (h : Monotone K)
    (hc : ∀ F, ∃ n, F ≤ K n) (d₀ : Chart (K 0)) :
    ∃ T : PlaceTower, T.K 0 = K 0 ∧
      ∀ p v, T.cast (K 0) (p := p) v = (d₀ p v).val := by
  let c : ∀ n, Chart (K n) := Nat.rec d₀
    (fun n x => (exists_extend (h n.le_succ) x).choose)
  have hc' {m n} (hmn : m ≤ n) : Extends (h hmn) (c m) (c n) := by
    induction hmn with
    | refl => exact extends_self.mpr rfl
    | @step n _ ih => exact ih.trans (exists_extend (h n.le_succ) (c n)).choose_spec
  have aux (E) : ∃ d : Chart E, ∀ n (e : K n = E), Extends e.le (c n) d := by
    by_cases him : E ∈ Set.range K
    · obtain ⟨m,rfl⟩ := him
      refine ⟨c m, fun n e => ?_⟩
      rcases le_total n m with g | g
      · exact hc' g
      · exact Extends.symm (hc' g)
    · exact ⟨(chart_nonempty E).some, fun n e => (him ⟨_,e⟩).elim⟩
  choose d hd using aux
  have deq (n) : c n = d (K n) := extends_self.mp (hd _ n rfl)
  have hd₀ : d₀ = d (K 0) := deq 0
  rw [hd₀]
  simp only [deq] at hc'
  refine ⟨⟨K, h, hc, ?_, fun E _ v => (d E _ v).val, fun E _ v => (d E _ v).property,
    fun hmn _ _ g => hc' hmn g⟩, rfl, fun _ _ => rfl⟩
  intro x
  obtain ⟨E,y,rfl⟩ := GField.exists_emb x
  obtain ⟨n,hn⟩ := hc E
  exact ⟨n, _, GField.emb_incl hn y⟩

private lemma enlarge_chart (F : GField) (d : Chart F) :
    ∃ T : PlaceTower, T.K 0 = F ∧ ∀ p v, T.cast F (p := p) v = (d p v).val := by
  obtain ⟨t⟩ := (inferInstance : Nonempty PlaceTower)
  obtain ⟨n,hn⟩ := t.cofinal F
  let K : ℕ → GField := fun j => j.casesOn F fun k => t.K (n+k)
  refine based K ?_ ?_ d
  · apply monotone_nat_of_le_succ
    rintro (_|j)
    · exact hn
    · exact t.mono (Nat.le_succ (n+j))
  · intro E
    obtain ⟨m,h⟩ := t.cofinal E
    exact ⟨m+1,h.trans (t.mono (Nat.le_add_left ..))⟩

public theorem exists_starting (F : GField) : ∃ T : PlaceTower, T.K 0 = F :=
  let ⟨T,h,_⟩ := enlarge_chart F (chart_nonempty F).some
  ⟨T,h⟩

public theorem enlarge (F : GField) (ι : Views F) (h : ι.OK) :
    ∃ T : PlaceTower, T.K 0 = F ∧ ∀ (p : Nat.Primes) (v : AbovePrime F p) x,
      algebraMap (QpBar p) (Cp p) (T.cast F v x) = ι p v x := by
  have ex (p : Nat.Primes) (v) :
      ∃ f : F →ₐ[ℚ] QpBar p, ∀ x,
        algebraMap (QpBar p) (Cp p) (f x) = ι p v x := by
    let f : F →ₐ[ℚ] QpBar p := IsAlgClosed.lift
    let := ((algebraMap (QpBar p) (Cp p)).comp f.toRingHom).toAlgebra
    let e := Normal.algHomEquivAut ℚ (Cp p) F
    let g := (ι p v).toRatAlgHom
    exact ⟨f.comp (e g).toAlgHom,DFunLike.congr_fun (e.symm_apply_apply g)⟩
  choose f hf using ex
  have hc p v x : ‖f p v x‖ = v.val.toPlace.abv x := by
    rw [← h p v, ← hf, norm_algebraMap, norm_one, mul_one]
  obtain ⟨T,t₀,e⟩ := enlarge_chart F (fun p v => ⟨f p v,hc p v⟩)
  exact ⟨T,t₀,fun p v x => by rw [e]; exact hf p v x⟩

end OAI.NumberTheory.Langlands.PlaceTower
