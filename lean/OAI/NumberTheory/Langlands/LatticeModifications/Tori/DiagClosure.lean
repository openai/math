module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Approx
import OAI.NumberTheory.Langlands.LatticeModifications.ToriString
import OAI.NumberTheory.Langlands.Witt.Frame.FrameLang

/-! # Diagonal endpoint existence and uniqueness from gauge Lang -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori
open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p] {n : ℕ} {E : Type}

private theorem dg_one {R : Type} [CommRing R] (g : Gauge 1 E R) : ∃ v, dg v = g := by
  let v (e : E) : Rˣ :=
    ⟨(g e).val 0 0, (g e).inv 0 0, by
      simpa [Matrix.mul_apply] using Matrix.ext_iff.mpr (g e).val_inv 0 0, by
      simpa [Matrix.mul_apply] using Matrix.ext_iff.mpr (g e).inv_val 0 0⟩
  refine ⟨fun e _ => v e, ?_⟩
  ext e i j
  obtain rfl : i = 0 := Subsingleton.elim ..
  obtain rfl : j = 0 := Subsingleton.elim ..
  simp [dg_apply,v]

variable [Finite E] (θ : Equiv.Perm E)

private lemma langOne (b : DVec 1 E (Frame p K)ˣ) (y)
    (h : vfrob θ FF₀ y * vmap red b = y) :
    ∃ x, vfrob θ FF x * b = x ∧ vmap red x = y := by
  obtain ⟨g,hg,e⟩ := Frame.lang_exists θ (dg b) (dg y) (by
    rw [vfrob_dg,map_dg,← map_mul]
    exact congrArg dg h.symm)
  obtain ⟨x,rfl⟩ := dg_one g
  rw [vfrob_dg,← map_mul] at hg
  rw [map_dg] at e
  exact ⟨x,dg_injective hg.symm,dg_injective e⟩

private lemma lang (b : DVec n E (Frame p K)ˣ) (y)
    (h : vfrob θ FF₀ y * vmap red b = y) :
    ∃ x, vfrob θ FF x * b = x ∧ vmap red x = y := by
  choose X hX e using fun i => langOne θ (fun e _ => b e i) (fun e _ => y e i)
    (funext fun e => funext fun _ => congrFun (congrFun h e) i)
  exact ⟨fun e i => X i e 0, funext fun e => funext fun i => congrFun (congrFun (hX i) e) 0,
    funext fun e' => funext fun i => congrFun (congrFun (e i) e') 0⟩

public theorem diagLaw : DiagLaw := by
  constructor
  intro p hp K _ _ _ _ n E Leg _ _ θ c z D
  constructor
  · intro hz h
    obtain ⟨x,hx,e⟩ := lang θ (∏ i, factors c z i) (powv (Laurent.pu p (resField K)) (-D)) (by
      rw [map_prod]
      change _ * (∏ i, (vmap red ∘ factors c z) i) = _
      rw [hz.factors]
      exact closed_red θ FF₀ c _ FF₀_pu D h)
    exact ⟨x,hx,e⟩
  · intro x y hx hy
    apply dg_injective
    refine Frame.lang_unique θ (b := dg (∏ i, factors c z i)) ?_ ?_ ?_
    · rw [vfrob_dg,← map_mul]; exact congrArg dg hx.closed.symm
    · rw [vfrob_dg,← map_mul]; exact congrArg dg hy.closed.symm
    · rw [map_dg,map_dg]; exact congrArg dg (hx.image.trans hy.image.symm)

public theorem diagApprox : DiagApprox := by
  constructor
  intro p hp K _ _ _ _ n E Leg _ _ θ c z z' D x x' s hx hx' e
  apply dg_injective
  rw [← map_dg,← map_dg]
  refine Frame.lang_unique_mod θ (b := dg (∏ i, factors c z i)) (c := dg (∏ i, factors c z' i)) ?_ ?_ ?_ ?_
  · rw [vfrob_dg,← map_mul]; exact congrArg dg hx.closed.symm
  · rw [vfrob_dg,← map_mul]; exact congrArg dg hx'.closed.symm
  · rw [map_dg,map_dg]; exact congrArg dg (hx.image.trans hx'.image.symm)
  · rw [map_dg,map_dg]
    apply congrArg
    change vmap (trim s) _ = vmap (trim s) _
    simp [factors,vmap_powv,e]

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
