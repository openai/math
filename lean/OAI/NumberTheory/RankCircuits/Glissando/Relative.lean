/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Glissando.Invoice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Glissando


open NSA Growth Square HX HX.Obj Igneous VF Pas Tally
set_option synthInstance.maxSize 4096

section
variable {G : Scale}

private theorem maxOn {I : Obj.{0}} {S : HFinset I} [G.Light S] {w : I → G.R}
    (lw : Legal w) (pos : 0 < Scale.sumOn S w)
    (h : I → G.R) (lh : Legal h) :
    ∃ p ∈ S, ∀ q ∈ S, h q ≤ h p := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i ∈ S := by
    by_contra hn
    apply not_le.mpr pos
    focus_sum +ae
    exact fun i hi => (hn ⟨i,hi⟩).elim

  have : Nonempty (ISub (HFinset.pred S)) := by standardize with hi;exact ⟨⟨i,hi⟩⟩
  have := Scale.Small.testable G (ISub (HFinset.pred S))
  obtain ⟨p,hp⟩ := Legal.exists_max (f := fun q : ISub (HFinset.pred S) => h (ival q)) (by legal)
  refine ⟨ival p, by standardize;exact p.property, fun q hq => ?_⟩
  obtain ⟨r,rfl⟩ : ∃ r : ISub (HFinset.pred S), q = ival r := by
    standardize with hq;exact ⟨⟨q,hq⟩,rfl⟩
  exact hp r

private theorem ratio {P q α β μ ν t : G.R}
    (nu : 0 < ν) (high : 1 < P * ν)
    (neglig : q ≺ P)
    (a : α * μ / ν =ₐ[2] 1) (b : β * μ / ν =ₐ[2] 1) (tot : t =ₐ[2] P * ν) :
    (P * β - q * α) * μ / t =ₐ[2] 1 := by
  have tp : t ≠ 0 := by trop -triggers
  have pp : P ≠ 0 := by trop -triggers
  have k : P*ν/t =ₐ[2] 1 := by
    rw [div_eq_mul_inv]
    exact (tot.symm.mul_right (by trop -triggers)).trans (by rw [mul_inv_cancel₀ tp]; trop only)
  rw [show (P * β - q * α) * μ / t = (β * μ / ν - (q/P) * (α * μ / ν)) * (P*ν/t) by
    field_simp]
  have d : β * μ / ν - (q/P) * (α * μ / ν) =ₐ[2] 1 := by trop -triggers
  refine (d.mul_right (by trop -triggers only [k])).trans ?_
  rwa [one_mul]


private theorem settle
    {I : Obj.{0}} {S : HFinset I} [G.Light S]
    {w h k : I → G.R}
    {P q α β μ ν x y d γ : G.R}
    (lw : Legal w) (wn : ∀ p, 0 ≤ w p) (lh : Legal h) (lk : Legal k)
    (high : 0 < ν ∧ 1 < P * ν ∧ d ≺ P * ν ∧ q ≺ P)
    (a : α * μ / ν =ₐ[2] 1) (b : β * μ / ν =ₐ[2] 1)
    (tot : Scale.sumOn S w =ₐ[γ] P * ν)
    (l : (P * β - q * α) * (μ * x) ≤ₐ[γ] Scale.sumOn S (fun p => w p * h p) + d)
    (r : (P * β - q * α) * (μ * y) ≤ₐ[γ] Scale.sumOn S (fun p => w p * k p) + d) :
    ∃ p ∈ S, ∃ u : G.R, u =ₐ[2] 1 ∧ u * (x+y) ≤ₐ[2] h p + k p := by
  let t := Scale.sumOn S w
  have vol : t =ₐ[2] P * ν := by dsimp [t]; trop -triggers only [tot]
  have tp : 0 < t := by trop -triggers only [high,vol]
  obtain ⟨p,hp,max⟩ := maxOn lw tp (fun p => h p + k p) (by legal)
  refine ⟨p,hp,_,ratio high.1 high.2.1 high.2.2.2 a b vol,?_⟩
  have cap : Scale.sumOn S (fun p => w p * h p) + Scale.sumOn S (fun p => w p * k p) ≤
      t * (h p + k p) := by
    unfold t
    focus_sum +ae
    intro j hj
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (max j hj) (wn j)
  have both : (P * β - q * α) * μ * (x + y) ≤ₐ[2] t * (h p + k p) + (d+d) := by
    rw [mul_assoc,mul_add μ,mul_add]
    trop -triggers only [l,r,cap]
  rw [div_eq_mul_inv,mul_right_comm _ t⁻¹]
  refine (both.mul_right_nonneg (by positivity) (by trop -triggers only [vol,high])).trans ?_
  rw [add_mul,mul_right_comm t,mul_inv_cancel₀ tp.ne',one_mul]
  trop -triggers only [vol,high]
end

theorem relative
    [PlaceAPI] [SQ.Passage]
    (z : Archive) : Relative z := by
  intro s hs thin r hr a b S pool
  let := pool.light z
  obtain ⟨e,room,hf⟩ := backup z r hr hs
  exact settle (by legal) (fun _ => HX.Obj.dim_nonneg _)
    (h := fun p => a.hot p ^ 2) (by legal) (k := fun p => b.hot p ^ 2) (by legal)
    (negligible hs hr pool hf)
    (squeeze z hs thin le_rfl s.lt.le)
    (squeeze z hs thin s.lt.le le_rfl)
    (hotvol hs hr pool)
    (invoice hs hr pool room hf a)
    (invoice hs hr pool room hf b)

end OAI.NumberTheory.RankCircuits.Glissando
