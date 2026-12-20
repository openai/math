module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.SeedRig

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

variable [Laws P] {t s : Wing} {D ε v : ℝ} {ι : K →+* F} [Fintype N]
variable {z f : Batch.On P K (N × Fin t.L)} {x : Batch.On P K N}

variable [Spectrum.WAPI] [IsGalois ℚ K] [Harvest P]

theorem Wing.discount {x : Batch P K} {w w' d : ℝ} (f : t.Fly ι w' x)
    (p : w ≤ w') (tax : w' - w ≤ t.L * d)
    (big : 4 * HR.rad K ≤ exp w) :
    ∃ h ∈ t.lot P ι w, h.x ≤ t.cost x ∧ h.d ≤ t.deficit w x + d + 4 := by
  obtain ⟨y,r,c,e⟩ := f.descend p big
  refine ⟨_,⟨y,r,rfl⟩,c,e.trans ?_⟩
  have b : (4 * HR.rad K / exp w + 3 * exp (w-w')) / t.L ≤ 4 := by
    have i : 4 * HR.rad K / exp w ≤ 1 := by lcash only [big]
    lcash only [i,p]
  have h : t.fuel K w' - t.fuel K w ≤ d := by rw [fuel_sub]; lcash only [tax]
  unfold deficit
  cash only [b,h]

namespace Gap

omit [Spectrum.WAPI] [IsGalois ℚ K] in
theorem fuel : t.fuel K (t.L*v) ≤ s.low.fuel K v + rdLog K + 1 := by
  have h := (t.fuel_bounds (K := K) (t.L*v)).2
  rw [mul_div_cancel_left₀ _ (by lcash only)] at h
  have l := (s.low.fuel_bounds (K := K) v).1
  rw [show s.low.L = 1 from rfl,Nat.cast_one,div_one] at l
  cash only [h,l]

variable {lag fee : ℝ}
variable (g : Gap t s ε) (gate : Encoder.SeedGate P ι D) (d : 1 ≤ D)
    (budget : delay t D ε + rdLog K + 20 ≤ lag) (cap : 12*ε ≤ fee)
    (big : 4 * HR.rad K ≤ exp v)
include g gate d budget cap big

theorem match_lanes [Nonempty N]
    (fx : t.Fly ι (t.L*v) x.batch) (fz : s.low.Fly ι v z.batch) :
    ∃ h ∈ t.lot P ι (t.L*v), ∃ l ∈ s.low.lot P ι v, ∃ Δ,
      LP.Exchange lag fee (t.pair (t.L*v) x.batch) (s.low.pair v z.batch) h l Δ := by
  have pos : 0 ≤ v := by lcash only [big]
  obtain ⟨f,cf,full,hf⟩ := full_cube P (N × Fin t.L) big
  obtain ⟨a⟩ := g.seed gate pos fz cf
  have inc := a.income g fz.cubic cf big full
  change _ ≤ t.eu K N * a.rig.y.H a.rig.Y + _ at inc
  obtain ⟨j⟩ := Swap.make x.desk x.inj a.rig
  obtain ⟨l,lo,lx,ld⟩ := a.recover g fz hf j default
  have nn := g.delay_nonneg d
  let u := t.L*v + t.L * delay t D ε
  have m : t.L*v ≤ u := by cash only [nn]
  have fits : exp (t.L*v) + exp u ≤ exp (u+1) := by
    refine (add_le_add (exp_le_exp.mpr m) le_rfl).trans ?_
    lcash -zeta only [2 * exp u]
  obtain ⟨y,fy,ey,c⟩ := Wing.step fx j (a.bid g hf) a.tag a.cube fits g.pos
  rw [Fintype.sum_unique,zero_mul] at c
  have le : t.L*v ≤ u+1 := by cash only [m]
  have tax : u+1 - t.L*v ≤ t.L * (delay t D ε + 1) := by cash only
  obtain ⟨h,hi,hx,hd⟩ := Wing.discount fy le tax
    (big.trans (exp_le_exp.mpr (by lcash only [pos])))
  have p := t.gain_nonneg x a.rig
  unfold Wing.deficit at hd
  refine ⟨h,hi,l,lo,_,p,?_,?_,?_,?_⟩ <;> dsimp only [Wing.pair]
  · cash only [hx,lx,c,p,g.pos,g.rate,cap]
  · unfold Wing.deficit
    have b : t.fuel K (t.L*v) ≤ s.low.fuel K v + rdLog K + 1 := fuel
    cash only [b,hd,ey,budget,inc,t.gain_lower x a.rig]
  · unfold Wing.deficit
    cash only [hd,ey,budget]
  · cash only [ld,g.small,budget,nn]

theorem exchange (w : ℝ) (hw : w = t.L*v)
    (h) (hy : h ∈ t.lot P ι w)
    (l) (ly : l ∈ s.low.lot P ι v) :
    ∃ h' ∈ t.lot P ι w, ∃ l' ∈ s.low.lot P ι v, ∃ Δ,
      LP.Exchange lag fee h l h' l' Δ := by
  subst w
  obtain ⟨x,fx,rfl⟩ := hy
  obtain ⟨z,fz,rfl⟩ := ly
  have cx := x.copy_spread (Equiv.prodComm z.I x.I)
  have cz := z.copy_spread (Equiv.prodAssoc z.I x.I (Fin t.L))
  obtain ⟨h,hi,l,lo,Δ,p,c,cp,sh,sl⟩ :=
    g.match_lanes gate d budget cap big (fx.copy cx) (fz.copy cz)
  refine ⟨h,hi,l,lo,Δ,p,?_,?_,?_,?_⟩
  · exact c.trans (add_le_add (add_le_add (t.copy cx).2.2 (s.low.copy cz).2.2) le_rfl)
  · simpa only [Wing.pair,Wing.deficit,(s.low.copy cz).1] using cp
  · simpa only [Wing.pair,Wing.deficit,(t.copy cx).1] using sh
  · simpa only [Wing.pair,Wing.deficit,(s.low.copy cz).1] using sl

end Gap

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
