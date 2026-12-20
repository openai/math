/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.ArrivalMass
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

lemma wick_decay : 0 < wickRatio ∧ gS.Tiny wickRatio ∧ pin.Mod wickRatio⁻¹ := by trop

section
variable {I : NSA.Obj.{0}} {G : Scale} {S : HFinset I} [G.Light S]

lemma block_threshold {f : I → G.R} (lf : Legal f) (n : ∀ i ∈ S, 0 ≤ f i)
    {t : ℝˢ} (m : G.Mod t) :
    ∃ B : HFinset I, B ⊆ S ∧ G.res (HFinset.card B) * G.res t ≤ Scale.sumOn S f ∧
      ∀ i ∈ S, i ∉ B → f i ≤ G.res t := by
  obtain ⟨g,hg⟩ := lf.approxRes_on (HMeasure.count S)
  simp only [HMeasure.supp_count] at hg
  let B := HFinset.filter (opack fun i => truthData (t ≤ g i)) S
  have mem (i) : i ∈ B ↔ i ∈ S ∧ t ≤ g i := by unfold B; standardize; simp
  have sub : B ⊆ S := fun i h => ((mem i).mp h).1
  refine ⟨B,sub,?_,?_⟩
  · rw [← Scale.sumOn_const B (G.res t)]
    refine le_trans ?_ (Scale.sumOn_le_of_subset.{0} lf sub fun i h _ => n i h)
    exact Scale.sumOn_mono.{0} _ (by legal) lf fun i h =>
      by rtrop only [m,hg i (sub h), ((mem i).mp h).2]
  · intro i h b
    have u : g i < t := lt_of_not_ge (fun a => b ((mem i).mpr ⟨h,a⟩))
    rtrop only [m,hg i h,u]
end

namespace Junction
variable {z : Archive}
variable {o : Output z} {b : Slot → HPrime → z.main.G.R}

theorem block (j : Junction o b) {H : Slot} (h : H.Good gS) :
    ∃ B : HFinset hPrimes, (HFinset.card B : ℝˢ) ≤ (wickRatio⁻¹)^5 ∧
      ∀ p, z.main.Has p → p ∉ B → b H p ≤ z.main.G.res (wickRatio ^ 4) := by
  have hs : H.Good pin := by
    trop -triggers only [h,gS_brisk,brisk_pin]
  have lb := j.legal
  have m : z.main.G.Mod (wickRatio ^ 4) := by
    trop -triggers only [wick_decay,gS_G z]
  obtain ⟨B,sub,e,out⟩ := block_threshold (S := z.main.primes) (by legal)
    (fun p hp => j.nonneg hs p hp) m
  refine ⟨B,?_,out⟩
  have : z.main.G.Light B := Scale.light_of_subset sub
  have a := z.main.G.light_mod B
  rw [← Scale.res_mul a m] at e
  have r : gS.Mod (allowance H) := by trop only [h]
  have f := (Scale.res_le_iff (a.mul m) (r.mono (gS_G z))).mp (e.trans (j.sum hs))
  trop -triggers only [r,f,wick_decay,pin_G z,gS_G z]
end Junction

open Tally

variable {z : Archive} {L T H : Slot} {p : HPrime} {k : ℕˢ}

/-- Lens agreement between a high slot and all its low arrivals at p.
Lens cut maps applied to VF flags. No standard bound on k. -/
structure Signal (o : Output z) (H : Slot) (p : HPrime) : Prop where
  delta {L T : Slot} {k : ℕˢ} (a : Arrival z L T H p k) (u : ℝˢ) :
    let lo := a.lo ((o.Y L).cut u)
    let hi := a.hi ((o.Y H).cut u)
    (lo.leak hi + hi.leak lo) / (z.main.Lens L T p).dim =ₐ[z.main.G.res gS.v] 0

variable [PlaceAPI] {o : Output z}

/-- Lens agreement as normalized flag d₁. -/
theorem Signal.nd₁ (s : Signal o H p) (d : Dawn o) (a : Arrival z L T H p k) :
    (a.lo.map (o.Y L)).nd₁ (a.hi.map (o.Y H)) =ₐ[z.main.G.res gS.v] 0 := by
  rw [Flag.nd₁_eq, a.unit_lens]
  layer u
  simp only [CutMap.cut_map]
  rcases le_or_gt u (-amplitude) with h|h
  · left
    rw [(d.boxY L).low h,(d.boxY H).low h]
    simp
  rcases le_or_gt u amplitude with k|k
  · exact Or.inr ⟨s.delta a u,by rtrop only [h,k]⟩
  left
  rw [(d.boxY L).high k,(d.boxY H).high k]
  simp

/-- For fixed high slot, agreement holds simultaneously in all low
arrivals outside a small internal exceptional set. -/
theorem Dawn.signals (d : Dawn o) (h : H.Good gS) :
    ∃ B : HFinset hPrimes, (HFinset.card B : ℝˢ) ≤ (wickRatio⁻¹)^5 ∧
      ∀ p : HPrime, 1 ≺ p.num → p ∉ B → Signal o H p := by
  obtain ⟨b,j⟩ := d.junction
  obtain ⟨B,c,r⟩ := j.block h
  refine ⟨B,c,?_⟩
  intro p hp n
  constructor
  intro L T k a u lo hi
  have f : hi.leak lo ≤ z.main.G.res (wickRatio ^ 4) :=
    (j.lowHigh a.good_low a.good_high le_rfl a.sub.le hp a.p_mod a.pair u).2.trans
      (r _ a.pair.has n)
  have e : (hi.leak lo).val / hitDim L T p =ₐ[gS.v] 0 := by
    have u : z.main.G.Mod (wickRatio ^ 4) := by trop -triggers only [wick_decay,gS_G z]
    rtrop -triggers only [Sub.leak_nonneg hi lo,f,a.volume,
      Scale.res_approx u, wick_decay, gS_G z,pin_G z]
  have m : lo.dim.val / hitDim L T p =ₐ[gS.v] hi.dim.val / hitDim L T p :=
    d.arrival_mass a u
  have e' : ((lo.leak hi + hi.leak lo).val / hitDim L T p) =ₐ[gS.v] 0 := by
    rw [show lo.leak hi = lo.dim - hi.dim + hi.leak lo from by
      rw [Sub.leak_eq,Sub.leak_eq,sup_comm]; ring]
    simp only [Scale.R.val_add, Scale.R.val_sub, add_div, sub_div]
    trop -triggers only [m,e]
  rw [a.dim_lens]
  have s := a.sized
  have v := (frac_res_at (gS_G z) (s.2.1.mono (pin_G z)) (s.2.2.mono (pin_G z)) s.1 _).symm.trans e'
  rtrop -triggers only [v,edge_v (gS_G z)]

end OAI.NumberTheory.RankCircuits.VF
