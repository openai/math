/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Solo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp
open ScaleSeq

variable {E : EC.Env}

@[internal] def rung (E : EC.Env) (i : ℕˢ) : Rung E :=
  ★[d := depthN E](⟨min i d, by omega⟩)

theorem rung_val {i} (h : i ≤ depthN E) : hval (rung E i) = i := by
  standardize with h; exact min_eq_left h

/-- Back propagation by expansion of errors. -/
theorem swell_small {f : ℕˢ → ℝˢ} (lf : Legal f) {d : ℕˢ} (hd : d ≤ depthN E) (p : ℝˢ) (hp : 2 ≤ p)
    (endpt : f d =ₐ[gS.v] 0)
    (step : ∀ i < d, f (i+1) =ₐ[gS.v] p * f i) :
    ∀ i ≤ d, f i =ₐ[gS.v] 0 := by
  obtain ⟨k,hk,max⟩ : ∃ k ≤ d, ∀ i ≤ d, |f i| ≤ |f k| := by
    have mx (v : Rung E → ℝˢ) (l : Legal v) : ∃ j, ∀ i, v i ≤ v j := by
      obtain ⟨v,rfl⟩ := l.internal
      standardize
      simpa using Finset.univ.exists_max_image v Finset.univ_nonempty
    obtain ⟨j,hj⟩ := mx (fun j => |f (min (hval j) d)|) (by legal)
    exact ⟨min (hval j) d,min_le_right _ _,fun i hi => by
      simpa only [rung_val (hi.trans hd),min_eq_left hi] using hj (rung E i)⟩
  have : f k =ₐ[gS.v] 0 := by
    rcases hk.eq_or_lt with rfl|h
    · exact endpt
    xtrop +cash only [hp,step k h,max (k+1) (by standardize with h; omega)]
  exact fun i hi => by trop only [this,max i hi]

end Harp

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq
variable {z} [z.PitchEngine] {X : z.Z.Pt} {s : Rod z.E} {q t : ℝˢ} {d : ℕˢ}

/-- Given resonance at solo anchors on a prefix, duet costs cohere. -/
theorem solo_swell (hd : d ≤ depthN z.E)
    (r : ∀ i ≤ d, z.Resonates gS (solo (up s i) t) X)
    {u} (h : z.duet (up s d) t X =ₐ[gS.v] octaveRate z.E q d * u) :
    ∀ i ≤ d, z.duet (up s i) t X =ₐ[gS.v] octaveRate z.E q i * u := by
  obtain ⟨a',e'⟩ := (show Legal (fun i : Rung z.E => z.duet (up s (hval i)) t X) by legal).approxRes
  let a (i) := a' (rung z.E i)
  have : Legal a := by unfold a; legal
  have e (i) (hi : i ≤ d) : a i =ₐ[topS.v] (z.duet (up s i) t X).val := by
    have h' := e' (rung z.E i); rw [rung_val (hi.trans hd)] at h'; exact h'
  have f := (r d le_rfl).soloFine
  have h2 : 2 ≤ primeBase z.E ^ 2 := by xtrop +cash
  have step (i) (hi : i < d) :
      (a (i+1) - octaveRate z.E q (i+1) * u) =ₐ[gS.v]
        primeBase z.E ^ 2 * (a i - octaveRate z.E q i * u) := by
    have c := (r i hi.le).repriseSolo (octave z.E 1) f (by rw [octave_unit]; trop)
    rw [smul_up,octave_unit,mul_div_cancel_right₀ _ (by trop)] at c
    rw [mul_sub,rate_up,octave_unit,
      show octaveRate z.E q i * _ * u = primeBase z.E ^ 2 * (octaveRate z.E q i * u) by ring]
    xrtrop only [c,e (i+1) (by standardize with hi; omega),e i hi.le]
  intro i hi
  have p := swell_small (f:= fun j => a j - octaveRate z.E q j * u) (by legal) hd _ h2
    (by rtrop only [h,e d le_rfl]) step i hi
  rtrop only [p,e i hi]

/-- Calibrate by a prefix reaching the requisite rate scale.
We can predict costs at new rates (not too much finer) for octaves
whose octave rate isn't too large in these new price units. -/
theorem solo_calibrate (hd : d ≤ depthN z.E) (hq : 0 < q)
    (r : ∀ i ≤ d, z.Resonates gS (solo (up s i) t) X)
    (reach : t ≼ₐ[gS.v] octaveRate z.E q d) :
    ∃ u : ℝˢ, ∀ t', Fine z.E gS t' → t ≼ₐ[gS.v] t' →
      ∀ i, octaveRate z.E q i ≼ₐ[gS.v] t' →
      z.duet (up s i) t' X =ₐ[gS.v] (octaveRate z.E q i / t') * u := by
  obtain ⟨v,h⟩ : ∃ v : ℝˢ, (z.duet (up s d) t X).val = octaveRate z.E q d * v :=
    ⟨_,(mul_div_cancel₀ _ (show octaveRate z.E q d ≠ 0 by trop)).symm⟩
  refine ⟨t*v,?_⟩
  intro t' f p i price
  obtain ⟨j,k,rfl,hj,cases⟩ : ∃ j k, i = j+k ∧ j ≤ d ∧ (j=d ∨ k=0) := by
    standardize; exact ⟨min i d,i-d,by omega⟩
  rw [rate_up] at price ⊢
  have m : gS.Mod ((octave z.E k : ℝˢ)^2 * t / t') := by
    rcases cases with rfl|rfl
    · trop
    · rw [octave_cast,show primeBase z.E ^ (0:ℕˢ) = 1 by standardize; simp]; trop
  have e := solo_swell (q:=q) hd r (u:=v) (by rtrop only [h]) j hj
  rw [← smul_up]
  refine ((r j hj).repriseSolo _ f m).trans ((e.mul_left m).trans ?_)
  ring_nf; trop

end Archive
end OAI.NumberTheory.RankCircuits
