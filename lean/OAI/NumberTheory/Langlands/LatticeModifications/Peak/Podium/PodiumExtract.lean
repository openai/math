module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumPicture
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.ApertureDivide
import OAI.NumberTheory.Langlands.FareUtil

/-!
# Interpolating fixed-evaluation measurements

Given a readout of podium apex fees at every fixed evaluation,
any sequence of polynomials sampled compatibly with the bounds
has an evaluation limit divisible by the aperture power.

`Interpolation` isolates just the polynomial-grid limit step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
open DG Lab _root_.Filter Topology

def Interpolation : Prop :=
  ∀ {I : Type} {l : Filter I} [l.NeBot] {P : I → Bivar} {D : ℕ},
    (∀ i, (P i).totalDegree ≤ D) → ∀ ζ : ℂ,
    (∀ a b : ℚ, 0 < a → ∃ L, Tendsto (fun i => ev (P i) a (b-ζ)) l (𝓝 L)) →
    ∃ p : Bivar, p.totalDegree ≤ D ∧ ∀ x y,
      Tendsto (fun i => ev (P i) x y) l (𝓝 (ev p x y))

variable {V : Podium} {K : Key} {inp : ℂ → Fare} {vol η : ℝ}
  {I : Type} {l : Filter I} {w : I → V.C.Obj} {X : Diag seq V.C}

/-- On the unit aperture strip we have uniform bounds for scaled
masses when reading along a line with the right slope. -/
lemma Reads.mass {q : V.Slot} {x : q.D.Obj}
    (h : Reads l K vol inp w q x) (ha : q.a ≤ 1) :
    (q.price Complex.I).mass x ≤
      (q.a:ℝ)^K.d * (1 + K.bound 1 * (q.a:ℝ)^K.γ) *
        (vol • inp (K.source q.a q.b Complex.I)).m := by
  simpa only [Complex.I_im, div_one, Price.fare_m] using
    (h.width Complex.I (by simp)).mass 1 (by rw [Complex.I_im, div_one]; exact_mod_cast ha)

private lemma uniform (ok : K.OK) (inp : ℂ → Fare) (vol : ℝ) :
    ∃ F : ℂ → ℝ, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z,
      a^K.d * (1 + K.bound 1 * a^K.γ) * (vol • inp z).m ≤ a^K.d * F z := by
  refine ⟨fun z => (1 + K.bound 1) * |(vol • inp z).m|, fun a ha ha' z => ?_⟩
  rw [← mul_assoc]
  have b := zero_le_one.trans (ok.one_le 1)
  exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_of_le_one_right b (Real.rpow_le_one ha.le ha' ok.pos.le)) _)
    (by positivity)) (le_abs_self _) (by positivity) (abs_nonneg _)

/-- Description of extracted normalized polynomial. -/
structure Echo (l : Filter I) (K : Key) (vol : ℝ) (P : I → Bivar) (Q : Bivar) : Prop where
  degree : Q.totalDegree ≤ K.D
  eval (a : ℚ) (b : ℂ) : Tendsto (fun i => ev (P i) a b) l
    (𝓝 ((vol * (a:ℝ)^K.d) • ev Q a b))

/-- Extraction from samples. The sample limit is required to be bounded
by a multiple of the slot mass on an aperture-one strip. We allow this
multiple to depend on an available bill cap; `Open` will supply a uniform
one on the slots needed to interpolate. -/
theorem Readout.extract [l.NeBot]
    (read : Readout l K vol inp w X) (v : V.Valid K η) (o : V.Open K)
    (hv : 0 < vol) (inter : Interpolation)
    {P : I → Bivar} (deg : ∀ i, (P i).totalDegree ≤ K.D)
    (s : Side) (ζ : ℂ)
    (sample : ∀ c : ℝ, ∃ k : ℝ, 0 ≤ k ∧ ∀ q : V.Slot, q.side = s → q.Sound K →
      (q.price Complex.I).Capped q.bill c →
      ∀ x, Reads l K vol inp w q x → ∃ L,
        Tendsto (fun i => ev (P i) q.a (q.b-ζ)) l (𝓝 L) ∧
        ‖L‖ ≤ k * (q.price Complex.I).mass x) :
    ∃ Q, Echo l K vol P Q := by
  obtain ⟨c,slots⟩ := o s
  obtain ⟨k,hk,sample⟩ := sample c
  obtain ⟨F,u⟩ := uniform v.ok inp vol
  have atPoint (a b : ℚ) (ha : 0 < a) :
      ∃ L, Tendsto (fun i => ev (P i) a (b-ζ)) l (𝓝 L) ∧
        (a ≤ 1 → ‖L‖ ≤ k * ((a:ℝ)^K.d * F (K.source a b Complex.I))) := by
    obtain ⟨q,e,rfl,rfl,sq,cap⟩ := slots a b ha
    obtain ⟨Y,_,_,h⟩ := read q sq
    obtain ⟨L,t,m⟩ := sample q e sq cap _ h
    exact ⟨L,t,fun ha' => m.trans (mul_le_mul_of_nonneg_left ((h.mass ha').trans
      (u _ (by exact_mod_cast ha) (by exact_mod_cast ha') _)) hk)⟩
  obtain ⟨p,d,t⟩ := inter deg ζ fun a b ha => (atPoint a b ha).imp fun _ => And.left
  obtain ⟨r,hr⟩ := v.rat
  have slow : Slow p K.d r ζ := by
    intro b
    refine ⟨k * F (Complex.I - b), fun a ha ha' => ?_⟩
    obtain ⟨L,tL,m⟩ := atPoint a (b+r*a) ha
    have e : Complex.I - b = K.source a ↑(b+r*a) Complex.I := by
      simp only [Key.source, ← hr]; push_cast; ring
    rw [e,mul_left_comm _ k,tendsto_nhds_unique (t _ _) tL]
    exact m ha'
  obtain ⟨Q,d',e⟩ := slow.normalize hv
  exact ⟨Q,d'.trans d,fun a b => by rw [← e]; apply t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
