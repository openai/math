module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Solo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}

variable {L : Type} [Fintype L]

section
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

lemma over_dvd {φ : L → Node K J} (inj : Function.Injective φ)
    {m : L → ℕ} {x : Over K (W p A)}
    (h : ∀ i, P.overMap A (P.β (φ i) ^ m i) ∣ x) :
    P.overMap A (∏ i, P.β (φ i) ^ m i) ∣ x := by
  let q := Function.extend φ m (fun _ => 0)
  let f : L ↪ Node K J := ⟨φ,inj⟩
  have e (i) : q (f i) = m i := inj.extend_apply ..
  simp_rw [map_pow] at h
  have d := (P.prod_overMap_beta_dvd (Finset.univ.map f) q x).mpr (by
    intro j mj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp mj
    rw [e]
    exact h i)
  simp_rw [Finset.prod_map,e] at d
  simp_rw [map_prod,map_pow]
  exact d
end


lemma value_stack {D : P.Pane} {w : World S p α} {E : Frame S} {c : Band}
    (j : Node K J) (φ : L → Node K J) (inj : Function.Injective φ)
    (hit : ∀ i, P.c j (φ i) = P.e j.1)
    {n : ℕ} {m : L → ℕ} (kn : n + ∑ i, m i ≤ D.k)
    (deep : P.e j.1 * D.k ≤ D.d)
    {f g : α → 𝓞 K}
    (low : ∀ i, P.overMap _ (P.β (φ i) ^ m i) ∣ wave w E c f)
    (high : P.overMap _ (P.β j ^ n) ∣ wave w E c g) :
    Value D w E c (solo (f-g)) (((P.e j.1 * n * ∑ i, m i : ℕ) : ℝ) * P.μ) := by
  let x := P.β j ^ n
  let y := ∏ i, P.β (φ i) ^ m i
  have ne (i) : j ≠ φ i := fun e =>
    (P.e_pos j.1).ne ((P.c_self j).symm.trans ((congrArg (P.c j) e).trans (hit i)))
  have eq (i) : box (P.β j) (P.β (φ i)) = box (P.β j) (P.U ^ P.e j.1) := by
    rw [P.box_beta (ne i),hit]
  have into {z} (hz : z ∈ box (P.β j) (P.U ^ P.e j.1)) : z^D.k ∈ box x y :=
    coat_prod (s := Finset.univ) (f := fun i => P.β (φ i))
      (fun i _ => (eq i).symm ▸ hz) m n D.k (kn.trans (Nat.le_succ _))

  refine solo_box (x := x) (y := y) (box_le (into ?_) ?_) ?_ ?_
  · rw [← P.box_switch (P.beta_dvd_X j)]
    exact box_right _ _
  · obtain ⟨a,e⟩ := pow_dvd_pow P.U deep
    rw [e,pow_mul]
    exact Ideal.mul_mem_right _ _ (into (box_right _ _))
  · dsimp only [x,y]
    rw [mult_prod (fun i _ => (P.beta_beta (ne i)).powers n _),
      Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [(P.beta_beta (ne i)).mult_powers,P.mult_beta_beta (ne i),hit,
      ← pow_mul, mul_assoc]
  · obtain ⟨a,ha⟩ := high
    obtain ⟨b,hb⟩ := over_dvd inj low
    refine ⟨-a,b,?_⟩
    rw [map_sub,hb,ha]
    exact (sub_eq_neg_add _ _).trans (congrArg₂ _
      (mul_neg (P.overMap _ x) a).symm rfl)
end OAI.NumberTheory.RankCircuits.WPrism
