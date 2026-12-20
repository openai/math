module
public import OAI.NumberTheory.RankCircuits.LT.Base.Approx
public import OAI.NumberTheory.RankCircuits.LT.Holo.Ade
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Ade

noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

public lemma holoMean_spec (K : Type) [Field K] [NumberField K] :
    (holoMean K).Holo HoloPeriodic :=
  holoMean_of_compact (Ade.cocompact K)

public lemma holoMean_const (K : Type) [Field K] [NumberField K] (c : ℂ) :
    holoMean K (fun _ => c) = c := by
  simpa only [(holoMean_spec K).mass, mul_one] using
    (holoMean K).eval_left c (continuous_const (y := 1))

variable {f g : Ade K → ℂ}

public lemma holoMean_shift (hf : Continuous f) (pf : HoloPeriodic f) (x) :
    holoMean K (fun y => f (x+y)) = holoMean K f :=
  (holoMean_spec K).shift hf pf x

public lemma holoMean_unique (hf : Continuous f) (pf : HoloPeriodic f)
    {A : Amp (Ade K)} (mass : ∀ c, A (fun _ => c) = c)
    (shift : ∀ y, A (fun x => f (y+x)) = A f) :
    A f = holoMean K f := by
  have r (x) : holoMean K (fun y => f (y+x)) = holoMean K f :=
    by simpa only [add_comm x] using holoMean_shift hf pf x
  simpa only [shift, r, mass, holoMean_const] using
    (holoMean K).swap A (F := fun y x => f (y+x)) (by fun_prop)

public lemma holoMean_transport (hf : Continuous f) (pf : HoloPeriodic f)
    (p : Ade L → Ade K) (add : ∀ x y, p (x+y)=p x+p y)
    (hp : Continuous p)
    (pp : ∀ a : L, ∃ b : K, p (Ade.diag a) = Ade.diag b)
    (onto : Function.Surjective p) :
    holoMean L (fun y => f (p y)) = holoMean K f := by
  rw [← push_apply (p := p) _ hp hf]
  refine holoMean_unique hf pf (fun c => ?_) ?_
  · rw [push_apply _ hp continuous_const, holoMean_const]
  intro y
  obtain ⟨x, rfl⟩ := onto y
  rw [push_apply _ hp hf, push_apply _ hp (by fun_prop)]
  simp only [← add]
  refine holoMean_shift (f := f ∘ p) (by fun_prop) ?_ _
  intro a x
  obtain ⟨b, h⟩ := pp a
  change f _ = f _
  rw [add, h, pf]

public lemma holoMean_scale (hf : Continuous f) (pf : HoloPeriodic f)
    {a : K} (ha : a ≠ 0) :
    holoMean K (fun y => f (Ade.diag a * y)) = holoMean K f := by
  refine holoMean_transport hf pf (Ade.diag a * ·) (mul_add _) (by fun_prop)
    (fun b => ⟨a*b, (map_mul ..).symm⟩) ?_
  intro x; exact ⟨Ade.diag a⁻¹ * x, by dsimp only; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]⟩

public lemma holoMean_map (hf : Continuous f) (pf : HoloPeriodic f)
    (e : L ≃+* K) :
    holoMean L (fun y => f (Ade.map e.toRingHom y)) = holoMean K f := by
  refine holoMean_transport hf pf (Ade.map _) (map_add _) (by fun_prop)
    (fun b => ⟨_, Ade.map_diag ..⟩) ?_
  intro x; exact ⟨Ade.map e.symm.toRingHom x, by ext; simp; congr 1; ext; simp⟩

def tube (f : Ade K → ℂ) : Prop :=
  ∃ a, f = fun x => Ade.ψ (Ade.diag a * x)

lemma tube_tests : Tests (tube (K := K)) where
  cont := by rintro _ ⟨a, rfl⟩; fun_prop
  one := ⟨0, by simp⟩
  mul := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a+b, by simp [add_mul, AddChar.map_add_eq_mul]⟩
  conj := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by
        funext; rw [map_neg, neg_mul, AddChar.map_neg_eq_inv]
        exact (Complex.inv_eq_conj (Ade.norm_ψ _)).symm⟩

lemma tube_sep (pf : HoloPeriodic f) (x y : Ade K)
    (he : ∀ h, tube h → h x = h y) : f x = f y := by
  obtain ⟨a, h⟩ := Ade.ψ_principal_aux (Ade.cocompact K) (x-y) (by
    intro a
    have : Ade.ψ (Ade.diag a * x) = Ade.ψ (Ade.diag a * y) := he _ ⟨a, rfl⟩
    rw [mul_comm, mul_sub, AddChar.map_sub_eq_div, this, div_self]
    exact norm_pos_iff.mp (by rw [Ade.norm_ψ]; exact zero_lt_one))
  rw [sub_eq_iff_eq_add.mp h, pf]

public lemma holo_zero_of_coeff (hf : Continuous f) (pf : HoloPeriodic f)
    (he : ∀ a, holoMean K (fun x => Ade.ψ (Ade.diag a*x) * f x) = 0) :
    ∀ x, f x = 0 := by
  have : (holoMean K).weigh f (fun x => star (f x)) =
      (0 : Amp (Ade K)) (fun x => star (f x)) := by
    apply tube_tests.eval_eq _ hf.star
    · intro x y h
      rw [tube_sep pf x y h]
    rintro _ ⟨a, rfl⟩
    rw [weigh_apply _ hf (by fun_prop), Amp.zero_apply]
    simpa only [mul_comm (f _)] using he a
  rw [Amp.zero_apply, weigh_apply _ hf hf.star] at this
  intro x
  by_contra h
  have k (y) : (f y * star (f y)).re = ‖f y‖^2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hp := (holoMean_spec K).pos (f := fun y => f y * star (f y)) (hf.mul hf.star)
    (fun a x => by simp only [pf a x]) (fun x => by rw [k]; positivity)
    ⟨x, by rw [k]; positivity⟩
  rw [this] at hp; exact lt_irrefl _ hp

public lemma holo_eq_of_coeff (hf : Continuous f) (pf : HoloPeriodic f)
    (hg : Continuous g) (pg : HoloPeriodic g)
    (he : ∀ a, holoMean K (fun x => Ade.ψ (Ade.diag a*x) * f x) =
      holoMean K (fun x => Ade.ψ (Ade.diag a*x) * g x)) :
    f = g := by
  have h : ∀ x, f x - g x = 0 := by
    refine holo_zero_of_coeff (hf.sub hg) (fun a x => by rw [pf, pg]) ?_
    intro a
    simp only [mul_sub]
    rw [eval_sub _ (by fun_prop) (by fun_prop), he, sub_self]
  exact funext fun x => sub_eq_zero.mp (h x)
