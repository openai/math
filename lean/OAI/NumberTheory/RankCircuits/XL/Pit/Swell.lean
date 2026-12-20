module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Bands
public import OAI.NumberTheory.RankCircuits.XL.Pit.Basin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

def Swell (B : Line p) : Prop :=
  ∃ x, Rough x ∧ ∀ g, g x = μ (B g) * x

lemma pull_cont {S : Type} [TopologicalSpace S] (u : S → F p)
    (h : IsLocallyConstant fun s => μ (u s)) : Continuous u := by
  have e := (h.comp (invFun μ)).continuous
  simpa only [Function.comp_def,leftInverse_invFun μ_inj _] using e

lemma Swell.tip {B : Line p} (h : Swell B)
    (hp : ω p (tau p) ≠ 1 → B (tau p) = 0) : Tip (ω p) B := by
  obtain ⟨x,hx,e⟩ := h
  refine ⟨pull_cont B ?_, fun g j => μ_inj (mul_right_cancel₀ hx.ne ?_), hp⟩
  · have eq : (fun g => μ (B g)) = (fun g => g x / x) :=
      funext fun g => (eq_div_iff hx.ne).mpr (e g).symm
    rw [eq]
    exact (locally_eval _ x).comp (· / x)
  · rw [← e,AlgEquiv.mul_apply,e,map_mul,μ_act,e,μ_add, ← mul_assoc,
      mul_comm _ (μ (B g))]

lemma Swell.pin {B A : Line p} (h : Swell B) (hA : Tip 1 A)
    (hc : cup B A ∈ basin p) :
    ∃ B', Swell B' ∧ Tip (ω p) B' ∧ cup B' A ∈ basin p := by
  let v := -B (tau p) / (ω p (tau p) - 1)
  let D : Line p := fun g => (ω p g - 1)*v
  have s : Swell (D+B) := by
    obtain ⟨x,hx,e⟩ := h
    refine ⟨μ v * x, fun y => ?_, fun g => ?_⟩
    · rw [norm_mul,μ_norm,one_mul]
      exact hx y
    · rw [map_mul,e,μ_act,Pi.add_apply,μ_add,mul_mul_mul_comm _ (μ (B g)) (μ v),
        ← μ_add (D g) v]
      rw [show D g + v = ω p g * v from by unfold D; ring]
  refine ⟨_,s,s.tip (fun hn => ?_),?_⟩
  · rw [Pi.add_apply]
    unfold D v
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hn),neg_add_cancel]
  · rw [map_add,LinearMap.add_apply]
    refine (basin p).add_mem ?_ hc
    refine ⟨fun g => -v * A g,continuous_const.mul hA.cont,?_⟩
    funext g j
    rw [delta,cup_val,hA.plain]
    unfold D
    ring

private lemma moment (A : Line p) (b : F p → Line p) (hc : ∀ t, Continuous (b t))
    (hb : ∀ t g h, b t (g*h) = b (t+A h) g + ω p g * b t h) :
    cup (fun g => ∑ t, b t g) A ∈ basin p := by
  refine ⟨fun g => ∑ t, b t g * -t,
    continuous_finsetSum _ (fun t _ => (hc t).mul continuous_const), ?_⟩
  funext g h
  have reindex (f : F p → F p) : ∑ t, f t = ∑ t, f (t+A h) :=
    (Equiv.sum_comp (Equiv.addRight (A h)) f).symm
  rw [delta,cup_val]
  rw [reindex (fun t => b t g * -t),reindex (fun t => b t g),
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hb]
  ring

lemma μ_sum {ι : Type} (f : ι → F p) (s : Finset ι) : μ (∑ t ∈ s, f t) = ∏ t ∈ s, μ (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ_zero]
  | insert _ _ h ih => rw [Finset.sum_insert h,μ_add,ih,Finset.prod_insert h]

lemma Wave.swell {A : Line p} (h : Wave A) :
    ∃ B, Swell B ∧ Tip (ω p) B ∧ cup B A ∈ basin p := by
  obtain ⟨r,hr,hx,he⟩ := h.roots
  choose b hb using fun t g => μ_hits (x := g (r t) / r (t+A g)) (by
    rw [div_pow,he,div_self]
    exact pow_ne_zero _ (hr _))
  have mul (g : G p) (t) : g (r t) = μ (b t g) * r (t+A g) :=
    ((eq_div_iff (hr _)).mp (hb t g)).symm
  have s : Swell (fun g => ∑ t, b t g) := by
    refine ⟨_,hx,fun g => ?_⟩
    have sh : ∏ t, r (t+A g) = ∏ t, r t := Equiv.prod_comp (Equiv.addRight (A g)) r
    simp only [map_prod,mul,Finset.prod_mul_distrib,sh,μ_sum]
  refine s.pin h.1 (moment A b (fun t => pull_cont _ ?_) (fun t g j => μ_inj ?_))
  · simp only [hb]
    have lc : IsLocallyConstant A := fun S => (isOpen_discrete S).preimage h.1.cont
    exact (locally_eval _ (r t)).div (lc.comp (fun a => r (t+a)))
  · apply mul_right_cancel₀ (hr (t+A (g*j)))
    rw [← mul,AlgEquiv.mul_apply,mul,map_mul,μ_act,mul,add_assoc,h.1.plain,
      add_comm (A j),μ_add,← mul_assoc,mul_comm _ (μ (b (t+A j) g))]

end OAI.NumberTheory.RankCircuits.XL.Pit
