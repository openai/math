module
public import OAI.NumberTheory.RankCircuits.EC.Flame

/-!
# Reading a twisted section ratio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

def Ratio (n : ℤ) (z : Z) (a : Grid J.d → J.K) : Prop :=
  ∃ t f g, E.T.Sec n (t+z) f ∧ E.T.Sec n t g ∧
    ∀ x u, pr u = x.val → f u ≠ 0 ∧ g u ≠ 0 ∧ J.incl (a x) = f u / g u

variable {J} {n m z w} {a b : Grid J.d → J.K}

lemma ratio_of {t f g} (hf : E.T.Sec n (t+z) f) (hg : E.T.Sec n t g)
    (ne : ∀ x, a x ≠ 0)
    (e : ∀ x, J.incl (a x) = f x.val.up / g x.val.up) :
    J.Ratio n z a := by
  refine ⟨t,f,g,hf,hg,?_⟩
  intro x u hx
  have h : pr x.val.up = pr u := by simp [hx]
  have eq := e x
  rw [hf.per.congr h,hg.per.congr h,mul_div_mul_left _ _ (zpow_ne_zero _ (mult_ne _ _))] at eq
  have d := (map_ne_zero J.incl).mpr (ne x)
  rw [eq, div_ne_zero_iff] at d
  exact ⟨d.1,d.2,eq⟩

lemma Ratio.ne (h : J.Ratio n z a) (x) : a x ≠ 0 := by
  obtain ⟨_,_,_,_,_,e⟩ := h
  obtain ⟨p,q,r⟩ := e x _ x.pr_up
  rw [← map_ne_zero J.incl,r]
  exact div_ne_zero p q

lemma Ratio.mul (ha : J.Ratio n z a) (hb : J.Ratio m w b) :
    J.Ratio (n+m) (z+w) fun x ↦ a x * b x := by
  obtain ⟨s,_,_,af,ag,ae⟩ := ha
  obtain ⟨t,_,_,bf,bg,be⟩ := hb
  refine ⟨s+t,_,_, (af.mul bf).adjust rfl (by abel), ag.mul bg, ?_⟩
  intro x u hx
  obtain ⟨p,q,r⟩ := ae x u hx
  obtain ⟨p',q',r'⟩ := be x u hx
  exact ⟨mul_ne_zero p p',mul_ne_zero q q', by rw [map_mul,r,r',mul_div_mul_comm]⟩

lemma Ratio.inv (ha : J.Ratio n z a) :
    J.Ratio n (-z) fun x ↦ (a x)⁻¹ := by
  obtain ⟨t,_,_,hf,hg,e⟩ := ha
  refine ⟨t+z,_,_, hg.adjust rfl (by simp), hf, ?_⟩
  intro x u h
  obtain ⟨p,q,r⟩ := e x u h
  exact ⟨q,p,by rw [map_inv₀,r,inv_div]⟩

lemma Ratio.div (ha : J.Ratio n z a) (hb : J.Ratio m w b) :
    J.Ratio (n+m) (z-w) fun x ↦ a x / b x := by
  simpa only [sub_eq_add_neg,div_eq_mul_inv] using ha.mul hb.inv

lemma Ratio.pull (ha : J.Ratio n z a) (k : ℤ) :
    J.Ratio (k^2*n) (k • z) fun x ↦ a (k • x) := by
  obtain ⟨t,_,_,hf,hg,e⟩ := ha
  exact ⟨k • t,_,_,(hf.pull k).adjust rfl (smul_add ..), hg.pull k,
    fun x u h ↦ e _ _ (by rw [map_zsmul,h]; rfl)⟩

lemma Ratio.pull_nat (ha : J.Ratio n z a) (k : ℕ) :
    J.Ratio ((k:ℤ)^2*n) (k • z) fun x ↦ a (k • x) := by simpa using ha.pull k

variable (J)

lemma lamp_ratio (hz : pr z ∈ J.main) : J.Ratio 1 z (fun x ↦ J.lamp z x.val) :=
  ratio_of ((E.T.sec_psi (z-J.b.up)).adjust rfl (by abel : _ = -J.b.up+z)) (E.T.sec_psi _)
    (fun x ↦ J.lamp_ne hz (J.grid_main x)) (fun x ↦
      J.incl_candle (J.main_full hz) (by rw [pr_up]; exact J.main_full (J.grid_main x)))

end OAI.NumberTheory.RankCircuits.EC.Job
