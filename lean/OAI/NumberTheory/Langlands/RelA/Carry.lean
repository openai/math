module

public import OAI.NumberTheory.Langlands.RelA.TransitEstimate
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.RelA.Rank

/-!
# Adaptive transport along a relation

Clip at tail parameter divided by the fourth root of defect.
Then at any level beyond clipping, the source cut has rank-distance
O(defect) to trivial, so this rule works cut by cut.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.RelA

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}
variable (R : RelA X Y) (f : Score2 (Sb X))

theorem radius_nonneg : 0 ≤ R.carryRadius f :=
  div_nonneg f.thickness_nonneg (Real.sqrt_nonneg _)

private theorem eps {A B T : Type*} [Nonempty A] (g : A → T → B) (h : T → B)
    (hex : ∃ a, ∀ t, g a t = h t) (t : T) :
    g (Classical.epsilon (fun a => ∀ t, g a t = h t)) t = h t :=
  Classical.epsilon_spec hex t

theorem carry_ge (t : ℝ) :
    (R.carry f).ge t =
    if R.defect (len C) = 0 then R.push (f.ge t)
    else if t ≤ -R.carryRadius f then ⊤
    else if t ≤ R.carryRadius f then R.push (f.ge t)
    else ⊥ := by
  unfold carry
  refine eps (fun f : Score2 (Sb Y) => f.ge) _ ?_ t
  by_cases h : R.defect (len C) = 0
  · exact ⟨(R.exactHom h).mapScore2 f, fun _ => by simp [h]⟩
  · exact ⟨R.pushScore (R.carryRadius f) f, fun _ => by rw [ge_pushScore, ite_eq_right h]⟩

private theorem carry_exact (h : R.defect (len C) = 0) :
    R.carry f = (R.exactHom h).mapScore2 f := by
  ext t
  simp [carry_ge, h]

private theorem carry_eq_push (h : R.defect (len C) ≠ 0) :
    R.carry f = R.pushScore (R.carryRadius f) f := by
  ext t
  rw [carry_ge, ite_eq_right h, ge_pushScore]

@[simp] theorem carry_zero : R.carry 0 = 0 := by
  by_cases h : R.defect (len C) = 0
  · rw [carry_exact _ _ h]
    ext
    simp
  · rw [carry_eq_push _ _ h, show R.carryRadius 0 = 0 by simp [carryRadius]]
    have hr := R.inRange_pushScore (0 : Score (Sb X)) le_rfl
    rw [neg_zero] at hr
    exact Score2.ext (le_antisymm hr.2 hr.1)

theorem carry_dilate (r : ℝ) : R.carry (dilate r f) = dilate r (R.carry f) := by
  rw [← dilate_clamp r f, ← dilate_clamp r (R.carry f)]
  obtain ⟨s, hs, hs'⟩ : ∃ s, 0 ≤ s ∧ max r 0 = s := ⟨_, le_max_right _ _, rfl⟩
  rw [hs']
  rcases hs.eq_or_lt with rfl|h
  · simp
  have hr : R.carryRadius (dilate s f) = s * R.carryRadius f := by
    rw [carryRadius, Score2.thickness_dilate _ hs, mul_div_assoc]; rfl
  ext t
  rw [carry_ge, Score2.dilate_ge _ h, Score2.dilate_ge _ h, carry_ge, hr]
  simp only [div_le_iff₀' h, mul_neg]

private theorem conveys_cap_carry (h : R.defect (len C) ≠ 0) :
    R.Conveys (f.cap (R.carryRadius f)) (R.carry f) (R.defect (len C)) := by
  rw [carry_eq_push _ _ h]
  have hh := R.conveys_pushScore (f.range_cap (R.radius_nonneg f))
  unfold Score2.cap at hh
  rwa [pushScore_clip _ _ le_rfl] at hh

variable {f} {A : ℝ}

theorem conveys_carry (hf : f.Thin A) :
    R.Conveys f (R.carry f) (17 * R.defect (len C)) := by
  let d := R.defect (len C)
  have hd : 0 ≤ d := R.defect_nonneg _
  rcases hd.eq_or_lt with h|h
  · exact (Conveys.of_fwd (δ := 0) (fun t => by rw [carry_ge, ite_eq_left h.symm, dist_self])).mono
      (by linarith)
  rcases f.thickness_nonneg.eq_or_lt with h₀|h₀
  · have hu := hf.best
    rw [← h₀] at hu
    rw [hu.eq_zero, carry_zero]
    exact R.conveys_zero.mono (by linarith)
  have hr : 0 < R.carryRadius f := div_pos h₀ (by positivity)
  have he (t : ℝ) : dist (f.ge t) ((f.cap (R.carryRadius f)).ge t) ≤ 16 * d := by
    apply (hf.best.cap_rank_error hr t).trans
    rw [carryRadius, div_div_cancel₀ h₀.ne', show 4 = 2*2 from rfl, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hd]
  have q := R.conveys_cap_carry f h.ne'
  constructor <;> intro t
  · apply (dist_triangle _ _ _).trans ((add_le_add
      ((R.dist_push_right ..).trans (he t)) (q.fwd t)).trans ?_)
    dsimp [d]; linarith
  · apply (dist_triangle _ _ _).trans ((add_le_add (q.rev t)
      ((dist_comm _ _).le.trans (he t))).trans ?_)
    dsimp [d]; linarith

variable {R}

theorem Conveys.dist_add_fee {g : Score2 (Sb X)} {f' g' : Score2 (Sb Y)}
    {δ K : ℝ}
    (hf : R.Conveys f f' δ) (hg : R.Conveys g g' δ) (hk : 0 ≤ K)
    (hu : f'.InRange (-K) K) (hv : g'.InRange (-K) K) :
    dist f' g' ≤ dist f g + 4 * K * δ.sqrt := by
  refine le_of_sq_le_sq ((hf.dist_sq_le hg hk hu hv).trans ?_) (by positivity)
  rw [add_sq, mul_pow (4*K), Real.sq_sqrt hf.nonneg]
  linarith [show 0 ≤ 2 * dist f g * (4 * K * δ.sqrt) by positivity]

variable (R)

private theorem thin_exact (h : R.defect (len C) = 0)
    (hf : f.Thin A) : (R.carry f).Thin A := by
  rw [carry_exact _ _ h]
  let p := R.exactHom h
  have dist (u v : Score2 (Sb X)) : dist (p.mapScore2 u) (p.mapScore2 v) = dist u v := by
    simp [Score2.dist_eq, p]
  constructor
  · have hz : p.mapScore2 0 = 0 := by ext; simp
    simpa [hz, p] using (dist f 0).le.trans hf.1
  · intro t ht
    have hc : p.mapScore2 (f.cap t) = (p.mapScore2 f).cap t := by
      ext; simp [Score2.cap]
    change Dist.dist _ ((p.mapScore2 f).cap t) ≤ _
    exact hc ▸ (dist _ _).le.trans (hf.cap ht)

theorem thin_carry (hd : R.defect (len C) ≤ 1)
    (hf : f.Thin A) : (R.carry f).Thin (21 * A) := by
  have ha := hf.nonneg
  rcases (R.defect_nonneg (len C)).eq_or_lt with h|h
  · exact (R.thin_exact h.symm hf).mono (by linarith)
  let r := (R.defect (len C)).sqrt.sqrt
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by simpa [r] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hd)
  let K := R.carryRadius f
  have hk : 0 ≤ K := R.radius_nonneg _
  have hkr : K * r ≤ A := (div_mul_cancel₀ _ hr.ne').le.trans hf.thickness_le
  let δ := 17 * R.defect (len C)
  have hδ : R.defect (len C) ≤ δ := by unfold δ; linarith
  have fee : 4 * K * δ.sqrt ≤ 20 * A * r := by
    have hr' : r^2 = (R.defect (len C)).sqrt := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      _ ≤ 4 * K * (5 * r^2) := by
        rw [hr', show δ.sqrt = Real.sqrt 17 * (R.defect (len C)).sqrt from
          Real.sqrt_mul (by norm_num) _]
        gcongr
        exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      _ = 20 * (K * r) * r := by ring
      _ ≤ _ := by gcongr
  have hu : (R.carry f).InRange (-K) K := by
    rw [R.carry_eq_push f h.ne']
    exact R.inRange_pushScore _ hk
  have hx : R.Conveys f (R.carry f) δ := R.conveys_carry hf
  constructor
  · apply (hx.dist_add_fee (R.conveys_zero.mono hδ) hk hu (Score2.zero_inRange hk)).trans
    linarith [hf.1, mul_le_mul_of_nonneg_left hr1 ha]
  · intro t ht
    change dist _ ((R.carry f).cap t) ≤ _
    rcases le_total K t with hle|hle
    · rw [Score2.cap_eq_self (hu.mono (neg_le_neg hle) hle), dist_self]
      positivity
    apply (hx.dist_add_fee (hx.cap hδ t) hk hu
      (((R.carry f).range_cap ht.le).mono (neg_le_neg hle) hle)).trans
    apply (add_le_add (hf.cap ht) fee).trans
    have htr : t * r ≤ A := (mul_le_mul_of_nonneg_right hle hr.le).trans hkr
    rw [le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    linarith [mul_le_mul_of_nonneg_left htr ha, sq_nonneg A]

@[simp] theorem carry_refl : (refl X).carry f = f := by
  ext t
  rw [carry_ge, ite_eq_left (by simp)]
  simp

end OAI.NumberTheory.Langlands.RelA
