/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Glissando.Refund
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Measure
public import OAI.NumberTheory.RankCircuits.Square.STA.Twist

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Glissando


open NSA Growth Square Curve Curve.Bundle HX HX.Obj

set_option synthInstance.maxSize 4096

lemma leak_congr {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} (gg : g ≤ G)
    (R : X.Sub) {V V' : X.Sub} (e : V ≡ₐ[g] V') :
    R.leak V =ₐ[G.res g.v] R.leak V' := by
  rtrop only [gg,R.leak_triangle V V',R.leak_triangle V' V,e.1.tiny,e.2.tiny]

variable {z : Station} {s : Slot} {M : Swatch} {g : Scale}
    {w D : ℝˢ} {p : HPrime} {e : ℕˢ}
    {f : z.X s ⟶ₕ z.X s} {U V V' : (z.X s).Sub}

attribute [local trop_trigger hintCast] hintCast_hnatCast

local notation "A" => z.slot s 0 M
local notation "B" => z.slot s w M
local notation "R" => f.image U
local notation "γ" => z.G.res g.v
local notation "a'" => z.G.res s.a⁻¹
local notation "b'" => z.G.res s.b⁻¹
local notation "c(" p "," e ")" => z.G.res (z.fare p e)
local notation "q₀" => z.q

theorem site_lower (hm : z.Worn M) (r : z.Room g s p e) (mc : M p = .canon)
    (su : z.Stable s g R) (sv : z.Stable s g V) (eq : V' ≡ₐ[g] V) :
    c(p,e) * b' * (R).leak V -
        (z.etch s p e R).leak (z.etch s p e V) ≤ₐ[γ]
      (A).refund B f U V' p := by
  have k := refund_lower A B f U V' r.hp
  rw [z.slot_red r.live r.hp _ (hm p r.hp),mc] at k
  have gg : g ≤ z.G := by trop only [r.gu]
  have v' := sv.congr eq.symm
  calc
    _ =ₐ[γ] c(p,e) * b' * (R).leak V' -
        (z.etch s p e R).leak (z.etch s p e V') :=
      by
        have ll : c(p,e) * b' * (R).leak V =ₐ[γ] c(p,e) * b' * (R).leak V' :=
          (leak_congr gg R eq.symm).mul_left (by rtrop only [r])
        trop only [ll,leak_congr gg (z.etch s p e R) (r.agree eq.symm)]
    _ ≤ₐ[γ] (z.etch s p e (R ⊔ V')).dim - (z.etch s p e V').dim -
        (z.etch s p e R).leak (z.etch s p e V') := by
      rw [Sub.leak_eq]
      trop only [r.gap_lower v' (su.sup v') le_sup_right]
    _ ≤ _ := (projection_bound _ _ _ _).trans k

local notation "tw" => M.twist q₀ e
local notation "C" => z.slot s w tw
local notation "emb" => (fun p => z.changeY s p (tw p) (M p))
local notation "F(" L ")" => fee B emb L

private theorem single (hs : z.Live s) (hm : z.Worn M) (mc : M q₀ = .canon)
    (ht : z.Worn tw) :
    (B).Shrink C emb ∧ ∀ L, F(L) = (z.etch s q₀ e L).dim := by
  have under : z.Under s tw M := by
    intro p hp
    rw [Swatch.twist_at]
    split
    · exact z.sub_twist ..
    · exact z.sub_refl ..
  have sh := z.slot_shrink hs w ht hm under
  refine ⟨sh, fun L => ?_⟩
  have vm := hm _ z.q_mem
  have vt := ht _ z.q_mem
  rw [Swatch.twist_at_self] at vt
  refine Eq.trans (b := (B).wear emb L q₀) ?_ ?_
  · refine Eq.trans ?_ (Scale.sumOn_spike _ z.q_mem _)
    apply Scale.sumOn_congr
    · exact sh.legal_wear_p L
    · legal
    intro p hp
    split
    next h => rw [h]
    next h =>
      have away : (emb p).Surjective := by
        dsimp
        rw [Swatch.twist_at_ne _ (Ne.symm h),z.changeY_self hs hp (hm p hp)]
        intro _ y; exact ⟨y, by simp⟩
      rw [wear, away.range]
      simp
  · simp only [wear]
    rw [z.slot_red hs z.q_mem w vm,Swatch.twist_at_self,
      ← z.range_powY hs z.q_mem vm vt,mc,z.dim_etch_eq]

/-- One-line accounting: charges against the image leak, returned as
a nonnegative regional coupon. Payable against fee (= change of degree),
usable against local deficits. -/
theorem coupon (md : g.Mod D) (r : z.Room g s q₀ e) (mw : g.Mod w)
    (fare : 0 + z.fare q₀ e =ₐ[z.u.v] w)
    (hm : z.Worn M) (mc : M q₀ = .canon)
    (su : z.Stable s g R) (sv : z.Stable s g V)
    (cost : (A).Budget z.u B f D)
    (xa : ∀ L, ((A).d L : ℝˢ) ≤ₐ[g.v] D)
    (ua : -D ≤ₐ[g.v] ((A).d U : ℝˢ)) (va : -D ≤ₐ[g.v] ((A).d V : ℝˢ))
    [z.G.Light z.primes] :
    ∃ k : HPrime → z.G.R, Legal k ∧ (∀ p, 0 ≤ k p) ∧
      Scale.sumOn z.primes k ≤ₐ[γ] 5 * z.G.res D + c(q₀,e) * a' * (R).leak V ∧
      ∀ {p i}, z.Room g s p i → M p = .canon →
        c(p,i) * b' * (R).leak V - (z.etch s p i R).leak (z.etch s p i V) ≤ₐ[γ] k p := by
  let v := z.ver s (z.powMat q₀ e)
  let y := z.ver s (z.powMat q₀ (-e))
  let V' := v.image V
  have act := (z.action r.live).toVertAction
  have eq : V' ≡ₐ[g] V := sv.scalar.pow_eq act r.gd r.mf
  refine ⟨(A).refund B f U V', (A).legal_refund_p B f U V', fun _ => (A).refund_nonneg ..,
    ?_, fun r' canon => site_lower hm r' canon su sv eq⟩
  have ht : z.Worn tw := hm.twist _ (by trop only [r])
  obtain ⟨sh,hf⟩ := single (w := w) r.live hm mc ht
  have sm : s.Mod z.u := by trop only [r]
  have zero : z.u.Mod 0 := by trop
  have ms := mw.mono r.gu
  have forward := (z.slot_twist sm z.q_mem zero ms hm fare).coarsen r.gu
  have reverse := (z.slot_twist_back sm z.q_mem zero ms hm fare).coarsen r.gu
  have vi : v.Injective := (act.pow_bijective (by trop only [r])).1
  have yi : y.Injective := by
    have h : v.comp y = Hom.id _ := (z.turn_inverse r.live (by trop only [r])).1
    intro s a b heq
    have h' : v.comp y a = v.comp y b := by simp [heq]
    simpa [h] using h'
  have vb : -D ≤ₐ[g.v] ((C).d V' : ℝˢ) := by
    simpa only [add_zero] using va.trans (forward.push_inj vi V)
  have xb (L) : ((C).d L : ℝˢ) ≤ₐ[g.v] D := by
    have t := reverse.push_inj yi L
    rw [add_zero] at t
    exact t.trans (xa _)
  refine (rebate_upper md (cost.coarsen r.gu) sh xa xb ua vb).trans ?_
  change 5 * z.G.res D + (F(R ⊔ V') - F(V')) ≤ₐ[γ] _
  rw [hf,hf]
  have v' := sv.congr eq.symm
  have diff : (z.etch s q₀ e (R ⊔ V')).dim - (z.etch s q₀ e V').dim
      ≤ₐ[γ] c(q₀,e) * a' * (R).leak V := by
    have l := r.leak_contract (su.sup v') v'
    have sub := z.etch_mono s e r.hp (show V' ≤ R ⊔ V' from le_sup_right)
    rw [Sub.leak_eq,sup_eq_left.mpr sub,
      show (R ⊔ V').leak V' = (R).leak V' by rw [Sub.leak_eq,sup_assoc,sup_idem,Sub.leak_eq]] at l
    exact l.trans ((leak_congr (by trop only [r]) R eq).mul_left (by rtrop only [r])).le
  trop only [diff]

end OAI.NumberTheory.RankCircuits.Glissando
