module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.CommonCoupon
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Coupons
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Active
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Anchoring
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Extend the coupon inside one slot
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
open Filter FieldSetup

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}


private lemma simplex_single {k} (hk : A.slots = {k}) (a) :
    simplexVol (b.z A) a = simplexVol (b.slot k).z a := by
  unfold Bouquet.z simplexVol
  rw [hk]
  simp [Pegboard,Fintype.prod_prod_type]

private lemma fast {k} (hk : A.slots = {k}) (rv : r.Valid U A) {a}
    (hf : r.Fast U A k a) :
    ∀ᶠ i in U.f, ∀ b ∈ A, b ≠ a →
      (r.x b).speed (r.micro i b) < (r.x a).speed (r.micro i a) := by
  rw [eventually_all_finset]
  intro b hb
  rw [eventually_imp_distrib_left]
  intro h
  have s : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
  rw [hk,Finset.mem_singleton] at s
  exact (hf.2 _ (Badges.mem_atSlot.mpr ⟨hb,s⟩) h).eventually_speed_lt
    (rv.flight.big _ (Badges.mem_atSlot.mp hf.1).1) (rv.flight.big _ hb)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

lemma coupons_unary (cc : CommonCoupon f l) (cw : CommonWings f l)
    (ne : Nonempty f.Single) (op : ∀ (y : S.QuakeShape) s, IsOpen {t | Ordered p y s t})
    (ahead : ∀ q : l.Quake, q.Ahead) :
    ∃ J : Thresholds S p,
    ∀ {y : ℕ → S.QuakeShape} {I : Type} {r : Station I l y} {U : UFrame I}
      {A : Badges} {b : Bouquet r}, r.Valid U A →
      b.Ready U A → b.Separated U A →
      ∀ {k}, A.slots = {k} →
      ∀ {j}, b.Small U A J j → Coupons f b U A j := by
  choose J pos h using active_coupon cc ne op
  refine ⟨⟨J,pos⟩,?_⟩
  intro y I r U A b rv hb hs k hk j small
  have km : k ∈ A.slots := by simp [hk]
  obtain ⟨w,fit,le⟩ := small _ km
  intro u hu a lo c ha hlo hc cj ν hv
  obtain ⟨μ,hμ,μ1⟩ := exists_between hv.2
  have pos := hv.1.trans hμ
  obtain ⟨K,h⟩ := h w rv (hb _ km) (hs _ km) fit hu ha hlo hc (cj.trans_le le) μ ⟨pos,μ1⟩
  obtain ⟨L,-,w⟩ := cw ne rv hk (sub_pos.mpr ((div_lt_one pos).mpr hμ))
    (sub_lt_self _ (div_pos hv.1 pos))
  obtain ⟨n,hn⟩ := ((hb _ km).anchored ahead hu).exists
  refine ⟨L*K, ?_⟩
  have hf := (hb _ km).fast
  filter_upwards [fast hk rv hf, hn, h, w n] with i speed tier h w
  obtain ⟨array,room,good⟩ := h
  obtain ⟨s,hs,fund,gap⟩ := w _ (Badges.mem_atSlot.mp hf.1).1 speed array
    (fun x hx => (tier x (room x hx)).1)
    (mul_pos hu (ha.trans (hlo.trans hc)))
    (mul_le_mul_of_nonneg_left hc.le hu.le) good
  refine ⟨s,⟨?_,fund⟩,?_⟩
  · intro x hx
    obtain ⟨allow,hx,off⟩ := hs _ hx
    refine ⟨allow.2, ?_⟩
    rintro ⟨k',h⟩
    have hk' : k' = k := by simpa [hk] using h
    subst k'
    exact ⟨room _ hx,fun _ => off⟩
  intro e w hw
  refine le_trans ?_ (gap e _ hw)
  have area : b.area A = (b.slot k).area := by simp [Bouquet.area,hk]
  rw [area, simplex_single hk, sub_sub_cancel]
  conv_lhs => rw [← div_mul_cancel₀ ν pos.ne']
  unfold scale
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
