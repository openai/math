module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.BandCost
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Flying

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Filter NumberField

theorem single
    (P : Setup F S) [Laws P] [Gaussian P]
    (ι : K →+* F) (g : ℝ) (hg : 10 ≤ g) :
    ∀ᶠ v in atTop,
      ∀ (b : Band), b.b ≤ 2*b.a → ∃ x : Batch P K, Sealed ι b 1 (v+g+1) x ∧
        HR.vol K v - b.ell - 5 * dimℚ K * exp (-g) ≤ x.e ∧
        x.h ≤ b.feeG v + 100 / b.a * exp (-g) := by
  obtain ⟨B,_,coupon⟩ := Gaussian.coupon (P := P) ι
  filter_upwards [eventually_ge_atTop (B+g)] with v hv b hb
  let L := Fin (HR.spanN g)
  have : Nonempty L := ⟨⟨0,HR.spanN_pos g⟩⟩
  obtain ⟨s,alphabet,use⟩ := coupon (L := L) (fun _ : Unit => b) (fun _ => v)
    (fun _ _ => g) (fun _ => hb) (fun _ _ => hg) (fun _ _ => rfl)
    (fun _ _ => by simp [L]) (fun _ _ => hv)
  let z : Unit → L → Unit → 𝓞 K := fun _ _ _ => 0
  obtain ⟨d,r⟩ := use z

  clear coupon use
  let X (a : Coupon.Symbols s Unit) (i : L) := Coupon.reading z () i a
  have xval a i : X a i = (a.2 ()).val i := zero_add _
  let x : Batch.On P K L := ⟨_,d,X,by
    intro a b e
    refine Prod.ext (Subsingleton.elim ..) (funext fun _ => Subtype.ext (funext fun i => ?_))
    simpa only [xval] using congrFun e i⟩
  refine ⟨x.batch,⟨fun i => PowerTag.one_iff.mpr (r.tag () i),?_⟩,?_,?_⟩
  · intro a i σ
    change |har σ (X a i)| ≤ _
    rw [xval]
    exact ((alphabet ()).bound (a.2 ()).property σ i).trans (by lcash only)
  · apply le_of_mul_le_mul_left _ (lane_pos L)
    rw [lanes_e]
    change _ ≤ d.e
    rw [r.e]
    have size := (alphabet ()).size
    simp [Embeddings.card] at size ⊢
    cash only [size]
  · apply le_of_mul_le_mul_left _ (lane_pos L)
    rw [lanes_h]
    have h := r.liquid 1 (by norm_num) (fun _ => id) (fun _ _ _ => ⟨fun _ => 0,by simp [z,(exp_pos _).le]⟩)
    apply ((d.ht_le _).trans h).trans
    simp [Config.rangeLog,Embeddings.card, wt, inv_mul_cancel_left₀ (show dimℚ K ≠ 0 by lcash)]

namespace Wing

theorem low_cost (t : Wing) (x : Batch P K) {v g : ℝ}
    (e : HR.vol K v - t.b.ell - 5 * dimℚ K * exp (-g) ≤ x.e)
    (h : x.h ≤ t.b.feeG v + 100 / t.b.a * exp (-g)) :
    t.low.cost x ≤ t.a * t.b.target K + 210 * exp (-g) := by
  rw [Band.feeG_eq _ K] at h
  generalize HR.vol K v - t.b.ell = V at *
  rw [cost, low_q, Wing.h, Wing.e]
  change t.a * x.h / (1:ℕ) - t.p * (x.e / (dimℚ K * (1:ℕ))) ≤ _
  simp only [Nat.cast_one,mul_one,div_one]
  have e₂ : V/dimℚ K ≤ x.e/dimℚ K + 5 * exp (-g) := by lcash only [e]
  have h₂ : t.a * x.h ≤ t.a * t.b.target K + t.p * (V/dimℚ K) + 200 * exp (-g) := by
    apply (mul_le_mul_of_nonneg_left h t.scale.freq.le).trans
    have u : t.a * (100 / t.b.a * exp (-g)) ≤ 200 * exp (-g) := by lcash only [span t]
    unfold wt p
    cash only [u]
  have u : t.p * (5 * exp (-g)) ≤ 10 * exp (-g) := by lcash only
  cash only [e₂,h₂,u]

theorem low_deficit (t : Wing) (x : Batch P K) {v g : ℝ}
    (e : HR.vol K v - t.b.ell - 5 * dimℚ K * exp (-g) ≤ x.e)
    (p : 10 ≤ g) :
    t.low.deficit (v+g+1) x ≤ g + 2 := by
  simp only [deficit,fuel,Wing.e,low,Nat.cast_one,one_mul,mul_one,div_one]
  unfold HR.vol at e
  have c : 5 * exp (-g) ≤ 1 := by lcash only [p]
  lcash only [c,e]

theorem seed (P : Setup F S) [Laws P] [Gaussian P]
    (ι : K →+* F) (g : ℝ) (hg : 10 ≤ g) :
    ∀ᶠ w in atTop, ∀ t : Wing, ∃ x : Batch P K,
      t.low.Fly ι w x ∧
      t.low.cost x ≤ t.a * t.b.target K + 210 * exp (-g) ∧
      t.low.deficit w x ≤ g + 2 := by
  have large : Tendsto (fun w => w - (g+1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [large.eventually (single P ι g hg)] with w h t
  obtain ⟨x,s,e,d⟩ := h t.b t.ratio
  rw [show w = (w - (g+1)) + g + 1 by ring]
  refine ⟨x,?_,t.low_cost x e d,t.low_deficit x e hg⟩
  rwa [Fly, low_high]

end Wing

namespace Kite
variable (k : Kite)

/-- Seed cost in LP units. -/
def starting (K : Type) [Field K] [NumberField K] :=
  (k.base.p + 16*k.r) * (rdLog K/2) + 10 * k.base.p * log (3/k.base.p)

theorem starting_nonneg : 0 ≤ k.starting K := by
  unfold starting
  lcash only [spread k]

theorem low (P : Setup F S) [Laws P] [Gaussian P] (ι : K →+* F) :
    ∀ᶠ w in atTop, ∀ v ∈ Set.Icc (0:ℝ) 2, ∃ l ∈ (k.wing v).low.lot P ι w,
      l.x ≤ k.starting K ∧ l.d ≤ 12 * log (3/k.base.p) := by
  have u : 1 ≤ log (3/k.base.p) := by lcash only [spread k]
  filter_upwards [Wing.seed P ι (10 * log (3/k.base.p)) (by cash)] with w h v hv
  obtain ⟨x,f,c,d⟩ := h (k.wing v)
  refine ⟨_,⟨x,f,rfl⟩,c.trans ?_,d.trans (by cash only [u])⟩
  obtain ⟨lo,hi⟩ := k.bounds hv
  have e : 210 * exp (-(10 * log (3/k.base.p))) ≤ k.base.p := by lcash only [spread k]
  apply (add_le_add ((k.wing v).target (by lcash only) k.price lo) e).trans
  have p : (k.wing v).p ≤ 2*k.base.p := by cash only [hi]
  unfold starting
  cash only [hi,u,p,log (3/k.base.p)]

end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
