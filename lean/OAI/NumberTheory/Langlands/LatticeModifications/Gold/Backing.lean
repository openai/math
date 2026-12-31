module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Glitter
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Brass
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Standard
public import OAI.NumberTheory.Langlands.LatticeModifications.EaglePath

/-! # Coupon backing for a gold standard -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Wall MGL FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {N : s.Neutral}
  {D : Diadem (s.rise N)} {n : ℕ+}

structure Backing (s : Spire l) (N : s.Neutral) (D : Diadem (s.rise N)) : Prop where
  ord : (s.rise N).Ordinary
  fits : D.Fits (s.stamps N)
  brass : Brass l

namespace Standard

variable (a : Standard D.A n) (b : Backing s N D)
  {A B : Set (Label S)}

variable (k : Crown D)
def coupon (A : Set (Label S)) :=
  k.coupon a.m a.sign n (bezel l A)

include b
lemma coin (ha : Solid l A) : D.A.D.Coin (bezel l A) := by
  let := (l.setting Unit).action
  exact Setting.extend_coin (b.brass.unit_large ha) (unit_fixed ha)

structure Certified (M : Mint s) : Prop where
  nn : 0 ≤ M.cap
  read {A : _} : Solid l A → ∀ x, a.coupon k A (k.province.site s.q x) = M.toll A x

lemma certify [(l.roster Unit).Valid] : ∃ M, a.Certified k M := by
  let := (l.setting Unit).action
  obtain ⟨C,σ,t,φ,close,price⟩ := a.splice (D.stamp.active _ _ _ _ b.fits)
  let M : Mint s := ⟨N false,a.center,σ,C,t,φ,_,close⟩
  have nn : 0 ≤ M.cap := mul_nonneg (by positivity) D.A.positive.le
  refine ⟨M,nn,?_⟩
  intro A ha x
  obtain ⟨X,e,p⟩ := a.trade.issue (coin b ha)
  change a.coupon k A (k.province.site ((s.rise N).solo (s.stamps N)) x) = _
  rw [coupon,k.coupon_eq a.trade (k.ordinary b.ord X) p, k.province_site,
    k.fee_read b.fits, price p]
  let d := (l.setting Unit).plaques
  change M.c.toll C σ t (bezel l A) M.cap (M.str x) (d.diagram (fun _ ↦ x.label)) = _
  have e : d.diagram ⁻¹' bezel l A = _ := b.brass.preimage_bezel ha
  rw [← Shape.Center.toll_preimage _ _ _ _ _ _ _ _
    (fun _ _ ↦ d.diagram_smul _ _), e]
  exact M.toll_eq nn ha x

lemma backs {M} (hc : a.Certified k M) (sep : Separate)
    {x y} (g : Backed k a.m.aperture x y) :
    M.Backs k.province x y := by
  let := l.action
  refine ⟨fun A ↦ y • a.coupon k A, fun A ha ↦
    ⟨coupon_live k b.ord a.trade g (coin b ha), fun z ↦ congrArg (y * ·) (hc.read ha z)⟩,
    fun A B ha hb le ↦ ?_⟩
  have e : bezel l B ∪ bezel l (A \ B) = bezel l A := by
    rw [b.brass.bezel_diff ha hb]
    exact union_sdiff_cancel (bezel_mono le)
  dsimp only [coupon]
  rw [← e]
  exact coupon_pay k b.ord a.trade sep (coin b hb) (coin b (Duty.mat_diff ha hb))
    (by rw [b.brass.bezel_diff ha hb]; exact disjoint_sdiff_right)

end Standard

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
