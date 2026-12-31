module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin

/-!
# Packs of wells, and selector credits

Interface between pressure concentration on one-slot models
and visibility (Paper 4).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {D : Setting R} {S : Shape R}

/-- A multiple of the logarithmic unit by a rational. -/
def Ground.Note (G : Ground) (d : ℝ) : Prop :=
  ∃ q : ℚ, d = q * Real.log G.p

structure Avenue (D : Setting R) (S : Shape R) where
  count : ℕ
  depot : Fin count → S.Coast
  w : S.Depths

namespace Avenue
variable (v : Avenue D S)

abbrev Spot := Fin v.count

structure Valid : Prop where
  apart : Pairwise (fun i j => (v.depot i).Apart (v.depot j))
  native : v.w.Native
  rat (i j) : ∃ q : ℚ, v.w i j = q

def well (i : v.Spot) (U : Set D.D) (d : ℝ) : Basin D S :=
  ⟨v.depot i, v.w, d, U⟩

def Ok (i : v.Spot) (U : Set D.D) : Prop :=
  U ∈ D.plaques.large ∧ Plaques.Fixed (v.depot i).stab U

variable {I : Type*}

/-- A batch of plaques along the avenue. -/
structure Batch (I : Type*) where
  spot : I → v.Spot
  label : I → Set D.D

variable {v}
lemma valid_well (h : v.Valid)
    {i U} (ok : v.Ok i U) {d} (hd : R.Note d) (pos : 0 < d) :
    (v.well i U d).Valid :=
  ⟨h.native,h.rat,pos,hd,ok.1,ok.2⟩

namespace Batch
variable (b : v.Batch I)

def basin (i) (d) := v.well (b.spot i) (b.label i) d

structure Valid : Prop where
  ok (i) : v.Ok (b.spot i) (b.label i)
  apart : Pairwise (fun i j => b.spot i = b.spot j → Disjoint (b.label i) (b.label j))

def missed (p : v.Spot) : Set D.D :=
  (⋃ i, ⋃ _ : b.spot i = p, b.label i)ᶜ

def loss (μ : Set D.D → ℝ) : ℝ :=
  ∑ p, μ (b.missed p)

variable {Z : Type*} [Fintype I] (t : Basin D S → Z → ℝ)

/-- All-at-once well charge profile, allowing different caps and coefficients. -/
def blend (d a : I → ℝ) : Z → ℝ :=
  ∑ i, a i • t (b.basin i (d i))

def all (d a : ℝ) : Z → ℝ :=
  b.blend t (fun _ => d) (fun _ => a)

lemma blend_apply (d a : I → ℝ) (z : Z) :
    b.blend t d a z = ∑ i, a i * t (b.basin i (d i)) z := by
  rw [blend,Finset.sum_apply]; rfl

lemma all_apply (d a : ℝ) (z : Z) :
    b.all t d a z = ∑ i, a * t (b.basin i d) z :=
  b.blend_apply ..

end Batch
end Avenue
/--
A sales relation for offers along a fixed width ray (a *pure* width in
visibility applications). Both `gross` and the earned credit are in
the units that include a global scaling `scale`.
-/
structure Arcade (D : Setting R) (S : Shape R) (Z : Type*) where
  μ : Set D.D → ℝ
  vol : Subgroup R.JAll → ℝ
  well : Basin D S → Z → ℝ
  scale : ℝ
  gross : ℝ
  earns : ℝ → (Z → ℝ) → ℝ → Prop

namespace Arcade

variable {Z : Type*} (g : Arcade D S Z) {v : Avenue D S}

/-- Merely affordable, without particular credit asserted. -/
def Offers (x : ℝ) (f : Z → ℝ) : Prop := ∃ e, g.earns x f e

def Allows {R : Roster} (r d : ℝ) : Prop :=
  R.Note d ∧ 0 < d ∧ d ≤ r

def Within {I : Type} (R : Roster) (r m : ℝ) (d a : I → ℝ) : Prop :=
  ∀ i, Allows (R := R) r (d i) ∧ 0 ≤ a i ∧ a i ≤ m

def dividend {I : Type*} [Fintype I] (b : v.Batch I) (d a : I → ℝ) : ℝ :=
  g.scale * ∑ i, (b.basin i (d i)).energy g.μ g.vol (a i)

/-- Goal for energy gained by moving all selector bumps one cap-step. -/
def goal {I : Type*} (b : v.Batch I) (C ε x d a : ℝ) : ℝ :=
  (d * a) * (1 - ε - C * b.loss g.μ) * (x^S.dim * g.gross)

variable (v)

/-- One cheap offer supporting profitable selector bumps.
`k` is the allowed bump slope; `r` the overall cap allowance;
`t` the (possibly smaller) cap allowance for profit. -/
structure Voucher (r C ε x : ℝ) (f : Z → ℝ) (t k : ℝ) : Prop where
  small (z) : f z ∈ Set.Icc 0 ε
  cap : 0 < t
  bound : t ≤ r
  slope : 0 < k
  offers : g.Offers x f
  blend {I : Type} [Fintype I] {b : v.Batch I} (hb : b.Valid)
      {d a : I → ℝ} (h : Within R r k d a) :
      g.Offers x (f + b.blend g.well d a)
  profit {I : Type} [Fintype I] {b : v.Batch I} (hb : b.Valid)
      {d a : ℝ} (hd : Allows (R := R) (t / 4) d) (ha : a ∈ Set.Ioc 0 k) :
      ∃ e₃ e₄,
        g.earns x (f + b.all g.well (3*d) a) e₃ ∧
        g.earns x (f + b.all g.well (4*d) a) e₄ ∧
        g.goal b C ε x d a ≤ e₄ - e₃

structure Prize (r κ C : ℝ) : Prop where
  valid : v.Valid
  depth : 0 < r
  slope : 0 < κ
  loss : 0 ≤ C
  pack {I : Type} [Fintype I] {b : v.Batch I} (hb : b.Valid)
      {x : ℝ} (hx : 0 < x) {d a : I → ℝ} (h : Within R r (κ * x) d a) :
      g.earns x (b.blend g.well d a) (g.dividend b d a)
  selector {ε x : ℝ} (hx : 0 < x) (hε : 0 < ε) :
      ∃ f t k, g.Voucher v r C ε x f t k

variable {Z' : Type*} (g' : Arcade D S Z')

/-- Porting sales launch to another site via stance and transfer of credits. -/
structure Transfer (r : ℝ) (π : Z' → Z) (s : ℝ) : Prop where
  μ : g'.μ = g.μ
  vol : g'.vol = g.vol
  scale : g'.scale = s * g.scale
  gross : g'.gross = s * g.gross
  nonneg : 0 ≤ s
  wells (p U) (hok : v.Ok p U) {d} (hd : Allows (R := R) r d) :
    g'.well (v.well p U d) = g.well (v.well p U d) ∘ π
  earn {x f e} : 0 < x → g.earns x f e → g'.earns x (f ∘ π) (s*e)

variable {g v g'} {I : Type} [Fintype I] {r κ C s ε x t k : ℝ} {π : Z' → Z}


namespace Transfer
variable (h : g.Transfer v g' r π s)
include h

lemma blend {b : v.Batch I} (hb : b.Valid) (d a : I → ℝ)
    (hd : ∀ i, Allows (R := R) r (d i)) :
    b.blend g'.well d a = b.blend g.well d a ∘ π := by
  funext z
  rw [Function.comp_apply, b.blend_apply, b.blend_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Avenue.Batch.basin, h.wells _ _ (hb.ok i) (hd i)]; rfl

lemma dividend {b : v.Batch I} (d a : I → ℝ) :
    g'.dividend b d a = s * g.dividend b d a := by
  unfold Arcade.dividend
  rw [h.μ,h.vol,h.scale,mul_assoc]

omit [Fintype I] in
lemma goal {b : v.Batch I} (d a : ℝ) :
    g'.goal b C ε x d a = s * g.goal b C ε x d a := by
  unfold Arcade.goal
  rw [h.μ,h.gross]; ring

lemma offers {f} (hx : 0 < x) : g.Offers x f → g'.Offers x (f ∘ π)
  | ⟨_,e⟩ => ⟨_,h.earn hx e⟩

omit h in
private lemma notes {d : ℝ} (ht : t ≤ r) (hd : Allows (R := R) (t/4) d) :
    Allows (R := R) r (3*d) ∧ Allows (R := R) r (4*d) := by
  obtain ⟨⟨q,rfl⟩,hd,hd'⟩ := hd
  refine ⟨⟨⟨3*q,?_⟩, by positivity, by linarith⟩,⟨⟨4*q,?_⟩, by positivity, by linarith⟩⟩
  all_goals push_cast; rw [mul_assoc]

lemma voucher {f} (hx : 0 < x) (w : g.Voucher v r C ε x f t k) :
    g'.Voucher v r C ε x (f ∘ π) t k where
  small _ := w.small _
  cap := w.cap
  bound := w.bound
  slope := w.slope
  offers := h.offers hx w.offers
  blend hb _ _ hd := by
    rw [h.blend hb _ _ (fun i => (hd i).1)]
    exact h.offers hx (w.blend hb hd)
  profit hb _ _ hd ha := by
    obtain ⟨e₃,e₄,z,w',p⟩ := w.profit hb hd ha
    obtain ⟨d₃,d₄⟩ := notes w.bound hd
    unfold Avenue.Batch.all
    rw [h.blend hb _ _ (fun _ => d₃),h.blend hb _ _ (fun _ => d₄),h.goal]
    refine ⟨_, _,h.earn hx z,h.earn hx w',?_⟩
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left p h.nonneg

lemma prize (p : g.Prize v r κ C) : g'.Prize v r κ C where
  valid := p.valid
  depth := p.depth
  slope := p.slope
  loss := p.loss
  pack hb _ hx _ _ hd := by
    rw [h.blend hb _ _ (fun i => (hd i).1),h.dividend]
    exact h.earn hx (p.pack hb hx hd)
  selector hx hε := by
    obtain ⟨_,_,_,w⟩ := p.selector hx hε
    exact ⟨_,_,_,h.voucher hx w⟩

end Transfer
end Arcade
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
