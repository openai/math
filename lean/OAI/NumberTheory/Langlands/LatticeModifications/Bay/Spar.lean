module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Curve
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Mast

/-!
# Rendering chord prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Worth Supply Custodian PIT

variable {F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {p : Nat.Primes} {S : FieldSetup F} {l : S.Scope p} {H : Fleet R p}
  [Serre.Available.{0}]

def cut {X : Type*} (f : X → ℝ) (h : ℝ) := fun x => f x - h

structure Spar (H : Fleet R p) (l : S.Scope p) : Prop where
  arc {d : Bus H l} {A : Badges} {s : Spire l} {air : Airspace s}
      {X : Type} {site : ∀ i, d.r.poses A i → X} {z : A.slots}
      {sat held} {r t u β γ c : ℝ} {f g h : X → ℝ}
      (v : d.box.valid A) (sub : A ⊆ d.mask)
      (valid : air.Valid) (slot : ∀ i, OnSlot s sat held (site i) z)
      (hr : 0 ≤ r) (rt : r < t) (hu : u ∈ Set.Ioo 0 1)
      (hf : Gold c f) (hg : Gold c g) (hh : Gold c h)
      (mast : Mast s sat held r t u f (cut g β) (cut h γ)) :
    let pay x := (d.box.surface A v).Covers x (d.r.Home d.U A)
    ∀ x, pay x (d.headline site f) → pay x (cut (d.headline site g) β) →
      pay x (cut (d.headline site h) γ)

lemma Spar.bends (h : Spar H l) : Bends H l := by
  constructor
  intro d A s air X site z sat held base active j T fee v sub valid canal slot
  obtain ⟨c,-,hc⟩ := canal.bounded
  change ∀ t ∈ Set.Icc 0 T, Gold c (fee t) at hc
  constructor
  · intro t ht hle x _
    apply le_of_tendsto_of_tendsto' ((hc 0 ⟨le_rfl,ht.trans hle⟩).tendsto site x)
      ((hc t ⟨ht,hle⟩).tendsto site x)
    intro e
    exact canal.baseline ⟨ht,hle⟩ _
  · intro r m t hr rm mt ht a ha x
    let u := (m-r)/(t-r)
    have den := sub_pos.mpr (rm.trans mt)
    have hu : u ∈ Set.Ioo 0 1 :=
      ⟨div_pos (sub_pos.mpr rm) den,(div_lt_one den).mpr (by linarith)⟩
    have eq : mid u r t = m := by
      unfold mid
      have : u*(t-r) = m-r := div_mul_cancel₀ _ den.ne'
      linarith
    have mast := canal.mast hr (rm.trans mt) ht hu ha
    rw [eq] at mast
    exact h.arc v sub valid slot hr (rm.trans mt) hu
      (hc r ⟨hr,(rm.trans mt).le.trans ht⟩) (hc t ⟨hr.trans (rm.trans mt).le,ht⟩)
      (hc m ⟨hr.trans rm.le, mt.le.trans ht⟩) mast x

def Fork {X : Type} (s : Spire l) (sat : X → s.q.Pair) (held : X → X → Prop)
    (f g h : X → ℝ) : Prop :=
  h ≤ f ⊔ g ∨
    ∃ r t u, 0 ≤ r ∧ r < t ∧ u ∈ Set.Ioo 0 1 ∧
      (Mast s sat held r t u f g h ∨ Mast s sat held r t u g f h)

omit [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] in
lemma fork_yew {s : Spire l} {side : Bool} {a : Mask S} {f : s.q.Pair → ℝ} (hf : 0 ≤ f)
    {x y u v t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Set.Icc 0 1) :
    let k := yew s side a f
    Fork s (atSide (!side)) (fun x y => atSide side x = atSide side y)
      (k x u) (k y v) (k (mid t x y) (mid t u v)) := by
  dsimp only
  rcases ht.1.eq_or_lt with rfl|tp
  · left
    simp only [mid, sub_zero, one_mul, zero_mul, add_zero]
    exact le_sup_left
  rcases ht.2.eq_or_lt with rfl|tq
  · left
    simp only [mid, sub_self, zero_mul, one_mul, zero_add]
    exact le_sup_right
  rcases lt_trichotomy x y with lt|rfl|lt
  · exact Or.inr ⟨_,_,_,hx,lt,⟨tp,tq⟩, Or.inl (yew_mast hf hx lt ⟨tp,tq⟩ _ _)⟩
  · left
    rw [show mid t x x = x by unfold mid; ring]
    rcases le_max_iff.mp (mid_max u v ht) with h|h
    · exact le_sup_of_le_left fun _ => add_le_add le_rfl h
    · exact le_sup_of_le_right fun _ => add_le_add le_rfl h
  · have eq a b : mid t a b = mid (1-t) b a := by unfold mid; ring
    rw [eq x y,eq u v]
    have ts : 1-t ∈ Set.Ioo 0 1 := ⟨by linarith,by linarith⟩
    exact Or.inr ⟨_,_,_,hy,lt,ts, Or.inr (yew_mast hf hy lt ts _ _)⟩

omit [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] in
lemma cut_zero {X : Type*} (f : X → ℝ) : cut f 0 = f := funext fun _ => sub_zero _

lemma Tide.pays_fork {s : Spire l} {air : Airspace s}
    {d : Bus H l} {A : Badges} {X : Type} {site : ∀ i, d.r.poses A i → X}
    {gear : d.I → Mirror.Gear} {b : Books gear} {k : d.Train gear b}
    {c : ℝ} {f g h : X → ℝ} {z : A.slots} {sat held}
    (w : Tide site k c)
    (spar : Spar H l) (valid : air.Valid) (slot : ∀ i, OnSlot s sat held (site i) z)
    (hf : Gold c f) (hg : Gold c g) (hh : Gold c h) (fork : Fork s sat held f g h) :
    w.Pays (f ⊔ g) h := by
  have fg := hf.sup hg
  rcases fork with le|⟨r,t,u,hr,rt,hu,fork⟩
  · exact w.pays_of_ge fg hh le
  have step {i j}
      (hi : Gold c i) (hj : Gold c j) (pi : w.Pays (f ⊔ g) i) (pj : w.Pays (f ⊔ g) j)
      (mast : Mast s sat held r t u i j h) : w.Pays (f ⊔ g) h := by
    have move := spar.arc (β := 0) (γ := 0) w.valid w.sub valid slot hr rt hu hi hj hh
    simp only [cut_zero] at move
    exact move mast _ pi pj
  have pf := w.pays_of_ge fg hf le_sup_left
  have pg := w.pays_of_ge fg hg le_sup_right
  exact fork.elim (step hf hg pf pg) (step hg hf pg pf)

variable {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {M : Machine I} {q : Lamps M} {h : Holders q}
  {b : Books h.gears} {P : Parade H t b}
  {s : Spire l} {air : Airspace s}
  {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair}

lemma Spar.yewLaw (spar : Spar H l) (bas : Bases H l)
    (g : P.Display r D z) (valid : air.Valid) : YewLaw r D z := by
  intro side a f hf x y u v t hx hy hu hv ht k A
  let B := k (mid t x y) (mid t u v)
  have h₁ : SmallFee (k x u) := yew_small hf x hu
  have h₂ : SmallFee (k y v) := yew_small hf y hv
  have h₃ : SmallFee B := yew_small hf _ (add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) hu) (mul_nonneg ht.1 hv))
  obtain ⟨c,hc,hc'⟩ := ((h₁.sup h₂).sup h₃).bound
  have g₁ : Gold c (k x u) :=
    fun x => ⟨h₁.nonneg _, le_of_max_le_left (le_of_max_le_left (hc' x))⟩
  have g₂ : Gold c (k y v) :=
    fun x => ⟨h₂.nonneg _, le_of_max_le_right (le_of_max_le_left (hc' x))⟩
  have g₃ : Gold c B := fun x => ⟨h₃.nonneg _, le_of_max_le_right (hc' x)⟩
  filter_upwards [tide bas g.prints g.ready hc] with i hi α hα
  obtain ⟨o,e,w⟩ := hi α hα
  rw [g.prints.reg_day o hα]
  exact w.gain_sup_zero (g₁.sup g₂) g₃ (w.pays_fork spar valid
    (fun _ => onSlot_both g.stays e valid.sane.diff side)
    g₁ g₂ g₃ (fork_yew hf.nonneg hx hy ht))

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
