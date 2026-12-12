
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Inner
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.ReynoldsEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoarsePartition

/-!
# Rotating with spectator

Step cost, residual estimate with spectator, and inputs for the
rotation estimates with low and high tails.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Pool Cube Filter Arena Hush ThermalShift StateSpace OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Equiv
open scoped Alphabet

namespace Pool

variable [Digit] {A : Arena} {X Y : Type} [Alphabet X] [Alphabet Y]

lemma sections {K M : Type} (k : Y × X → K) (m : Y × X → M) {r : ℝ}
    (hk : Refines k Prod.fst)
    (h : ∀ y, due (fun x => k (y,x)) (fun x => m (y,x)) ≤ r) :
    due k m ≤ r := by
  refine (due_anti (w := k ⊔ᵣ Prod.fst) ?_ _).trans ?_
  · intro a b e
    exact Prod.ext e (hk e)
  rw [due, unif_prod]
  change ((unif Y).addVar (fun _ => unif X)).CE _ _ ≤ r
  rw [Law.CE_eq_avg_CE, Law.map_fst_addVar]
  apply Law.avg_le
  intro y hy
  rw [Law.cond_addVar _ _ hy, Law.CE_map]
  exact h y

/-- Reading equalities at a fixed pool value. -/
lemma at_eye {K M S T : Type} (k : X → K) (m : X → M)
    (s : X → S) (u : X → T) (a : Refines k s)
    (b : ∀ x y, k x = k y → u x = u y → m x = m y) :
    due k m ≤ due s u :=
  (due_mono b).trans (due_anti a _)

def preturn [AddCommGroup X] (p : Perm X) (v : X) : Perm X :=
  (Equiv.addRight (-v)).trans p

omit [Alphabet X] in
lemma poolTurn_key [AddCommGroup X] (u : ℝ) (p : Perm X) (x : A X) (s : Y → X) :
    poolTurn u p x s =
      run (byKey (fun y => preturn p (s y))) (A.anchor Y u ⊠ x) := by
  rw [poolTurn, ← run_trans]
  refine congrArg (fun e => run e _) (Equiv.ext fun a => Prod.ext rfl ?_)
  exact congrArg p (sub_eq_add_neg a.2 _)

variable {I : Type} [Fintype I] {n : ℕ}

def floorRead (x : box I n) := fun i => ⌊x.xy i⌋

omit [Fintype I] in
lemma through_floor (x y : box I n) :
    through 0 x = through 0 y ↔ floorRead x = floorRead y := by
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  simpa [blocks, floorRead] using
    (eq_through (k := 0) (by omega) (by omega) x y i).symm

lemma step_reading (t : Therm) :
    (radial (ι := I) n).step A t 0 = reading A t (through 0) := by
  rw [(CuspComparison.Straddles.radial' (Nat.zero_le n)).step]
  exact CuspComparison.reread_congr t.le
    (fun {x y} => (through_floor x y).mpr) (fun {x y} => (through_floor x y).mp)

lemma close_move [Arena.Facts] {S : Type} (t : Therm)
    (f : X → S) (p : Perm X) {r : ℝ}
    (h : due f (fun x => f (p x)) ≤ r) :
    dist (run p (reading A t f)) (reading A t f) ≤ 2 * t.width * √r := by
  have := t.width_nonneg
  exact (reading_toll ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity))

lemma through_due (I : Type) [Fintype I] (K L : ℝ) (i : ℕ) :
    ∀ᶠ n in atTop, ∀ {g : Matrix I I ℝ} {p : Perm (box I n)},
      L2Bound L g → Implements K g p →
      due (through 0) (fun x => through i (p x)) ≤
        Nat.card I * cloud L i := by
  filter_upwards [outer I K L i] with n hn g p hl hp
  obtain ⟨s,f,tr⟩ := hp.2.2
  exact (hn hl tr).due_new

end Pool

theorem StateSpace.StepMotion.of_prerequisites [Arena.Facts] [CodeFacts] : StateSpace.StepMotion := by
  constructor
  · intro _ L
    refine ⟨cloud L 0 + 1, by have := cloud_pos L 0; positivity, ?_⟩
    rintro I _ _ g det hl p ⟨K,h⟩ ε he
    obtain ⟨J,hj⟩ := pooled I K
    filter_upwards [powder I J L he] with n hn Y _ s
    choose f low good using fun y => hn hl (hj det (h n) (-s y))
    refine ⟨fun a => f a.1 a.2, ?_, fun y x => ?_⟩
    · let old (a : Y × box I n) := (a.1, floorRead a.2)
      refine Eq.trans_le (due_eq old (fun a => f a.1 a.2)).symm ?_
      refine sections _ _ (fun {_ _} e => by have h := congrArg Prod.fst e; exact h) (fun y => ?_)
      exact (due_anti (k := fun x => old (y,x))
        (fun {x z} e => (through_floor x z).mpr (congrArg Prod.snd e)) _).trans (low y)
    · rw [sub_eq_add_neg x]
      exact good y x
  · intro _ L
    refine ⟨2 * √(cloud L 0), by have := cloud_pos L 0; positivity, ?_⟩
    rintro I _ _ g det hl p ⟨K,h⟩
    obtain ⟨J,hj⟩ := pooled I K
    filter_upwards [through_due I K L 0, through_due I J L 0] with n hn hn' A _ _ t
    rw [step_reading,
      show 2 * √(cloud L 0) * t.width * √(Nat.card I) =
        2 * t.width * √(Nat.card I * cloud L 0) from by
          rw [Real.sqrt_mul (by positivity)]; ring]
    dsimp only
    refine ⟨close_move _ _ _ (by simpa using hn hl (h n)), ?_⟩
    intro Y _ s
    rw [poolTurn_key, reading_hot, reading_pack]
    apply close_move
    refine sections _ _ (fun {_ _} e => by have h := congrArg Prod.fst e; exact h) (fun y => ?_)
    have g := hn' hl (hj det (h n) (-s y))
    rw [Nat.cast_zero] at g
    refine le_trans (at_eye _ _ _ _ ?_ ?_) g
    · intro a b h
      exact (Prod.ext_iff.mp h).2
    · intro _ _ _ e
      exact Prod.ext rfl e

namespace Pool

variable [Digit] {A : Arena}
  {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]

/-- Insert spectator, then append a fresh wire. -/
def feed (b : ℝ) (y : A (Y × X)) : A (Y × (X × Z)) :=
  run (prodAssoc ..) (y ⊠ A.anchor Z b)

def wing (p : Perm (X × Z)) : Perm (Y × (X × Z)) :=
  (Equiv.refl Y).prodCongr p

open OAI.NumberTheory.Transcendence.Schanuel.CAT

omit [Alphabet X] [Alphabet Y] in
lemma feedCost (b : ℝ) (test : Perm (X × Z)) :
    let f := fun y : A (Y × X) => toll (feed b y) (wing test)
    Fee 2 f ∧ ∀ d, DiskClosed {z | f z ≤ d} := by
  have i : Isometry (feed b : A (Y × X) → A (Y × (X × Z))) :=
    (isometry_run _).comp (isometry_pack_right _)
  have w : WMap (feed b : A (Y × X) → A (Y × (X × Z))) :=
    (PreservesInterpolation.wMap_run _).comp (StateCross.wMap_right PreservesInterpolation.wMap_pack _)
  have i' := (isometry_run (wing test)).comp i
  have w' := (PreservesInterpolation.wMap_run (wing test)).comp w
  exact ⟨fee_two i' i w' w, DiskClosed.two i' i w' w⟩

variable [AddCommGroup X]

omit [Alphabet X] in
lemma prePass {S : Set (A X)} {x : A X} (hx : x ∈ diskHull S)
    (p : Perm X) (test : Perm (X × Z)) (u b : ℝ) (s : Y → X) {d : ℝ}
    (h : ∀ y ∈ S, toll (feed b (poolTurn u p y s)) (wing test) ≤ d) :
    toll (feed b (poolTurn u p x s)) (wing test) ≤ d := by
  have bound := (feedCost (A := A) (Y := Y) b test).2 d
  let turn (z : A X) := poolTurn u p z s
  have i : Isometry turn :=
    (isometry_run _).comp ((isometry_run _).comp (isometry_pack_left _))
  have w : WMap turn :=
    (PreservesInterpolation.wMap_run _).comp ((PreservesInterpolation.wMap_run _).comp (StateCross.wMap_left PreservesInterpolation.wMap_pack _))
  exact (bound.preimage i w).hull h hx

lemma pass [A.FlagInterpolation] [A.Fold] [PoolPass] {S : Set (A X)} {x : A X}
    (hx : x ∈ diskHull S)
    (p : Perm X) (test : Perm (X × Z)) (u b : ℝ) {d : ℝ}
    (h : ∀ y ∈ S, ∀ (Y : Type) [Alphabet Y] (s : Y → X),
      toll (feed b (poolTurn u p y s)) (wing test) ≤ d) :
    toll (run p (reynolds u x) ⊠ A.anchor Z b) test ≤ d := by
  refine PoolPass.pass_fee u p x (fun y => toll (y ⊠ A.anchor Z b) test) 2 ?_
  intro Y _
  refine ⟨fun y => toll (feed b y) (wing test), (feedCost b test).1, ?_, ?_⟩
  · intro z
    dsimp only [toll, feed, wing]
    rw [show run (prodAssoc ..) ((A.anchor Y u ⊠ z) ⊠ A.anchor Z b) = _ from run_assoc ..,
      run_prod, A.run_anchor, dist_pack_left]
  · exact fun s => prePass hx _ _ _ _ s (fun y hy => h y hy Y s)

/-- Paying through the appropriate conditional entropy. -/
lemma feed_price [Arena.Facts] {t : Therm}
    (p : Perm X) (test : Perm (X × Z)) (b : ℝ)
    {M N : Type} (f : X → M) (g : Z → N) (s : Y → X)
    (hg : A.anchor Z b = reading A t g)
    {δ : ℝ}
    (h : ∀ y,
      let obs (a : X × Z) := (f ((preturn p (s y)).symm a.1), g a.2)
      due obs (fun a => obs (test a)) ≤ δ) :
    toll (feed b (poolTurn t.u p (reading A t f) s)) (wing test) ≤
      2 * t.width * √δ := by
  rw [poolTurn_key, reading_hot, reading_pack, reading_run, feed, hg,
    reading_pack, reading_run]
  apply close_move
  refine sections _ _ ?_ (fun y => le_trans (at_eye _ _ _ _ ?_ ?_) (h y))
  · intro a b e
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp e).1).1
  · intro a b e
    exact Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp e).1).2 (Prod.ext_iff.mp e).2
  · intro a b _ e
    exact Prod.ext (Prod.ext rfl (Prod.ext_iff.mp e).1) (Prod.ext_iff.mp e).2

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {n R : ℕ} {V : κ → Type} (hh : (Region.dark R).all ι ≤ radial n)
  (F : (j : κ) → innerLabels ι R → V j)

/-- Entropy cost for the low swap test at a fixed spectator value. -/
lemma low_fee (p : Perm (box (κ × ι) n)) (i : ℕ)
    {a : Bond} {C exc : ℝ}
    (h : ∀ {Ω : Type} {μ : Law Ω} {x x'}, Paired p (cutoff R i) μ x x' →
          FineTest a C 0 0 exc R i μ x x') :
    let s := (radial (ι := κ × ι) n).cut (fun _ => cutoff R i)
    due (fun z => (readings hh F (p.symm z.1), ()))
      (fun z => (readings hh F (p.symm (rinse s z).1), ())) ≤
        Nat.card κ * a.fee i := by
  intro s
  let Z := Labels ((radial (ι := κ × ι) n).low (fun _ => cutoff R i))
  let x (z : box (κ × ι) n × Z) := p.symm z.1
  have fairX : Fair x := fair_fst.then (fair _)
  have hp : Paired p (cutoff R i) (unif _) x (fun z => x (rinse s z)) :=
    ⟨fairX, (fair _).then fairX, fun z => by
      simp only [x, apply_symm_apply]
      exact (rinse_keep ..).symm⟩
  refine le_trans (at_eye _ _ (fun z => readings hh F (x z))
    (fun z => readings hh F (x (rinse s z))) (fun {_ _} e => (Prod.ext_iff.mp e).1)
    (fun _ _ _ e => Prod.ext e rfl)) ?_
  rw [due_eq]
  exact ((h hp).conditional _ hh F).trans_eq (add_zero _)

/-- Cost for the high shear test is controlled by the information
missing about high digits. -/
lemma high_fee (p : Perm (box (κ × ι) n)) (i : ℕ) :
    let s := (radial (ι := κ × ι) n).cut (fun _ => (i:ℤ))
    let obs := fun z : box (κ × ι) n × Labels ((radial n).high (fun _ : κ × ι => (i:ℤ))) =>
      (readings hh F (p.symm z.1), z.2)
    due obs (fun z => obs (mistHigh s z)) ≤
      due (through 0) (fun x => through i (p x)) := by
  intro s obs
  rw [← due_equiv p.symm (through 0), ← due_fst
    (Labels ((radial n).high (fun _ : κ × ι => (i:ℤ)))) (fun x => through 0 (p.symm x))]
  simp only [apply_symm_apply]
  exact at_eye _ _ _ _ (fun {_ _} e => read_head hh F (Prod.ext_iff.mp e).1)
    (fun x y e h => Prod.ext (Prod.ext_iff.mp e).1
      (show x.2 - through i x.1 = y.2 - through i y.1 from
        congrArg₂ _ (Prod.ext_iff.mp e).2 h))

def chorus (A : Arena) (t : Therm) (κ : Type) [Fintype κ]
    (h : (Region.dark R).all ι ≤ radial n) : Set (A (box (κ × ι) n)) :=
  {x | ∃ (V : κ → Type) (F : (j : κ) → innerLabels ι R → V j), x = reading A t (readings h F)}

open Bond

/-- Two output tests. -/
def tests (t : Therm) (R i : ℕ) (x : A (box (κ × ι) n)) (d : ℝ) : Prop :=
  let B := radial (ι := κ × ι) n
  toll (x ⊠ A.anchor _ t.l) (rinse (B.cut (fun _ => cutoff R i))) ≤ d ∧
  toll (x ⊠ A.anchor _ t.u) (mistHigh (B.cut (fun _ => i))) ≤ d

lemma preLayers (ι : Type) [Fintype ι] [DecidableEq ι] (w : ℝ)
    [CodeLaw] [Arena.Facts] :
    ∃ a : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ (R i : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
        (g : Matrix (κ × ι) (κ × ι) ℝ) (_ : star g * g = 1) {p} (_ : BatchCode g p),
      ∀ᶠ n in atTop,
        ∀ h : (Region.dark R).all ι ≤ radial n,
          ∀ x ∈ diskHull (chorus A t κ h),
            ∀ (Y : Type) [Alphabet Y] (s : Y → box (κ × ι) n),
              let v := poolTurn t.u (p n) x s
              let B := radial (ι := κ × ι) n
              let d := √(Nat.card κ) * a.fee i
              toll (feed t.l v) (wing (rinse (B.cut (fun _ => cutoff R i)))) ≤ d ∧
              toll (feed t.u v) (wing (mistHigh (B.cut (fun _ => i)))) ≤ d := by
  obtain ⟨l,C,_,lo⟩ := fine ι 0
  have dl : Decays (fun i => 2 * w * √(l.fee i)) :=
    l.decay_fee.sqrt.const_mul _
  have dh : Decays (fun i => 2 * w * √(Nat.card ι * cloud 1 i)) :=
    ((news_decay _).const_mul _).sqrt.const_mul _
  obtain ⟨a,la,ha⟩ := (dl.major.and dh.major).exists
  refine ⟨a, ?_⟩
  rintro A _ _ t tw R i κ _ _ g ort p ⟨K,hp⟩
  obtain ⟨J,hj⟩ := pooled (κ × ι) K
  obtain ⟨b,hb⟩ := lo κ J
  filter_upwards [hb R i 0 le_rfl, through_due (κ × ι) J 1 i] with n lower higher h x hx Y _ s
  have core (v) : Implements J g (preturn (p n) v) := hj (orth_det ort) (hp n) _
  have major (z : ℝ) (hz : 2 * w * √z ≤ a.fee i) :
      2 * t.width * √(Nat.card κ * z) ≤ √(Nat.card κ) * a.fee i := by
    rw [Real.sqrt_mul (by positivity)]
    linear_combination √(Nat.card κ) * hz + 2 * √(Nat.card κ) * √z * tw
  constructor
  · apply prePass hx
    rintro _ ⟨V,F,rfl⟩
    refine le_trans (feed_price _ _ _ _ (fun _ => ()) s ?_ ?_) (major _ (la i))
    · exact (CuspComparison.reread_const t.le ()).symm
    · intro y
      obtain ⟨_,_,tr⟩ := (core (s y)).2.2
      exact low_fee h F _ i (lower.2 ort tr)
  · apply prePass hx
    rintro _ ⟨V,F,rfl⟩
    refine le_trans (feed_price _ _ _ _ id s reading_hot ?_) (major _ (ha i))
    intro y
    refine ((high_fee h F _ i).trans (higher (orth_l2 ort) (core (s y)))).trans_eq ?_
    rw [Nat.card_prod, Nat.cast_mul, mul_assoc]

lemma layers (ι : Type) [Fintype ι] [DecidableEq ι] (w : ℝ)
    [CodeLaw] [PoolPass] [Arena.Facts] :
    ∃ a : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ (R i : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
        (g : Matrix (κ × ι) (κ × ι) ℝ) (_ : star g * g = 1) {p} (_ : BatchCode g p),
      ∀ᶠ n in atTop,
        ∀ h : (Region.dark R).all ι ≤ radial n,
          ∀ x ∈ diskHull (chorus A t κ h),
            tests t R i (run (p n) (reynolds t.u x)) (√(Nat.card κ) * a.fee i) := by
  obtain ⟨a,est⟩ := preLayers ι w
  refine ⟨a, ?_⟩
  intro A _ _ t tw R i κ _ _ g ort p hp
  filter_upwards [est (A := A) tw R i κ g ort hp] with n h
  intro e x hx
  constructor
  · exact pass hx _ _ _ _ (fun y hy Y _ s => (h e y (subset_diskHull _ hy) Y s).1)
  · exact pass hx _ _ _ _ (fun y hy Y _ s => (h e y (subset_diskHull _ hy) Y s).2)

end Pool
end OAI.NumberTheory.Transcendence.PeriodBounds
