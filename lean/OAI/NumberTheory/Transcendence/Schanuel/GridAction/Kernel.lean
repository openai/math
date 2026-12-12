module

public import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Auxiliary

/-!
# Vanishing cost for identity differentials

Permutations with identity differential have vanishing cost. Auxiliary
labels may vary if the permutation and its inverse preserve displacements
and agreement of the observed coordinates germwise.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Circuit Microstates StateSpace Filter
open scoped Topology

variable {ι : Type}

/-- Extend gate with a permutation of new labels controlled by old input. -/
def tailGate {X Y Z : Type} (p : Equiv.Perm (X × Y))
    (q : X × Y → Equiv.Perm Z) : Equiv.Perm (X × Y × Z) :=
  (Equiv.prodAssoc ..).symm.trans ((p.prodShear q).trans (Equiv.prodAssoc ..))

lemma tailGate_apply {X Y Z : Type} (p : Equiv.Perm (X × Y))
    (q : X × Y → Equiv.Perm Z) (a : X × Y × Z) :
    tailGate p q a =
      ((p (a.1,a.2.1)).1, (p (a.1,a.2.1)).2, q (a.1,a.2.1) a.2.2) := rfl

def jump {n : ℕ} {Y : Type} (p : Equiv.Perm (Deck ι n × Y))
    (a : Deck ι n × Y) : GridPoint ι :=
  raw (p a).1 - raw a.1

lemma post_jump {n : ℕ} {Y : Type} (p : Equiv.Perm (Deck ι n × Y))
    (a : Deck ι n × Y) :
    post (n+n) (jump p a) = (p a).1 - a.1 := by
  rw [jump, map_sub, post_raw, post_raw]

/-- Mask label: a cold small block and a hot full deck. -/
abbrev Masks (ι : Type) (t : ℕ → ℕ) (n : ℕ) :=
  ComplexDigits (n-t n) ι × Deck ι n

/-- Combined offset. -/
def offset {t : ℕ → ℕ} {n} (a : Masks ι t n) : Deck ι n :=
  tiny n (t n) ι a.1 + a.2

section

variable {t : ℕ → ℕ} {n : ℕ}

/-- Permute masks to absorb a jump `g`, given a hint `k` to its value. -/
def maskPerm (g k : GridPoint ι) : Equiv.Perm (Masks ι t n) :=
  let e := Equiv.addRight (post (n-t n) (g - k))
  e.prodShear fun b =>
    Equiv.addRight (post (n+n) (g + raw b - raw (e b)))

lemma maskPerm_fst (g k : GridPoint ι) (m : Masks ι t n) :
    (maskPerm g k m).1 = m.1 + post (n-t n) (g - k) := rfl

lemma maskPerm_snd (g k : GridPoint ι) (m : Masks ι t n) :
    (maskPerm g k m).2 = m.2 + post (n+n) (g + raw m.1 - raw (maskPerm g k m).1) := rfl

lemma offset_maskPerm (g k : GridPoint ι) (m : Masks ι t n) :
    offset (maskPerm g k m) = offset m + post (n+n) g := by
  rw [offset, maskPerm_snd, map_sub, map_add, tiny_post, tiny_post, offset]
  abel

end

variable [Finite ι]

lemma maskPerm_germ {X : ℕ → Type} [∀ n, Alphabet (X n)]
    {t r : ℕ → ℕ} (hr : SmallBoundary (fun n => n-t n) r)
    (g k : ∀ n, X n → GridPoint ι)
    (fits : ∀ᶠ n in gridFilter, ∀ a, Fits (r n) (g n a - k n a))
    (m m' : ∀ n, X n → Masks ι t n) (hm : ∀ n, Fair (m n)) (hm' : ∀ n, Fair (m' n))
    (eqn : ∀ n a, m' n a = maskPerm (g n a) (k n a) (m n a)) :
    ∀ᶠ v in germ X, Same (both k v) → Same (both (fun n a => (m n a).2) v) →
      Same (both (fun n a => (m' n a).2) v) := by
  filter_upwards [zone_wrap hr (f := fun n a => (m' n a).1) (g := fun n a => (m n a).1)
    (.of_forall fun _ => Fair.fst.comp (hm' _))
    (.of_forall fun _ => Fair.fst.comp (hm _))]
    with v w h k2
  unfold Same
  filter_upwards [w, fits, h, k2] with n wn fn hn kn
  simp only [both] at hn kn ⊢
  have i a : post (n-t n) (g n a - k n a) = (m' n a).1 - (m n a).1 := by
    rw [eqn, maskPerm_fst, add_sub_cancel_left]
  specialize wn _ _ (fn _) (fn _) (i _) (i _)
  have s a : (m' n a).2 = (m n a).2 + post (n+n)
      (k n a - (raw (m' n a).1 - raw (m n a).1 - (g n a - k n a))) := by
    rw [eqn, maskPerm_snd]
    exact congrArg (fun z => (m n a).2 + post (n+n) z) (by abel)
  rw [s, s (v.2 n), wn, hn, kn]

variable {d : Microstates} {x : d.Series ι}

lemma vanishingCost_mask {t} (ht : Probe t) (hx : d.Fine x) :
    VanishingCost (fun n => x n ⊠ fresh d (Prod.snd : Masks ι t n → _))
      (fun _ => subtract offset) := by
  have c (n) : fresh d (Prod.snd : Masks ι t n → _) =
      d.cold _ ⊠ d.hot _ :=
    (fresh_right d id).trans (congrArg _ (fresh_id d))
  simp only [c]
  have b := (vanishingCost_onXY x _ (fun n => d.hot (Deck ι n)) _).mpr (vanishingCost_tiny hx ht)
  have y := (vanishingCost_onXZ x (fun n => d.cold (ComplexDigits (n-t n) ι)) _ _).mpr
    (vanishingCost_hot hx (fun _ => id))
  refine (b.trans y).of_eq ?_
  intro n a
  refine Prod.ext ?_ rfl
  exact sub_sub _ _ _

namespace HasAuxDifferential

variable {Y U : ℕ → Type} [∀ n, Alphabet (Y n)]
    {u : ∀ n, Y n → U n}
    {p : ∀ n, Equiv.Perm (AuxGrid ι Y n)}

lemma jump_hint (h : HasAuxDifferential u p id) :
    ∃ t r, ∃ k : ∀ n, AuxGrid ι Y n → GridPoint ι,
      Probe t ∧ SmallBoundary (fun n => n-t n) r ∧
      (∀ᶠ n in gridFilter, ∀ a, Fits (r n) (jump (p n) a - k n a)) ∧
      ∀ᶠ v in germ (AuxGrid ι Y), ∀ w, AuxDelta u v w → Same (both k v) := by
  have step : ∀ᶠ v in germ (AuxGrid ι Y), Same (both (fun n a => u n a.2) v) →
      ∀ w, Delta (both (fun _ => Prod.fst) v) w →
        Tendsto (fun n => phys n (jump (p n) (v.1 n) - jump (p n) (v.2 n))) gridFilter (𝓝 0) := by
    filter_upwards [h] with v hv i w dv
    have dw := (hv w ⟨i,dv⟩).deck
    convert Tendsto.sub dw dv using 2
    · rw [← map_sub]
      apply congrArg (phys _)
      simp only [jump, gap, both]
      abel
    · simp
  obtain ⟨t,r,k,ht,hr,fits,m⟩ := hint (fun _ => Prod.fst) (fun _ => .fst) _ _ step
  exact ⟨t,r,k,ht,hr,fits,m.mono fun _ i w dw => i dw.hot w dw.deck⟩

/-- Main masking lemma. -/
lemma cheap [Reading] (hx : d.Fine x)
    (h : HasAuxDifferential u p id) (hi : HasAuxDifferential u (fun n => (p n).symm) id) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  obtain ⟨t,r,k,ht,hr,fits,agree⟩ := h.jump_hint
  -- Append masks
  let z n := (Prod.snd : Masks ι t n → Deck ι n)
  let Y' n := Y n × Masks ι t n
  let u' n := Prod.map (u n) (z n)
  let q (n) : Equiv.Perm (AuxGrid ι Y' n) :=
    tailGate (p n) (fun a => maskPerm (jump (p n) a) (k n a))
  let π (n) (a : AuxGrid ι Y' n) := (a.1,a.2.1)
  let m (n) (a : AuxGrid ι Y' n) := a.2.2
  -- The proxy gate changes masks in addition to p
  have hq : HasAuxDifferential u' q id := by
    have fairπ n : Fair (π n) := by
      change Fair (fun a => ((Equiv.prodAssoc ..).symm a).1)
      exact Fair.fst.comp (.equivalence _)
    have fairM n : Fair (m n) := by
      change Fair (fun a => ((Equiv.prodAssoc ..).symm a).2)
      exact Fair.snd.comp (.equivalence _)
    have maskPerm_safe := maskPerm_germ hr (fun n a => jump (p n) (π n a))
      (fun n a => k n (π n a)) (fits.mono fun _ e a => e _)
      m (fun n a => m n (q n a)) fairM (fun n => (fairM n).comp (.equivalence _))
      (fun _ _ => rfl)
    unfold HasAuxDifferential
    filter_upwards [germ_pull π fairπ h, germ_pull π fairπ agree, maskPerm_safe]
      with v hv av sv w dw
    have dwπ : AuxDelta u (both π v) w :=
      ⟨dw.hot.both (fun _ => Prod.fst), dw.deck⟩
    specialize hv w dwπ
    specialize sv (av w dwπ) (dw.hot.both (fun _ => Prod.snd))
    exact ⟨(hv.hot.and sv).mono (fun _ e => Prod.ext e.1 e.2), hv.deck⟩
  -- Hide with a cheap gate subtracting the offset
  let a (n) (y : Y' n) := offset y.2
  have da (v : Pairs Y') (iv : Same (both u' v)) : HasLift (both a v) 0 := by
    have low := lift_tiny (ι := ι) ht (both (fun _ y => y.2.1) v)
    have high := (iv.both (fun _ => Prod.snd)).drifts
    have c := low.add high
    rw [zero_add] at c
    exact c
  obtain ⟨s,si⟩ := drift_translate a da
  have fresh_eq n : fresh d (u n) ⊠ fresh d (z n) = fresh d (u' n) :=
    (fresh_pack ..).symm
  have c : VanishingCost (fun n => x n ⊠ fresh d (u' n)) (fun n => subtract (a n)) := by
    simp only [← fresh_eq]
    -- onXZ: same gate
    exact ((vanishingCost_onXZ _ _ _ _).mpr (vanishingCost_mask ht hx)).of_eq (fun _ _ => rfl)
  apply (vanishingCost_onXY x _ (fun n => fresh d (z n)) p).mp
  simp only [fresh_eq]
  refine mask hx (hi.extra z) hq (fun _ _ => rfl) s si c ?_
  intro n v
  change (p n (π n v)).1 -
      offset (maskPerm (jump (p n) (π n v)) (k n (π n v)) (m n v)) =
    (π n v).1 - offset (m n v)
  rw [offset_maskPerm, post_jump]
  abel

end HasAuxDifferential

/-! ## Without auxiliaries -/

/-- Differential of a sequence of gates on decks without auxiliaries. -/
def HasDifferential {κ : Type} (p : ∀ n, Deck ι n ≃ Deck κ n)
    (F : (ι → ℂ) → κ → ℂ) : Prop :=
  ∀ᶠ v in germ (Deck ι), ∀ w, Delta v w →
    Delta (both (fun n => p n) v) (F w)

namespace HasDifferential

lemma refl : HasDifferential (fun n => Equiv.refl (Deck ι n)) id :=
  .of_forall fun _ _ h => h

variable {κ μ : Type}

lemma trans [Finite κ] {p : ∀ n, Deck ι n ≃ Deck κ n} {q : ∀ n, Deck κ n ≃ Deck μ n}
    {F G} (hp : HasDifferential p F) (hq : HasDifferential q G) :
    HasDifferential (fun n => (p n).trans (q n)) (G ∘ F) := by
  unfold HasDifferential
  filter_upwards [hp, germ_pull (fun n => p n) (fun _ => .equivalence _) hq] with v h g w d
  exact g _ (h w d)

variable {Y U : ℕ → Type} [∀ n, Alphabet (Y n)]

lemma thread {p : ∀ n, Deck ι n ≃ Deck κ n} {F} (hp : HasDifferential p F)
    (u : ∀ n, Y n → U n) :
    HasAuxDifferential u (fun n => (p n).prodCongr (.refl _)) F := by
  unfold HasAuxDifferential
  filter_upwards [germ_pull (fun n (a : AuxGrid ι Y n) => a.1) (fun _ => .fst) hp]
    with v h w d
  exact ⟨d.hot, h w d.deck⟩

variable [Reading]

lemma cheap {p : ∀ n, Equiv.Perm (Deck ι n)}
    (h : HasDifferential p id) (hi : HasDifferential (fun n => (p n).symm) id) (hx : d.Fine x) :
    VanishingCost x p :=
  (vanishingCost_pack_iff x (fun _ => fresh d (id : Unit → Unit)) p).mp
    (HasAuxDifferential.cheap hx (h.thread _) (hi.thread _))

variable [Finite κ] {p : ∀ n, Deck ι n ≃ Deck κ n}
    {F : (ι → ℂ) → κ → ℂ} {G : (κ → ℂ) → ι → ℂ}

/-- Test on the output of a gate with invertible differential:
shear controlled by auxiliaries. First pull back through the gate;
this is a differential-identity situation. -/
lemma vanishingCost_test
    (h : HasDifferential p F) (hi : HasDifferential (fun n => (p n).symm) G) (e : Function.LeftInverse G F)
    (hx : d.Fine x)
    (u : ∀ n, Y n → U n) (g : ∀ n, Y n → Deck κ n)
    (dg : ∀ v : Pairs Y, Same (both u v) → HasLift (both g v) 0) :
    VanishingCost (fun n => fresh d (u n) ⊠ run (p n) (x n)) (fun n => shear (g n)) := by
  let P n := (p n).prodCongr (.refl (Y n))
  obtain ⟨t,ti⟩ := HasAuxDifferential.drift_translate g dg
  have f := (h.thread u).trans (t.trans (hi.thread u))
  have b := ((h.thread u).trans ti).trans (hi.thread u)
  rw [Function.comp_id, e.id] at f
  rw [Function.id_comp, e.id] at b
  have c := HasAuxDifferential.cheap hx f b
  refine (vanishingCost_subtract _ _ g).mp ?_
  refine (vanishingCost_iff (fun n => p n ⨷ idG) ?_ ?_).mp c
  · intro n
    rw [run_par, run_id]
  · intro n a
    exact (P n).apply_symm_apply _

lemma tight
    (h : HasDifferential p F) (hi : HasDifferential (fun n => (p n).symm) G) (e : Function.LeftInverse G F)
    (hx : d.Fine x) :
    d.Tight (fun n => run (p n) (x n)) where
  high := high_run hx p (h.mono fun _ k w d => ⟨_, k w d⟩)
  low {t} ht := by
    have c := h.vanishingCost_test hi e hx (fun _ _ => ())
      (fun n => tiny n (t n) κ) (fun v _ => lift_tiny ht v)
    simp only [fresh_const] at c
    exact c

lemma upper_test
    (h : HasDifferential p F) (hi : HasDifferential (fun n => (p n).symm) G) (e : Function.LeftInverse G F)
    (hx : d.Fine x) :
    Tendsto (fun n => displacement id (d.hot _) (run (p n) (x n))) gridFilter (𝓝 0) := by
  have c := h.vanishingCost_test hi e hx (fun _ => id) (fun _ => id) (fun _ i => i.drifts)
  simp only [fresh_id] at c
  exact c

end HasDifferential

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
