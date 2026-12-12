module

public import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Cost

/-!
# Cost of auxiliary coordinates

A permutation fixing the grid coordinate has vanishing cost if the observed
outputs agree germwise whenever the observed inputs agree and the grid
positions differ by a bounded amount.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Circuit Microstates StateSpace Filter

section Triple

variable {X Y Z : Type}

def onXY (p : Equiv.Perm (X × Y)) : Equiv.Perm (X × Y × Z) :=
  (Equiv.prodAssoc ..).symm.trans
    ((p.prodCongr (.refl _)).trans (Equiv.prodAssoc ..))

lemma onXY_apply (p : Equiv.Perm (X × Y)) (a : X × Y × Z) :
    onXY p a = ((p (a.1,a.2.1)).1, (p (a.1,a.2.1)).2, a.2.2) := rfl

def onXZ (p : Equiv.Perm (X × Z)) : Equiv.Perm (X × Y × Z) :=
  let e := Equiv.prodCongr (.refl X) (Equiv.prodComm Y Z)
  e.trans ((onXY p).trans e.symm)

lemma onXZ_apply (p : Equiv.Perm (X × Z)) (a : X × Y × Z) :
    onXZ p a = ((p (a.1,a.2.2)).1, a.2.1, (p (a.1,a.2.2)).2) := rfl

end Triple

def subtract {X Y : Type} [AddGroup X] (g : Y → X) : Equiv.Perm (X × Y) :=
  (Equiv.prodComm ..).trans ((shear g).trans (Equiv.prodComm ..))

section Triple

variable {A : StateSpace} {X Y Z : ℕ → Type}
  (x : ∀ n, A (X n)) (y : ∀ n, A (Y n)) (z : ∀ n, A (Z n))

lemma vanishingCost_onXY (p : ∀ n, Equiv.Perm (X n × Y n)) :
    VanishingCost (fun n => x n ⊠ y n ⊠ z n) (fun n => onXY (p n)) ↔
      VanishingCost (fun n => x n ⊠ y n) p :=
  (vanishingCost_extra_iff z (fun _ => assocG) (fun _ => run_assoc ..) (fun _ _ _ => rfl)).symm

lemma vanishingCost_onXZ (p : ∀ n, Equiv.Perm (X n × Z n)) :
    VanishingCost (fun n => x n ⊠ y n ⊠ z n) (fun n => onXZ (p n)) ↔
      VanishingCost (fun n => x n ⊠ z n) p := by
  refine Iff.trans ?_ (vanishingCost_onXY x z y p)
  refine vanishingCost_iff (fun _ => idG ⨷ swapG) ?_ (fun _ _ => rfl)
  intro n
  rw [run_par, run_id, run_swap]

lemma vanishingCost_subtract [∀ n, AddGroup (X n)] (g : ∀ n, Y n → X n) :
    VanishingCost (fun n => x n ⊠ y n) (fun n => subtract (g n)) ↔
      VanishingCost (fun n => y n ⊠ x n) (fun n => shear (g n)) :=
  vanishingCost_iff (fun _ => swapG) (fun _ => run_swap ..) (fun _ _ => rfl)

end Triple

section Tow

/-- Conjugate the aux gate. -/
def hitch {X Y Z : Type} (p : Equiv.Perm (X × Y)) (tow : Equiv.Perm (X × Z)) :
    Equiv.Perm (X × Y × Z) :=
  (onXZ tow).trans ((onXY p).trans (onXZ tow).symm)

lemma hitch_apply {X Y Z : Type} (p : Equiv.Perm (X × Y)) (hp : ∀ a, (p a).1 = a.1)
    (tow : Equiv.Perm (X × Z)) (a) :
    hitch p tow a = (a.1, (p ((tow (a.1,a.2.2)).1,a.2.1)).2, a.2.2) := by
  apply (onXZ (Y := Y) tow).injective
  rw [hitch, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    onXY_apply, hp, onXZ_apply, onXZ_apply]

lemma vanishingCost_unhitch {A : StateSpace} {X Y Z : ℕ → Type}
    (x : ∀ n, A (X n)) (y : ∀ n, A (Y n)) (z : ∀ n, A (Z n))
    (p : ∀ n, Equiv.Perm (X n × Y n))
    (tow : ∀ n, Equiv.Perm (X n × Z n))
    (ht : VanishingCost (fun n => x n ⊠ z n) tow)
    (h : VanishingCost (fun n => x n ⊠ y n ⊠ z n) (fun n => hitch (p n) (tow n))) :
    VanishingCost (fun n => x n ⊠ y n) p := by
  apply (vanishingCost_onXY x y z p).mp
  have c := (vanishingCost_onXZ x y z tow).mpr ht
  refine (c.symm.trans (h.trans c)).of_eq ?_
  intro n a
  simp only [hitch, Equiv.trans_apply, Equiv.apply_symm_apply]

variable [Reading] {d : Microstates} {X Y Z U : ℕ → Type}
    [∀ n, Alphabet (X n)] [∀ n, Alphabet (Y n)] [∀ n, Alphabet (Z n)]

lemma vanishingCost_hitch
    {x : ∀ n, d.A (X n)} (hx : ∀ᶠ n in gridFilter, Lower d.lo (x n))
    (u : ∀ n, Y n → U n)
    (p : ∀ n, Equiv.Perm (X n × Y n)) (hp : ∀ n a, (p n a).1 = a.1)
    (m : ∀ n, X n → Z n)
    (safe : ∀ᶠ v in germ (fun n => X n × Y n),
      Same (both (fun n a => u n a.2) v) → Same (both (fun n a => m n a.1) v) →
      Same (both (fun n a => u n (p n a).2) v))
    (tow : ∀ n, Equiv.Perm (X n × Z n)) (hit : ∀ n a, m n (tow n a).1 = a.2)
    (ht : VanishingCost (fun n => x n ⊠ d.hot _) tow) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  refine vanishingCost_unhitch _ _ _ p tow ht ?_
  have eq n : fresh d (u n) ⊠ d.hot (Z n) = fresh d (Prod.map (u n) id) := by
    rw [fresh_pack, fresh_id]
  simp only [eq]
  refine vanishingCost_aux_base hx _ _ ?_ ?_
  · intro n a
    rw [hitch_apply _ (hp n)]
  let lift n (a : X n × Y n × Z n) := ((tow n (a.1,a.2.2)).1, a.2.1)
  have fair n : Fair (lift n) := by
    let e := (onXZ (Y := Y n) (tow n)).trans (Equiv.prodAssoc ..).symm
    change Fair (fun a => (e a).1)
    exact Fair.fst.comp (.equivalence e)
  filter_upwards [germ_pull lift fair safe] with v hv h
  specialize hv (h.both (fun _ => Prod.fst)) (h.mono fun n hn => by
    simp only [both, lift, hit]
    exact (congrArg Prod.snd hn :))
  unfold Same
  filter_upwards [h,hv] with n hn on
  simp only [both, hitch_apply _ (hp n)]
  exact Prod.ext on ((congrArg Prod.snd hn :))

end Tow

variable {d : Microstates} {ι : Type} [Finite ι] {x : d.Series ι}

lemma vanishingCost_hot (hx : d.Fine x) {Y : ℕ → Type} [∀ n, Alphabet (Y n)]
    (g : ∀ n, Y n → Deck ι n) :
    VanishingCost (fun n => x n ⊠ d.hot _) (fun n => subtract (g n)) :=
  (vanishingCost_subtract ..).mpr (.of_fixed (hx.caps.mono fun n c => c.upper (g n)))

lemma vanishingCost_tiny (hx : d.Fine x) {t} (ht : Probe t) :
    VanishingCost (fun n => x n ⊠ d.cold _) (fun n => subtract (tiny n (t n) ι)) :=
  (vanishingCost_subtract ..).mpr (hx.tight.low ht)

/-- Auxiliary cost lemma. -/
lemma vanishingCost_aux [Reading] (hx : d.Fine x)
    {Y U : ℕ → Type} [∀ n, Alphabet (Y n)]
    (u : ∀ n, Y n → U n)
    (p : ∀ n, Equiv.Perm (Deck ι n × Y n)) (hp : ∀ n a, (p n a).1 = a.1)
    (safe : ∀ᶠ v in germ (fun n => Deck ι n × Y n),
      Same (both (fun n a => u n a.2) v) →
      ∀ w, Delta (both (fun _ => Prod.fst) v) w →
      Same (both (fun n a => u n (p n a).2) v)) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  obtain ⟨t,ht,z⟩ := zoom_agree _ _ _ safe
  let m n := coarse n (t n) ι
  let lift n b := (view (ht.2 n) ι).symm (0,b)
  have add n a b : m n (a + lift n b) = m n a + b := by
    have g : GoodChart (view (ht.2 n) ι) := ComplexDigits.goodChart ..
    exact g.translate a b
  have ha : VanishingCost (fun n => x n ⊠ d.hot _) (fun n => shear (m n)) := hx.tight.high ht
  refine vanishingCost_hitch (hx.caps.mono fun _ c => c.lower) u p hp m z _ ?_
    (ha.trans (vanishingCost_hot hx lift).symm)
  intro n a
  change m n (a.1 + lift n (a.2 - m n a.1)) = a.2
  rw [add]
  abel

open scoped Topology

/-- A gate preserving "has delta" germwise preserves the high tail test
(from a fine input). -/
lemma high_run [Reading] {κ : Type} [Finite κ]
    (hx : d.Fine x)
    (p : ∀ n, Deck ι n ≃ Deck κ n)
    (h : ∀ᶠ v in germ (Deck ι), ∀ w, Delta v w →
      ∃ w', Delta (both (fun n => p n) v) w')
    {t} (ht : Probe t) :
    Tendsto (fun n => d.highTest (t n) (run (p n) (x n))) gridFilter (𝓝 0) := by
  let m n a := coarse n (t n) κ (p n a)
  have hm : ∀ᶠ v in germ (Deck ι), ∀ w, Delta v w → Same (both m v) := by
    filter_upwards [h, germ_pull (fun n => p n) (fun _ => .equivalence _)
      (same_coarse ht)] with v hv c w hw
    exact (hv w hw).elim c
  let Y n := ComplexDigits (n-t n) κ
  have c : VanishingCost (fun n => x n ⊠ d.hot (Y n)) (fun n => shear (m n)) := by
    simp only [← fresh_id]
    apply vanishingCost_aux hx _ _ (fun _ _ => rfl)
    filter_upwards [germ_pull (fun n (a : _ × Y n) => a.1) (fun _ => .fst) hm] with v hv i w hw
    exact (i.and (hv w hw)).mono fun _ e => congrArg₂ (· - ·) e.1 e.2
  change VanishingCost (fun n => run (p n) (x n) ⊠ d.hot (Y n))
    (fun n => shear (coarse n (t n) κ))
  refine (vanishingCost_iff (fun n => p n ⨷ idG) ?_ ?_).mp c
  · intro n
    rw [run_par, run_id]
  · exact fun _ _ => rfl

/-! ## Threads

Gates acting on pairs with equal hot and a delta. -/

abbrev AuxGrid (ι : Type) (Y : ℕ → Type) (n : ℕ) := Deck ι n × Y n

section Definition

variable {κ : Type} {Y U : ℕ → Type}

/-- A delta in presence of auxiliaries (hot must agree). -/
structure AuxDelta (u : ∀ n, Y n → U n)
    (v : Pairs (AuxGrid ι Y)) (w : ι → ℂ) : Prop where
  hot : Same (both (fun n a => u n a.2) v)
  deck : Delta (both (fun _ => Prod.fst) v) w

/-- Has differential `F` germwise, in presence of auxiliaries. -/
def HasAuxDifferential [∀ n, Alphabet (Y n)]
    (u : ∀ n, Y n → U n)
    (p : ∀ n, AuxGrid ι Y n ≃ AuxGrid κ Y n)
    (F : (ι → ℂ) → κ → ℂ) : Prop :=
  ∀ᶠ v in germ (AuxGrid ι Y), ∀ w, AuxDelta u v w →
    AuxDelta u (both (fun n => p n) v) (F w)

end Definition

namespace HasAuxDifferential

variable {κ μ : Type} {Y U : ℕ → Type} [∀ n, Alphabet (Y n)]
    {u : ∀ n, Y n → U n}

lemma trans [Finite κ] {p : ∀ n, AuxGrid ι Y n ≃ AuxGrid κ Y n}
    {q : ∀ n, AuxGrid κ Y n ≃ AuxGrid μ Y n} {F G}
    (h : HasAuxDifferential u p F) (g : HasAuxDifferential u q G) :
    HasAuxDifferential u (fun n => (p n).trans (q n)) (G ∘ F) := by
  unfold HasAuxDifferential
  filter_upwards [h, germ_pull (fun n => p n) (fun _ => .equivalence _) g] with v hv gv w d
  exact gv _ (hv w d)

lemma extra {Z W : ℕ → Type} [∀ n, Alphabet (Z n)]
    {p : ∀ n, Equiv.Perm (AuxGrid ι Y n)} {F}
    (h : HasAuxDifferential u p F) (z : ∀ n, Z n → W n) :
    HasAuxDifferential (fun n => Prod.map (u n) (z n)) (fun n => onXY (p n)) F := by
  let f n (a : AuxGrid ι (fun n => Y n × Z n) n) := (a.1,a.2.1)
  have fair n : Fair (f n) := by
    change Fair (fun a => ((Equiv.prodAssoc ..).symm a).1)
    exact Fair.fst.comp (.equivalence _)
  unfold HasAuxDifferential
  filter_upwards [germ_pull f fair h] with v hv w d
  specialize hv w ⟨d.hot.both (fun _ => Prod.fst), d.deck⟩
  refine ⟨(hv.hot.and d.hot).mono (fun n e => ?_), hv.deck⟩
  exact Prod.ext e.1 (congrArg Prod.snd e.2 :)

lemma drift_translate (g : ∀ n, Y n → Deck ι n)
    (h : ∀ v : Pairs Y, Same (both u v) → HasLift (both g v) 0) :
    HasAuxDifferential u (fun n => subtract (g n)) id ∧
      HasAuxDifferential u (fun n => (subtract (g n)).symm) id := by
  have straight (p : ∀ n, Equiv.Perm (AuxGrid ι Y n)) :=
    germ_pull (fun n a => (p n a).1) (fun _ => Fair.fst.comp (.equivalence _)) delta_lift
  constructor
  · unfold HasAuxDifferential
    filter_upwards [straight (fun n => subtract (g n))] with v s w d
    refine ⟨d.hot, s w ?_⟩
    have k := d.deck.drifts.sub (h (both (fun _ => Prod.snd) v) d.hot)
    rw [sub_zero] at k
    exact k
  · unfold HasAuxDifferential
    filter_upwards [straight (fun n => (subtract (g n)).symm)] with v s w d
    refine ⟨d.hot, s w ?_⟩
    have k := d.deck.drifts.add (h (both (fun _ => Prod.snd) v) d.hot)
    rw [add_zero] at k
    exact k

lemma cost_iff [Reading] (hx : d.Fine x)
    {p q : ∀ n, Equiv.Perm (AuxGrid ι Y n)}
    (hp : HasAuxDifferential u (fun n => (p n).symm) id) (hq : HasAuxDifferential u q id)
    (he : ∀ n a, (p n a).1 = (q n a).1) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p ↔
      VanishingCost (fun n => x n ⊠ fresh d (u n)) q := by
  let r n := (p n).symm.trans (q n)
  have c : VanishingCost (fun n => x n ⊠ fresh d (u n)) r := by
    refine vanishingCost_aux hx u r ?_ ?_
    · intro n a
      rw [show r n a = _ from (Equiv.trans_apply ..), ← he, Equiv.apply_symm_apply]
    · filter_upwards [hp.trans hq] with v k i w d
      exact (k w ⟨i,d⟩).hot
  constructor
  · intro h
    refine (h.trans c).of_eq ?_
    intro n a
    simp [r]
  · intro h
    refine (h.trans c.symm).of_eq ?_
    intro n a
    simp [r]

/-- Masking principle.

To show `p` is cheap, find a proxy `q` with the same deck output such
that its effect can be hidden by a cheap gate `s` — i.e., the deck
output of `s` is unchanged under `q`. We compare costs twice. -/
lemma mask [Reading] (hx : d.Fine x)
    {p q s : ∀ n, Equiv.Perm (AuxGrid ι Y n)}
    (hp : HasAuxDifferential u (fun n => (p n).symm) id) (hq : HasAuxDifferential u q id)
    (he : ∀ n a, (p n a).1 = (q n a).1)
    (hs : HasAuxDifferential u s id) (hi : HasAuxDifferential u (fun n => (s n).symm) id)
    (cs : VanishingCost (fun n => x n ⊠ fresh d (u n)) s)
    (hide : ∀ n a, (s n (q n a)).1 = (s n a).1) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  have c := (cost_iff hx hi (hq.trans hs) (fun n a => (hide n a).symm)).mp cs
  refine (cost_iff hx hp hq he).mpr ((c.trans cs.symm).of_eq ?_)
  intro n a
  simp

end HasAuxDifferential

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
