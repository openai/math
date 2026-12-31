module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Mirror
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortPi
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Detached
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.AdjoinPair

/-!
# Screen flag losses for a many-digit arithmetic reading

We attach a mask block and repeatedly symmetrize by a shear to a new
mask factor. `Sieve.losses` is the extraction energy estimate. For
using a single loss we equivalently attach a further fresh mask (of
the same type as the mask factor in question) and use the shear to
the fresh mask, as shown in `Sieve.fresh`.

This variant of G18 lets us avoid removing a single mask factor
from a long iteration and keeps the alphabet constant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Lab


section

variable {A B D V : Alphabet} {S : Static} {C : Climate S}
  {X : Screen S}

lemma test_play (y : X.Flag V) (x : S.Flag A) (hx : x.mean = 0) :
    test y 1 (X.play x) = 0 := by
  rw [test, spin_one, ← X.zero_adjoin, ← X.adjoin_zero, Score2.pairing_eq,
    X.pair_adjoin, hx, ← Score2.pairing_eq, ← Score2.pairing_eq]
  simp

lemma test_heat (h : C.Valid) (y : X.Flag V) (s : Shift V A)
    (x : X.Flag A) (t : ℝ) :
    test y s x ≤ test y (both s 1) (X.adjoin x (C.thermal B t)) := by
  have q := test_stack y s 1 x (X.play (C.thermal B t))
  rwa [test_play y _ (h.mean_thermal _ _), add_zero] at q

lemma rename_thermal (h : C.Valid) (e : Perm A) (t : ℝ) :
    rename e (C.thermal A t) = C.thermal A t :=
  h.run_thermal_gate (A := A) (B := A) ⟨e.symm,trivial⟩ _

lemma adjoin_adjoin (h : C.Valid) (x : X.Flag A)
    (t : ℝ) (e : Perm (B.prod D))
    (g : Perm ((A.prod B).prod D))
    (he : ∀ a b d, g ((a,b),d) = ((a,(e (b,d)).1),(e (b,d)).2)) :
    let y := X.adjoin (X.adjoin x (C.thermal B t)) (C.thermal D t)
    rename g y = y := by
  dsimp
  let p := Gate.assoc A B D
  let k : Perm _ := duo (1 : Perm A) e
  have square : (pull g).trans p.port = p.port.trans (pull k) := by
    refine Port.ext (fun z w => ?_)
    change p (g.symm w) = k.symm (p w)
    obtain ⟨⟨⟨a,b⟩,d⟩,rfl⟩ := g.surjective w
    rw [g.symm_apply_apply, he]; exact (k.symm_apply_apply (a,b,d)).symm
  apply X.run_injective p.port
  rw [rename, ← Rack.run_trans, square, Rack.run_trans, X.assoc_adjoin]
  have m : S.screen.adjoin (C.thermal B t) (C.thermal D t) = C.thermal (B.prod D) t :=
    (h.thermal_prod ..).symm
  rw [m, ← rename, rename_adjoin, rename_one, rename_thermal h]

lemma adjoin_tag (h : C.Valid) (p : Port D A) (t : ℝ) (ht : 0 ≤ t)
    (s : Shift A B) (e : ∀ a b, p.get a = p.get b → s a = s b) :
    let y := X.adjoin (X.play (C.tag p t)) (C.thermal B t)
    rename (steer s) y = y := by
  let pr := (Port.apart A B).pre_left p
  have ad : X.adjoin (X.play (C.tag p t)) (C.thermal B t) = X.play (C.tag pr.pair t) := by
    rw [h.tag_joint, C.tag_trans, Screen.play_add, Screen.play_run]
    rw [Screen.adjoin, ← X.play_run _ (C.thermal B t)]; rfl
  dsimp; rw [ad, rename, ← X.play_run, ← C.tag_trans]
  apply congrArg; apply h.tag_eq_hot ht
  rintro ⟨a,x⟩ ⟨b,y⟩
  change (p.get a, s a x) = (p.get b, s b y) ↔ (p.get a,x) = (p.get b,y)
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact and_congr_right (fun h => by rw [e a b h, (s b).injective.eq_iff])

def inside (p : Port B A) (e : Perm B) : Perm A where
  toFun a := p.put a (e (p.get a))
  invFun a := p.put a (e.symm (p.get a))
  left_inv _ := by simp
  right_inv _ := by simp

def trade (p : Port B A) : Perm (A.prod B) where
  toFun x := (p.put x.1 x.2, p.get x.1)
  invFun x := (p.put x.1 x.2, p.get x.1)
  left_inv _ := by simp
  right_inv _ := by simp

/-- A family of shears to fresh digits. -/
structure Sieve (A : Alphabet) (n : ℕ) where
  D : Fin n → Alphabet
  read : ∀ i, Shift A (D i)

namespace Sieve

variable {n : ℕ} (L : Sieve A n) (C : Climate S) (t : ℝ) (x : X.Flag A)

abbrev Mask := fpi L.D
abbrev Wide := A.prod L.Mask

/-- The state on which to test shear cost at the successive indices. -/
def gate (i : Fin n) : Perm L.Wide :=
  steer fun a => inside (.coord _ i) (L.read i a)

def freshGate (i : Fin n) : Perm (L.Wide.prod (L.D i)) :=
  steer fun w => L.read i w.1

def start : X.Flag L.Wide :=
  X.adjoin x (C.thermal L.Mask t)

def check (i : Fin n) : X.Flag L.Wide :=
  mirror L.gate (L.start C t x) i.castSucc

def loss : Fin n → ℝ := scar L.gate (L.start C t x)

/-- Energy budget for all losses using a single benchmark tag. -/
lemma losses (h : C.Valid) (ht : 0 ≤ t) (pilot : Port D A)
    (e : ∀ i a b, pilot.get a = pilot.get b → L.read i a = L.read i b) :
    ∑ i, L.loss C t x i ^ 2 ≤ 4 * dist x (X.play (C.tag pilot t)) ^ 2 := by
  have b := scars L.gate (L.start C t x) (L.start C t (X.play (C.tag pilot t)))
    (fun i => adjoin_tag h pilot t ht _ (fun a b h => by rw [e i a b h]))
  rwa [start, start, X.dist_adjoin_left] at b

lemma fresh (h : C.Valid) (i : Fin n) :
    let z := X.adjoin (L.check C t x i) (C.thermal (L.D i) t)
    dist z (rename (L.freshGate i) z) = L.loss C t x i := by
  let p := Port.coord L.D i
  let swap := trade (p.trans (.right A _))
  refine scar_transport X L.gate (L.start C t x) i _ _ swap
    (adjoin_adjoin h x t (trade p) swap (fun _ _ _ => rfl)) ?_ ?_
  · intro j lt
    let q := Port.coord L.D j
    have apart : q.Apart p := Port.apart_coord _ lt.ne
    rintro ⟨⟨a,b⟩,d⟩
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change q.put (p.put b d) (L.read j a (q.get (p.put b d))) =
        p.put (q.put b (L.read j a (q.get b))) d
      rw [apart.get, apart]
    · exact (apart.symm.get b _).symm
  · rintro ⟨⟨a,b⟩,d⟩
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change p.put (p.put b d) (L.read i a (p.get (p.put b d))) =
      p.put b (L.read i a d)
    simp

/-- A shift transfer read by the i-th shear. -/
structure Sends (i : Fin n) (s : Shift V A) (d : Shift V (L.D i)) : Prop where
  digit : ∀ v a b, L.read i (s v a) b = d v (L.read i a b)
  previous : ∀ j, j < i → ∀ v a, L.read j (s v a) = L.read j a

private lemma transmit (h : C.Valid) (i : Fin n)
    (s : Shift V A) (d : Shift V (L.D i)) (e : L.Sends i s d)
    (y : X.Flag V) :
    test y s x ≤ test y (both (both s 1) d)
        (stack (L.check C t x i) (X.play (C.thermal (L.D i) t))) +
      L.loss C t x i * dist y 0 := by
  let g : Shift V L.Wide := both s 1
  have pre : test y s x ≤ test y g (L.check C t x i) := by
    refine le_trans (test_heat (B := L.Mask) h y s x t)
      (test_mirror L.gate (L.start C t x) y g i.castSucc ?_)
    intro j lt v
    rintro ⟨a,b⟩
    refine Prod.ext rfl ?_
    let p := Port.coord L.D j
    change inside p (L.read j (s v a)) b = inside p (L.read j a) b
    rw [e.previous j lt]
  let z := X.adjoin (L.check C t x i) (C.thermal (L.D i) t)
  have p : test y s x ≤ test y (both g 1) z :=
    pre.trans (test_heat h y g _ t)
  refine p.trans ?_
  change test y (both g 1) z ≤ test y (both g d) z + _
  rw [← test_rename y (both g 1) (both g d) (L.freshGate i), ← L.fresh C t x h i]
  · exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans (test_lip _ _ _ _)))
  · intro v w
    exact Prod.ext rfl (e.digit v w.1.1 w.2)

end Sieve

end

/-! ### Extraction in ink -/

open Logic.Langlands.Pulse

variable [Scope] [Clock]
  {A V : ∀ [Tick], Alphabet}
  {S : ∀ [Tick], Static} {X : ∀ [Tick], Screen S}

lemma detached_play (x : ∀ [Tick], S.Flag A)
    (hx : Tame (X.play x)) (zero : Often (x.mean = 0)) :
    Detached (X.play x) := by
  refine ⟨hx, ?_⟩
  intro V y _
  rw [← ink_zero]; apply ink_congr; pulse [zero] with h; exact test_play _ _ h

/-- Extraction: up to the i-th loss, the test is no greater than
the test on a shifted thermal digit. Requires detachment (no
correlation with flags on separate registers) of the check state. -/
lemma Sieve.extract {n : ∀ [Tick], ℕ}
    (L : ∀ [Tick], Sieve A n) (C : ∀ [Tick], Climate S)
    (t : ∀ [Tick], ℝ) (x : ∀ [Tick], X.Flag A)
    (i : ∀ [Tick], Fin n)
    (h : Often C.Valid) (mask : Tame (X.play (C.thermal (L.D i) t)))
    (fresh : Detached (L.check C t x i))
    (s : ∀ [Tick], Shift V A) (d : ∀ [Tick], Shift V (L.D i))
    (sent : Often (L.Sends i s d))
    {y : ∀ [Tick], X.Flag V} (hy : Tame y) :
    trace y s x ≤ trace y d (X.play (C.thermal (L.D i) t)) +
      ink (L.loss C t x i * dist y 0) := by
  refine le_trans ?_ (add_le_add_left (fresh.remove mask hy (both s 1) d) _)
  rw [trace, trace, ← ink_add]
  apply ink_le; pulse [h,sent] with h e; exact L.transmit C t x h i s d e y

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
