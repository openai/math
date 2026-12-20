module

public import OAI.NumberTheory.RankCircuits.Virtual.Acquire

/-!
# Tap algebra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {p q : Line S.Site} {P : Tape S L α → Prop}

lemma Can.free (h : W.Can 0 P)
    (step : ∀ u, P u → ∀ᶠ n in atTop, Free W.c u n z (p n)) :
    W.Tap z p :=
  h.tap fun _ hu =>
    have g := step _ hu
    ⟨free_used g.exists.choose_spec, by simp [W.eng.free_tap W.good g]⟩

lemma tap_of (h : Lit z p W.tape) : W.Tap z p :=
  can_of fun _ ok => h.mono ok.seed

lemma tap_mem (h : Extra.tap z p ∈ W.tape) : W.Tap z p :=
  tap_of (lit_mem h)

lemma Tap.can (h : W.Tap z p) : W.Can 0 (Lit z p) := h

lemma Tap.weaken (h : W.Tap z p) (g : ∀ᶠ n in atTop, (q n).Fits (p n)) : W.Tap z q :=
  h.can.map fun _ hu => hu.weaken g

lemma Tap.both (h : W.Tap z p) (g : W.Tap w q) :
    W.Can 0 (fun u => Lit z p u ∧ Lit w q u) := by
  simpa using h.can.pair g.can (fun _ _ le hu => hu.mono le)

lemma tap_held {f : α → L}
    (h : ∀ᶠ n in atTop, W.c.Holds (p n).site f ∧ ∀ i, ‖f i‖ ≤ exp (-(p n).score)) :
    W.Tap (ofFun f) p :=
  (can_of fun _ _ => trivial).free fun _ _ => h.mono fun _ hn => Free.held hn.1 hn.2

lemma tap_scalar (W : World S v α) (r : L)
    (h : ∀ᶠ n in atTop, ‖r‖ ≤ exp (-(p n).score)) :
    W.Tap (algebraMap L _ r) p := by
  have : algebraMap L (Sig S L α) r = ofFun (fun _ => r) := by
    rw [IsScalarTower.algebraMap_apply L (α → L)]
    rfl
  rw [this]
  exact tap_held (h.mono fun _ hn => ⟨fun _ _ _ => rfl,fun _ => hn⟩)

lemma tap_zero (W : World S v α) (p) : W.Tap 0 p := by
  simpa using W.tap_scalar (p := p) 0 (Eventually.of_forall (by intro; rw [norm_zero]; positivity))

lemma Tap.sub (h : W.Tap z p) (g : W.Tap w p) : W.Tap (z - w) p :=
  (h.both g).free fun _ hu => (hu.1.and hu.2).mono fun _ hx => Free.sub hx.1 hx.2

lemma Tap.neg (h : W.Tap z p) : W.Tap (-z) p := by simpa using (W.tap_zero p).sub h

lemma Tap.add (h : W.Tap z p) (g : W.Tap w p) : W.Tap (z+w) p := by simpa using h.sub g.neg

lemma Tap.mul {x : ℕ → S.Site} {a b : ℕ → ℝ}
    (h : W.Tap z (fun n => ⟨x n,a n⟩)) (g : W.Tap w (fun n => ⟨x n,b n⟩)) :
    W.Tap (z*w) (fun n => ⟨x n,a n+b n⟩) :=
  (h.both g).free fun _ hu => (hu.1.and hu.2).mono fun _ hx => Free.mul hx.1 hx.2

end World

def rod {X : Type} (x : X) (a : ℝ) : Line X := fun _ => ⟨x,a⟩

namespace World

variable {x : S.Site} {a b : ℝ}

lemma Tap.lower (h : W.Tap z (rod x a)) (g : b ≤ a) : W.Tap z (rod x b) :=
  h.weaken (Eventually.of_forall fun _ => ⟨rfl,g⟩)

lemma Tap.mul_rod (h : W.Tap z (rod x a)) (g : W.Tap w (rod x b)) : W.Tap (z*w) (rod x (a+b)) :=
  Tap.mul (x := fun _ => x) (a := fun _ => a) (b := fun _ => b) h g

lemma Tap.root (h : W.Tap z (rod x b)) (k : ℕ) (hk : 0 < k)
    (g : W.Tap (z^k) (rod x (k*a))) : W.Tap z (rod x a) :=
  (h.both g).free fun _ hu => (hu.1.and hu.2).mono fun _ hx => Free.root k hk hx.1 hx.2

lemma Tap.bridge {x y : ℝ} {p b : ℕ → ℝ}
    (h : W.Tap z (rod (S.core x) a))
    (g : W.Tap z (fun n => ⟨S.core (p n),b n⟩))
    {d} (hd : ∀ᶠ n in atTop, ∃ t ∈ Ioo (0:ℝ) 1,
      y = (1-t)*x+t*p n ∧ d < (1-t)*a+t*b n) :
    W.Tap z (rod (S.core y) d) := by
  refine (h.both g).free fun _ hu => ?_
  filter_upwards [hu.1,hu.2,hd] with n hx hy ht
  obtain ⟨t,ht,rfl,hb⟩ := ht
  exact Free.bridge hx hy ht hb

variable {r : Row S L} {s : Shape S.Site}

lemma Exposes.lo (h : W.Exposes r z s) :
    W.Tap (z - variableAt r) (fun n => (s n).lo) :=
  Can.map h (fun _ hm => Eventually.of_forall fun _ => ⟨_,hm,.inr ⟨rfl,fits_refl _⟩⟩)

lemma Exposes.row (h : W.Exposes r z s) {p}
    (g : ∀ᶠ n in atTop, ∃ q ∈ (s n).B.pairs, (p n).Fits q) :
    W.Tap (variableAt r) p :=
  Can.map h (fun _ hm => g.mono fun _ hx => ⟨_,hm,.inl ⟨rfl,hx⟩⟩)

end World

variable {F : Frame S}

def plot (F : Frame S) (p : Line F.M) : Line S.Site :=
  fun n => (p n).map F.site

abbrev Lines (F : Frame S) := Finset (Line F.M)

def design (F : Frame S) (s : Shape F.M) : Shape S.Site :=
  fun n => (s n).map F.site

section Data

variable {X Y : Type}

lemma fits_map {p q : Pair X} (h : p.Fits q) (f : X → Y) :
    (p.map f).Fits (q.map f) := ⟨congrArg f h.1,h.2⟩

lemma pairs_map (A : Book X) (f : X → Y) :
    (A.map f).pairs = A.pairs.image (Pair.map f) := by simp [Book.pairs, Book.map]

def Under (p : Pair X) (s : Finset (Pair X)) : Prop :=
  ∃ q ∈ s, p.Fits q

/-- Lines at level n. -/
def level (T : Finset (Line X)) (n : ℕ) := T.image (· n)

def Licensed (T : Finset (Line X)) (A : Book X) (n : ℕ) : Prop :=
  ∀ p ∈ A.pairs, Under p (level T n)

end Data

/-- A valid recipe requesting given lines as input, exposing
a row when executed. -/
structure Recipe (F : Frame S) (T : Lines F) where
  A : ℕ → Book F.M
  s : Shape F.M
  good : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ Licensed T (A n) n
  bill : AtMost (fun n => splitBill F (A n) (s n)) 0

namespace World

def Tapped (W : World S v α) (F : Frame S) (z : Sig S L α) (T : Lines F) :=
  ∀ p ∈ T, W.Tap z (plot F p)

variable {T : Lines F}

lemma Tapped.insert (h : W.Tapped F z T) {p} (g : W.Tap z (plot F p)) :
    W.Tapped F z (insert p T) := by simpa [Tapped,g] using h

lemma Tapped.acquire (h : W.Tapped F z T) :
    W.Can 0 (fun t => ∀ᶠ n in atTop, ∀ p ∈ T, Has t n z (plot F p n)) := by
  induction T using Finset.induction_on with
  | empty => exact can_of fun _ _ => by simp
  | @insert p T _ ih =>
    have g := (h p (by simp)).can.pair (ih (fun q hq => h q (by simp [hq])))
      (fun _ _ le hx => hx.mono le)
    rw [add_zero] at g
    exact g.map fun _ hu => (hu.1.and hu.2).mono fun n hn => by simpa using hn

omit [Finite α] [Nonempty α] in
private lemma licensed_has {t : Tape S L α} {n} {A : Book F.M}
    (h : Licensed T A n) (g : ∀ p ∈ T, Has t n z (plot F p n)) :
    HasBook t n z (A.map F.site) := by
  intro q hq; rw [pairs_map] at hq
  obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨p,hp,fit⟩ := h q hq'
  obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hp
  exact has_weaken (g p hp') (fits_map fit F.site)


omit [Finite α] in
private lemma from_book {t : Tape S L α} {n A}
    (h : HasBook t n z A) : vars z ⊆ used t := by
  obtain ⟨p,hp⟩ := A.pairs_nonempty
  exact has_used (h p hp)

/-- A recipe can be executed, virtually or (if physical)
at a fresh physical row. -/
lemma Tapped.ready (h : W.Tapped F z T) (R : Recipe F T) :
    W.Ready z (design F R.s) := by
  refine h.acquire.ready fun u hu => ?_
  have step := (R.good.and hu).mono fun n hn =>
    And.intro hn.1.1 (licensed_has hn.1.2 hn.2)
  have sub := from_book step.exists.choose_spec.2
  exact ⟨sub, fun r hr => W.eng.split W.good r z hr (fun x => hr (sub x)) F R.A R.s step R.bill⟩

lemma Tapped.buy (h : W.Tapped F z T) (A : ℕ → Book F.M) (p : Line F.M)
    (g : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ Licensed T (A n) n)
    {b} (hb : AtMost (fun n => tapBill F (A n) (p n)) b) :
    W.Can b (Lit z (plot F p)) := by
  refine h.acquire.tap fun u hu => ?_
  have step := (g.and hu).mono fun n hn => And.intro hn.1.1 (licensed_has hn.1.2 hn.2)
  exact ⟨from_book step.exists.choose_spec.2,W.eng.tap W.good F A p step b hb⟩

variable {r : Row S L} {s : Shape F.M} {p : Line F.M}

lemma Exposes.lo_line (h : W.Exposes r z (design F s))
    (g : ∀ᶠ n in atTop, (p n).Fits (s n).lo) :
    W.Tap (z - variableAt r) (plot F p) :=
  h.lo.weaken (g.mono fun _ hn => fits_map hn _)

lemma Exposes.row_line (h : W.Exposes r z (design F s))
    (g : ∀ᶠ n in atTop, Under (p n) (s n).B.pairs) :
    W.Tap (variableAt r) (plot F p) := by
  refine h.row ?_
  filter_upwards [g] with n hn
  obtain ⟨q,hq,fit⟩ := hn
  refine ⟨q.map F.site,?_,fits_map fit F.site⟩
  rw [design,Split.map]
  simpa [pairs_map] using Finset.mem_image_of_mem (Pair.map F.site) hq

end World
end OAI.NumberTheory.RankCircuits.Virtual
