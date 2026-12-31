module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.Cafe

/-!
# Catering

Many trays in one order. Command one pie slice per tray (dose
the same throughout). At a reading, take one invoice per order;
ask for bites on every tray, and sum their fares.
Masking, if any, is concentrated on a chosen (order,tray).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Engine Rates Marks Pie

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    {p : Nat.Primes} {l : S.Scope p}
    {G : Garland a ss ι} {M : Marks a} {b : ℕ}


structure Kitchen (G : Garland a ss ι) (M : Marks a) (A : Type) (b : ℕ) where
  tray : A → Tray G M
  kit : ∀ k, (tray k).pan.Kit b

def Garland.socket (G : Garland a ss ι) : Dock S.clock ι ≃ G.Socket where
  toFun d := (d.tag, d.summand, d.variant)
  invFun k := ⟨k.2.1, k.1, k.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Tray.resources (r : Tray G M) : G.Socket → ℝ :=
  ∑ i, point (G.socket (r.dock i))

lemma YearlyPies.mono {P Q} (h : YearlyPies P)
    (hq : ∀ v m, P v m → Q v m) : YearlyPies Q := by
  intro e he
  obtain ⟨A,hA,hs⟩ := h e he
  refine ⟨A,hA,hs.mono ?_⟩
  rintro s ⟨ε,hε,u,hu,hm⟩
  exact ⟨ε,hε,u,hu,hm.mono (hq _)⟩

lemma PieSeason.Helps.mono {C : Type} [Fintype C] [DecidableEq C]
    {m} {w : Stock m} {r : Rig S.clock w C} {v : PieSeason} {u P W}
    {y : r.R.Film S.chassis p} {f g}
    (h : v.Helps u r P W y f) (hg : ∀ e z, g e z → f e z) :
    v.Helps u r P W y g := by
  refine ⟨h.reasonable, ?_⟩
  intro _ _ _ t Q H lo hi hc
  refine h.rehearses t Q
    ⟨hc.low.imp_right ?_, hc.high.imp_right ?_⟩
  all_goals exact fun ⟨_,hr,le⟩ => ⟨_,hg _ _ hr, le⟩

namespace Kitchen

variable {A : Type} (k : Kitchen G M A b)

structure Order where
  dose : ℝ
  e : ∀ i, (k.tray i).pan.Slice b

variable [Fintype A]


structure Clean (p : Nat.Primes) (D : ℕ) (L K : ℝ) : Prop where
  one : 1 ≤ L
  wide : Fintype.card A * L ≤ K
  good (i) : (k.tray i).pan.Good p
  fit (i) : (k.kit i).Fits (zoom p D) L K

open Filter

lemma eventually_clean (hg : ∀ i, (k.tray i).pan.Good p) (D) {L} (hL : 1 ≤ L) :
    ∀ᶠ K in atTop, k.Clean p D L K := by
  filter_upwards [eventually_ge_atTop (Fintype.card A * L),
    eventually_all.mpr (fun i => (k.kit i).eventually_fits (zoom p D) L)]
    with K wide fit using ⟨hL, wide, hg, fit⟩

variable {k}

def Order.use (o : k.Order) (q : ℝ) : G.Socket → ℝ :=
  ∑ i, (o.e i).use q • (k.tray i).resources

omit [Fintype A] in
structure Order.Valid (o : k.Order) (L B : ℝ) : Prop where
  dose (i) : (o.e i).dose = o.dose
  valid (i) : (o.e i).Valid L B

def Order.Menu (o : k.Order) (D : ℕ) (K u : ℝ) (X : G.Plates l)
    (t : ℝ) (exact : Bool) (fare : ℝ) : Prop :=
  ∃ v : M.Invoice b, ∃ cost : ∀ i, (k.tray i).pan.Cut → ℝ,
    (exact = true → ∀ i, v.song = (o.e i).aim) ∧
    (∀ i, (o.e i).Bite D ((k.tray i).inputs X) ((k.tray i).output X)
      K u t v (cost i)) ∧
    fare = ∑ i, (o.e i).fare (k.kit i) (zoom p D) t v (cost i)

omit [Fintype A] in
def Order.Sour (o : k.Order) (D : ℕ) (K s u : ℝ) (X : G.Plates l) (i : A) : Prop :=
  ∃ v cost, (o.e i).Bite D ((k.tray i).inputs X) ((k.tray i).output X)
    K u (cap s ^ 2) v cost ∧
    1/K ≤ (k.kit i).tip (o.e i).aim - (k.kit i).tip v.song

omit [Fintype A] in
structure Order.Focus (o : k.Order) (B dose : ℝ) (i : A) : Prop where
  unary : (k.tray i).pan.pair = false
  run : (o.e i).run = true
  full : (o.e i).portion = 1
  big : B⁻¹ ≤ o.dose
  amount : o.dose = dose

variable {m : Micro} {w : Stock m} {C J : Type} [Fintype C] [Fintype J]

structure Request (q L B : ℝ) (tag : w.Leaf → ι)
    (o : J → k.Order) (mark : C → J × A) (dose : ℝ) : Prop where
  few : Fintype.card w.Leaf ≤ m.lg ^ 10
  valid (j) : (o j).Valid L B
  sum : ∑ j, (o j).dose ≤ B
  capacity (i) :
    (1+B⁻¹) * ∑ j, (o j).dose * (o j).use q i ≤ capacity S.clock tag i.1
  count : Fintype.card C ≤ B
  same (c c') : mark c = mark c'
  focus (c) : (o (mark c).1).Focus B dose (mark c).2

variable (o : J → k.Order)


def Read (D : ℕ) (K : ℝ) (v : PieSeason) (u : ℝ)
    (X : G.Plates l) (exact : Bool) (z : ℝ) : Prop :=
  ∃ t ∈ Set.Icc 1 v.B, (exact = true → t = 1) ∧
    ∃ fare : J → ℝ, (∀ j, (o j).Menu D K u X t exact (fare j)) ∧ z = ∑ j, fare j

variable [DecidableEq C]

structure Catered (l : S.Scope p) (D : ℕ) (K : ℝ) (F₀ : S.Metar)
    (H : Set (Offset S.n F)) (v : PieSeason)
    (tag : w.Leaf → ι) (mark : C → J × A) (dose : ℝ) (r : Rig S.clock w C) : Prop where
  layout : v.Layout r
  tint : Garland.Tint tag p b D K dose r
  plan (u) (hu : u ∈ Set.Ioc 0 v.u0) (g) (hg : g ∈ H) :
    ∃ (P : r.R.Plan r.g) (W : r.R.Swatches S.chassis), P.Fits r.level v.s u ∧
      ∀ X : G.Plates l, Garland.Mild X F₀ v.s u →
        (∀ i, (k.tray i).Aligned X g) →
      ∀ y, Garland.Lit X v u tag r y →
        v.Helps u r P W y (Read o D K v u X) ∧
        ((∀ c, (o (mark c).1).Sour D K v.s u X (mark c).2) →
          Garland.Blocks v.s u r P W y)


structure Open (k : Kitchen G M A b) (l : S.Scope p) (D : ℕ) (L K : ℝ)
    (F₀ : S.Metar) (H : Set (Offset S.n F)) (v : PieSeason) (m : Micro) : Prop where
  one : 1 ≤ v.B
  guard : 1 ≤ K
  room : K * v.B ≤ cap v.s
  big : Pie.Big b (zoom p D)
  cater :
    ∀ {w : Stock m} (tag : w.Leaf → ι)
      {J : Type} [Fintype J] (o : J → k.Order)
      {C : Type} [Fintype C] [DecidableEq C] (mark : C → J × A) (dose),
    Request (zoom p D) L v.B tag o mark dose →
      ∃ r, Catered o l D K F₀ H v tag mark dose r

end Kitchen
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
