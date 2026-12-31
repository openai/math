module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Kitchen
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Air

/-!
# The plain socket as a tray
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Engine Rates Marks Pie

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    {G : Garland a ss ι} {M : Marks a} {b : ℕ}
    {p : Nat.Primes} {l : S.Scope p}


namespace Garland

abbrev markings (_G : Garland a ss ι) (pair : Bool) : Marks a := ⟨ss, pair⟩

def cup (G : Garland a ss ι) (p : Nat.Primes) (pair : Bool)
    (k : G.Socket) : Tray G (G.markings pair) where
  pan := {
    k := k.2.1
    side := G.side k.1
    pair := false
    dial := fun _ => S.dial (G.color k.1) k.2.2
    Cut := G.Cut k
    slab := G.slab p k
    rank := fun _ => 0
    stamp := fun w _ => .inl ⟨G.side k.1, w⟩ }
  tag _ := k.1
  variant _ := k.2.2
  side := rfl

namespace Cup

variable {pair : Bool} {k : G.Socket}

local notation "C" => G.cup p pair k

lemma good (h : G.Good p) (hk : l.Kinematics) : (C).pan.Good p :=
  ⟨h.cover k, fun _ => hk.sorted (subset_closure (h.ordered k.1)) _, fun _ _ => rfl⟩

lemma aligned {X : G.Plates l} {g} : (C).Aligned X g := fun h => by cases h

lemma resources : (C).resources = point k :=
  sum_unary rfl _


variable (G p pair k)

abbrev spot (w : G.Cut k) :=
  (G.markings pair).usual (G.side k.1) k.2.1 w

lemma charge (f) :
    (C).pan.charge f = ∑ w, (G.slab p k w).mass * f (spot G pair k w) :=
  sum_unary rfl _

abbrev kit (lever : Lever) (gear : Gear b) : (C).pan.Kit b :=
  ⟨lever, fun _ => gear⟩

lemma score (lever : Lever) (gear : Gear b) (q s) :
    (kit G p pair k lever gear).score q s = ∑ w,
      (G.slab p k w).length *
        gear.score lever q (MeterTree.Tape.read (s (spot G pair k w))) :=
  sum_unary rfl _

abbrev slice (c : (G.markings pair).Command b) (wage portion : ℝ) : (C).pan.Slice b where
  toCommand := c
  wage := wage
  portion := portion

variable {G p pair k} {c : (G.markings pair).Command b} {wage portion : ℝ}

local notation "e" => slice G p pair k c wage portion

lemma valid {L B} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hc : c.Regular B) (hw : wage ∈ Set.Icc L⁻¹ L) (hp : portion ∈ Set.Icc (0:ℝ) 1) :
    (e).Valid L B :=
  ⟨hc, hw, hp, ⟨le_rfl,hB⟩, ⟨le_rfl,hL⟩, fun _ => rfl⟩

lemma use {q} (hq : Pie.Big b q) :
    (e).use q • (C).resources = (portion * wage) • point k := by
  rw [(e).use_unary hq rfl rfl, resources]


lemma fare (kit : (C).pan.Kit b) (q t i) :
    (e).fare kit q t i 0 = c.dose * (portion * (
      wage * ∑ w, (G.slab p k w).mass * i.price (spot G pair k w)
        + t * c.tax * (kit.score q c.aim - kit.score q i.song))) := by
  have : (C).pan.normal 0 = 0 := by simp [Pan.normal]
  rw [Pan.Slice.fare, charge, this, mul_zero, zero_add, ite_eq_left (by rfl)]

lemma bite (hg : (C).pan.Good p)
    {D K u t} {X : G.Plates l}
    {i : (G.markings pair).Invoice b} (h : i.Small K (t*c.tax))
    (hr : ∀ d, (G.markings pair).Receives D (G.side d) (X d)
      (u * (K * (t*c.tax))) i.song (i.cost u)) :
    (e).Bite D ((C).inputs X) ((C).output X) K u t i 0 := by
  refine ⟨h, ?_⟩
  rw [show (e).limit = 0 by rfl, mul_zero, mul_zero]
  simp only [Pi.zero_apply, mul_zero]
  refine ⟨fun w => ⟨fun _ => (X k.1).frame w, fun _ => hr _ _ _, ?_⟩, fun _ _ => rfl,
    fun _ => by simp⟩

  intro _ _ hit
  refine ⟨fun _ j => (X k.1).traj_eq_take (w := w) (hg.sorted j).toReady ?_,
    fun h => by cases h⟩
  have color : ((C).pan.dial j).color = S.clock.variantColor (G.color k.1) k.2.2 := by
    simp only [cup, dial]; split <;> rfl
  rw [color]; exact hit

end Cup
end Garland
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pie

lemma sum_point {A : Type} [Fintype A] (f : A → ℝ) :
    ∑ a, f a • point a = f := by
  classical
  ext a
  simp [point_eq, Pi.single_apply, Finset.sum_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.Pie
