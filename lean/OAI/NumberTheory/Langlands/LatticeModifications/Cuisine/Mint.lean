module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.ButtonsSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Baton
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Sash
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Packed
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Mints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

set_option autoImplicit false

open PIT Sleeve Supply Cube Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Payments redeemed at KS value when presented after a firm slot. -/
def Redeems (s : Station I)
    {p : Lamps M} (w : Wage s.U p Z)
    (y : Qty) (b : ℚ)
    {n : ℕ} {Y : Fin n → I → Tokens} {P : Battery M}
    (f : ∀ j, StepOp (Y j) P) : Prop :=
  ∀ x a,
    (∀ t : Vtx n, w.pose (x + level t • y) (a + level t • b)) →
    ∀ {A m E c}, 0 < c →
    Packed s f A m (fun t => x + level t • y) E c →
    w.Honors (strideBox f A E)
      (fun t => x + level t • y) (fun t => a + level t • b)

/-- Mintage in one pitch: a yearwise baton whose payments supply both
axis travel and KS redemption in the larger station. -/
def Mintage (s axis : Station I)
    {D ι : Type} [AddCommGroup D]
    (o : Office M D) (h : Heading D ι)
    {p : Lamps M} (w : Wage s.U p Z)
    (y : Qty) (b : ℚ) (charge : D) (n : ℕ) : Prop :=
  ∃ bat : Baton M, bat.Stock axis y ∧
    ∀ {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P},
      bat.Paid axis y f →
      RunsFee axis axis.Open o.duo h y charge (fun j => Op.ofStep (f j)) ∧
        Redeems s w y b f

namespace Mintage

variable {s axis : Station I}
    {D ι : Type} [AddCommGroup D]
    {o : Office M D} {h : Heading D ι}
    {p : Lamps M} {w : Wage s.U p Z}
    {y : Qty} {b : ℚ} {charge : D} {n : ℕ}

lemma narrow (m : Mintage s axis o h w y b charge n)
    (pose : Qty → ℚ → Prop) (le : ∀ x a, pose x a → w.pose x a) :
    Mintage s axis o h {w with pose} y b charge n := by
  obtain ⟨bat,stock,use⟩ := m
  refine ⟨bat,stock,?_⟩
  intro _ _ _ paid
  obtain ⟨run,redeem⟩ := use paid
  refine ⟨run,?_⟩
  intro x a g A m E c pos pack
  have u := redeem x a (fun t => le _ _ (g t)) pos pack
  refine ⟨?_, u.clears⟩
  exact fun s t e => ⟨(u.edges s t e).sends, (u.edges s t e).carries⟩

open Quest

variable {A : Type} {U : UFrame A} {B : A → Type}
    (u : Woof I U B)

@[instance_reducible]
def office (o : Office M D) (j) : Office (u.machine M j) D where
  lamp := u.lamp o.lamp j
  mask _ := o.mask _
  duo := u.duplex o.duo j

variable {u}

omit [Serre.Available] in
private lemma chooseD {J : Type} {T : J → Type} [∀ j, Nonempty (T j)] {l : Filter J}
    {P : ∀ j, T j → Prop} (h : ∀ᶠ j in l, ∃ x, P j x) : ∃ f : ∀ j, T j, ∀ᶠ j in l, P j (f j) :=
  ⟨fun j => Classical.epsilon (P j), h.mono fun _ e => Classical.epsilon_spec e⟩

lemma relay
    (hu : u.Holds axis.U) (ord : InOrder u)
    (hs : axis.Adjusted) (rates : o.duo.Rates axis h) (peer : o.duo.Peer axis h)
    {q : ∀ i, Lamps (u.machine M i)} (v : ∀ i, Wage (u.inner i) (q i) Z)
    (rows : ∀ᶠ i in U.f, Mintage (u.station s i) (u.station axis i)
      (office u o i) h (v i) y b charge n)
    (red : ∀ {Y : Fin n → I → Tokens} {P : Battery M} (f : ∀ j, StepOp (Y j) P),
      (∀ᶠ i in U.f, Redeems (u.station s i) (v i) y b (u.steps f i)) →
      Redeems s w y b f) :
    Mintage s axis o h w y b charge n := by
  unfold Mintage at rows
  have (i : A) : Nonempty (Baton (u.machine M i)) := ⟨fun _ _ _ => True⟩
  obtain ⟨t,g⟩ := chooseD rows
  obtain ⟨bat,sash⟩ := Sash.exists_of ord t
  refine ⟨bat, sash.stock hu (g.mono fun _ z => z.1), ?_⟩
  intro Y P f paid
  have quiet : PIT.Quiet axis Y := fun j => (paid.steps j).mono fun _ hj => hj.plain
  refine ⟨Quest.relay hu hs rates peer sash paid quiet ?_, red f ?_⟩
  · exact g.mono fun _ z p' _ => (z.2 p').1
  · filter_upwards [g, sash.paid hu paid] with i hi hp
    exact (hi.2 hp).2

end Mintage

/-- Bare cofinal mintage with one axis. `n` is the number of steps (typically
`totalDim + 1`). -/
def BareMint (s axis : Station I) (v : Viewer M)
    (r : Recipe s.U v.lamp Z) (wide : Qty → Prop) (n : ℕ) :=
  ∀ y, axis.F.Sunray y →
    Mintage s axis (bareOffice axis.F v) (bareHead axis.F) (r.wage wide) y 0 0 n

lemma BareMint.narrow {s axis : Station I} {v : Viewer M} {r : Recipe s.U v.lamp Z}
    {wide wide' : Qty → Prop} {n : ℕ} (m : BareMint s axis v r wide n)
    (le : ∀ x, wide' x → wide x) :
    BareMint s axis v r wide' n := by
  intro y hy
  exact (m y hy).narrow _ fun x _ h => ⟨le x h.1, h.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
