module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Receipt
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Routing
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Views
import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic

/-!
# A manifest of receipts for a run

Yields the Bay and Routing. At each width we work in a panel session,
in which the active flags have a realization through the views.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Sight _root_.Filter Topology
open Panel.Session (ofNormal)

structure Manifest (r : Run) {X : GradeSeq.{0,0} UFrame.omega}
    (M : ∀ i, Signals (r.Page i) (X.sys i)) where
  get (i) : Receipt r.c (r.t i) (M i)
  ok (i) : (get i).OK

namespace Manifest

variable {r : Run} {X : GradeSeq.{0,0} UFrame.omega}
  {M : ∀ i, Signals (r.Page i) (X.sys i)} (m : Manifest r M)

def bay : Bay r where
  W₁ i := (m.get i).W₁
  S := {
    sys := fun i => (m.get i).S
    bound := ⟨1, .of_forall fun i => by
      rw [← (m.get i).lens.plain.mass_eq, (m.get i).lens.mass]⟩ }
  B := {
    shares := fun i => (m.get i).B
    tendsto_total := tendsto_const_nhds.congr (fun i => (m.ok i).total.symm) }
  γ i := (m.get i).γ
  near i := (m.ok i).near

def routing : m.bay.Routing X where
  G i := (m.get i).G
  H i := (m.get i).H
  ρ i := (m.get i).ρ
  L := ⟨fun i => (m.get i).lens⟩
  base i := (m.get i).base

def W₀ : ℕ → PosReal := fun i => (m.get i).W₀

theorem resident_W₀ (θ : r.Ship) : m.bay.Resident m.W₀ θ :=
  (m.bay.resident_W₁ θ).mono (.of_forall fun i => (m.ok i).le)

theorem divide : Nonempty (WidthDiv UFrame.omega m.W₀ m.bay.W₁) := by
  choose n hn using fun i => (m.ok i).divide
  have hp i : 0 < n i := by
    by_contra! h
    have he := hn i
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at he
    exact (m.get i).W₀.property.ne' he
  exact ⟨⟨fun i => ⟨n i,hp i⟩, .of_forall fun i => (hn i).trans (mul_comm ..)⟩⟩

variable (w : ℕ → PosReal)

abbrev desk : Panel.Session UFrame.omega r.Page :=
  ofNormal _ (fun i => (m.get i).P (w i))

theorem sparse (i) : ((m.desk w).P i).Sparse := (m.ok i).sparse _

theorem rate (i) : ((m.desk w).P i).rate = r.c.rate (r.t i) :=
  ((m.get i).P (w i)).rate_eq

def views : Views (m.desk w) M m.routing.L w :=
  ⟨fun i => (m.get i).view _, fun i => ((m.get i).P _).len_X⟩

def high (θ : r.Ship) : (m.desk w).Layouts m.bay.Mark :=
  fun i => (m.get i).high _ (θ i)

theorem lanes (θ : r.Ship) :
    (m.views w).Lanes (m.routing.route θ) (m.high w θ) :=
  .of_forall fun i => (m.ok i).lane _ _

private theorem vanishes (r : Run) :
    Tendsto (fun i => (1 : ℝ) / r.t i) UFrame.omega.f (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp r.t_ultra)

theorem high_clean {θ} (h : m.bay.Resident w θ) :
    (m.desk w).Clean (m.high w θ) :=
  .of_rate (vanishes r) (Eventually.mono h fun i hi => (m.ok i).defect _ _ hi)

theorem sound : m.routing.Sound where
  full h := (m.lanes _ _).clean_iff.mp (m.high_clean _ h)
  clear i := (m.ok i).clear
  strength i := (m.ok i).strength

abbrev key (k : r.C.Ax) (i) := (m.get i).Key k

def low (k : r.C.Ax) : (m.desk m.W₀).Layouts (m.key k) :=
  fun i => (m.get i).low k

theorem low_clean (k : r.C.Ax) : (m.desk m.W₀).Clean (m.low k) :=
  .of_rate (vanishes r) (.of_forall fun i => (m.ok i).defect_low _)

def coin (k : r.C.Ax) (i) : m.key k i → r.c.Coin k :=
  (m.get i).coin k

theorem stitch (k) (θ : r.Ship) (hθ : ∀ i, (θ i).j ≤ r.J i) :
    ∃ (E : ℕ → Type) (_ : ∀ i, Fintype (E i))
      (a : ∀ i, E i → m.key k i)
      (b : ∀ i, E i → m.bay.Mark i)
      (N : (m.desk m.W₀).Layouts E),
    (∀ i e, r.c.Reach (r.t i) (θ i).j (m.coin k i (a i e)).u
      (m.bay.label i (θ i) (b i e))) ∧
    (m.desk m.W₀).Clean N ∧
    (m.desk m.W₀).Refines N (m.low k) a ∧
    (m.desk m.W₀).Refines N (m.high m.W₀ θ) b := by
  choose E inst a b N he hd ha hb using fun i => (m.ok i).stitch k _ (hθ i)
  exact ⟨E,inst,a,b,N,he, .of_rate (vanishes r) (.of_forall hd),
    .of_rate (vanishes r) (.of_forall ha), .of_rate (vanishes r) (.of_forall hb)⟩

end Manifest

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
