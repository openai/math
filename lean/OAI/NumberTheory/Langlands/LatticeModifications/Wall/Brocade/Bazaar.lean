module

public import OAI.NumberTheory.Langlands.LatticeModifications.Swatch.Swatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Armed.Finesse

/-!
# A bazaar on a finite color space

For transporting fees we will need a market quoting every subunion
price at once. The direction of advancement is the **joint**
Ordnance's. Acceptance of any particular epoch irrelevant.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade

open Filter AG

variable {R : Roster} {S : Shape R}
variable (m : Brocade S)
variable {A : Ordnance S}
variable (c : m.Seal A.D)
variable (n : ℕ+)
variable (K : Swatch A.D.Stone)

structure Bazaar (X : A.Rig) where
  fee : Set K.Color → VDivR X.farm.param
  prices (s) : m.Prices c n (K.canvas s) X (fee s)

variable {m c n K}

lemma Trade.bazaar (h : m.Trade A c n) (coins : ∀ U ∈ K.coins, A.D.Coin U)
    (armed : A.Armed) (X Y : A.Rig) :
    ∃ Z, Nonempty (X.Arrow Z) ∧ Nonempty (Y.Arrow Z) ∧ Nonempty (m.Bazaar c n K Z) := by
  have := armed.finesse_neBot
  have : ∀ᶠ Z : A.Rig in atTop, ∀ s, ∃ e, m.Prices c n (K.canvas s) Z e := by
    rw [eventually_all]
    intro s
    obtain ⟨Z,e,p⟩ := h.issue (U:=K.canvas s)
      ⟨K.canvas_clopen (fun U u => (coins U u).clopen) _,
       K.canvas_fixed (fun U u => (coins U u).fixed) _⟩
    filter_upwards [eventually_ge_atTop Z] with Z' hZ
    obtain ⟨a⟩ := hZ
    exact ⟨_,h.up a p⟩
  obtain ⟨Z,p,x,y⟩ := (this.and ((eventually_ge_atTop X).and (eventually_ge_atTop Y))).exists
  choose f pr using p
  exact ⟨Z,x,y,⟨f,pr⟩⟩

variable {Z : A.Rig} (B : m.Bazaar c n K Z)

lemma Bazaar.union (h : m.Trade A c n) {s t} (d : Disjoint s t) :
    B.fee (s ∪ t) = B.fee s + B.fee t :=
  h.unique (B.prices _) (h.union (B.prices _) (B.prices _) (K.canvas_disjoint d))

lemma Bazaar.align (h : m.Trade A c n)
    {X : A.Rig} (u : X.Arrow Z) {U e}
    (p : m.Prices c n U X e) (mem : U ∈ K.coins) :
    u.transplant.fee e = B.fee (K.mark U) := by
  apply h.unique (h.up u p)
  simpa only [K.canvas_mark mem] using B.prices (K.mark U)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade
