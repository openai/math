module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Margin
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MatchCarry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends

/-!
# Activated certificates

Voucher pull to an actual rig, with selector. This applies to ordinary
recipes, and also to the larger versions considered for smaller supports.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Mint Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ] {d : Dial S σ}

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

namespace Mint.Window

variable {X : Node R.k} {P Q : Counter S σ}

def refineBy (w : Window X P) (f : P.Refine Q) : Window X Q :=
  ⟨_, f.map.trans w.map⟩

structure Inherits (w : Window X P) (v : Window X Q)
    (s : P.desk.Script) (t : Q.desk.Script) : Prop where
  voucher {j α} : w.Voucher s j α → v.Voucher t j α
  witness {j x} : w.Matches s j x → v.Matches t j x
  smaller {Y : Node R.k} {u : X.Map Y} {y : Y.K} {j} :
    (w.backedBy u).Matches s j y → (v.backedBy u).Matches t j y

variable [CarryAPI R.toGround]

theorem inherits (w : Window X P) (s : P.desk.Script)
    (p : P.Healthy) (q : Q.Healthy)
    (f : P.Refine Q) (n : f.Nice) {g : P.Map Q}
    (h : g.Good) (eq : f.toMap = g) :
    w.Inherits (w.refineBy f) s ((h.deskHom q).script s) := by
  subst g
  have e {Z : Node R.k} (w' : Window Z P) :
      w'.Along (w'.refineBy f) (.refl _) f := ⟨.ofEq rfl rfl⟩
  constructor
  · intro j α v
    simpa only [Node.Map.pull_refl] using v.along (e w) n h p q
  · intro _ _ m
    simpa only [Node.Map.kPull_refl] using m.along (e w) n h q
  · intro Y u _ _ m
    simpa only [Node.Map.kPull_refl] using! m.along (e (w.backedBy u)) n h q

end Mint.Window

namespace WT

open Lamp Setting

variable [ReelBase R]
  {a : ℕ} {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  {y : Years S a A.floor} {α : (y.2.1.node i Unit).E}
  {x : (daily A d i y).cells}

namespace Post.Recipe

variable (r : (daily A d i y).Recipe j α x)

abbrev place (_ : (daily A d i y).Recipe j α x) :=
  (homeStreet A d y.2.1 i Unit).val x

abbrev frame (_ : (daily A d i y).Recipe j α x) :=
  (daily A d i y).win x

variable {P : A.D.Batch} {K : Finset ℤ} {t : ℤ} {Z : A.Rig}
    {z : (A.alcove d).shelf.Active Z}

def scan (δ) (c : Set A.D.D) :=
  y.2.1.light i (Dye.one δ (Plaques.flood r.offer.U c))

def visit (h : r.place.Arrow Z.cell) :
    Window (y.2.1.node i Unit) ((A.alcove d).q Z) :=
  r.frame.refineBy h.transplant

/-- For a term loaded on a rig: the visit via a cell arrow
realizing the selector carries the vouchers (and their witnesses). -/
def Activated (l : r.offer.House P K t (A.alcove d) z) (k : P.I × K) : Prop :=
  ∃ h : r.place.Arrow Z.cell,
    Turns (r.scan (k.2.val + t) (P.plaque k.1)) h ∧
    h.transplant.fee = (l k).leg.map.fee ∧
    (r.visit h).Voucher (l k).load j α ∧
    r.frame.Inherits (r.visit h) r.script (l k).load

theorem activated [CarryAPI R.toGround] (b : A.Body) (hd : d.Valid)
    (l : r.offer.House P K t (A.alcove d) z) (k) :
    r.Activated l k := by
  obtain ⟨h,w,g⟩ := (l k).booked True.intro
  let f : ((daily A d i y).q x).Refine ((A.alcove d).q Z) := h.transplant
  have n : f.Nice :=
    ⟨b.ok h, fun _ => ((chamber_valid b hd).pull h True.intro _).symm⟩
  have u : f.toMap = (l k).leg.map := Counter.Map.ext (l k).leg.base.symm g
  have e := r.frame.inherits r.script r.healthy z.healthy f n (l k).leg.good u
  exact ⟨h,w,g,e.voucher r.voucher,e⟩

end Post.Recipe

variable [ReelLegend R] {c : Input S i a}

theorem Plan.activated_voucher [CarryAPI R.toGround]
    (b : A.Body) (hd : d.Valid)
    (p : Plan A d i j e c) {P K t Z}
    {z : (A.alcove d).shelf.Active Z}
    (l : p.offer.House P K t (A.alcove d) z) (k) :
    p.recipe.Activated l k :=
  p.recipe.activated b hd l k

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
