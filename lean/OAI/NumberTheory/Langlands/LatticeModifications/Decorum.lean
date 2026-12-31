module

public import OAI.NumberTheory.Langlands.LatticeModifications.EaglePass
public import OAI.NumberTheory.Langlands.LatticeModifications.Observer
public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Ties
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portable

/-!
# Tying the knot

Two ordinary invoices can be rendered compatible at the summit
if they represent wage functions close on actual imprints,
with compatible market prices. Only requires clearance against the
first width.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Peak Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}

structure Summit.Decorum (σ : Summit t Ω) : Prop where
  epoch : Nonempty σ.A.Epoch
  generous : σ.Generous
  ties {G J : Face}
    {m : Brocade t.air.shape} {c : m.Seal σ.A.D} {c' : m.Seal t.D.A.D}
    {n j a} {px py ux uy φx φy X Y p q hx} {r δ : ℝ} :
    m.Trade σ.A c n →
    (∀ b U, m.Portable t.D.A (σ.view b) c' c n U) →
    Regalia.Homog a j →
    m.Dresses (t.dial px) c' n a ux φx X p →
    m.Dresses (t.dial py) c' n a uy φy Y q →
    m.Clearance (t.dial px) ux hx r →
    0 ≤ δ →
    (∀ d : l.Imprint Ω, ‖φx d.left - φy d.right‖ ≤ δ) →
    σ.Ties hx (t.crate (G:=G) px X) (t.crate (G:=J) py Y) p q (a.budget j r) δ

def Sovereign.Proper (b : Sovereign) := b.Every fun σ => σ.Decorum

end OAI.NumberTheory.Langlands.LatticeModifications
