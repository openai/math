module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.State
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Leaf

/-! # Incidence on one marking of a center -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Wall AG AG.Space Rialto _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {Q : (g.shape g.base).Center}
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [AG.Orientation (l.roster Unit).k]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

/-- Stamp of a bare/marked center. -/
abbrev Subject (Q : (g.shape g.base).Center) := Option Q.Quill

variable (s : Subject Q)

def locus : Subject Q → Space (l.roster Unit).k
| none => Q.carpet
| some z => (Q.trim z).C

def mount : (s : Subject Q) → locus s ⟶ Q.carpet
| none => 𝟙 Q.carpet
| some z => Q.pleat z

def coat : (s : Subject Q) → Powers g → A (locus s)
| none => fun _ => 1
| some z => Q.curl z

abbrev Peg (l : S.Scope p) (a : ℕ) :=
  Postmark (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).σ a

variable {s}

lemma leaf {a : ℕ} {j : (l.roster Unit).J} (h : (j⁻¹).gauge.Bounded a)
    (shoot : Q.Shoot (mount s)) :
    ∃ (ζ : Peg l a) (_tie : ζ.Seal j⁻¹) (u v : ℕ) (k : MarkRange (plan g).word a u v)
      (w : shoot.Leaf k ζ), w.Based j⁻¹ := by
  obtain ⟨ζ,tie⟩ := Postmark.exists_seal_iff.mpr h
  let u := 2 * (a + (plan g).word.length) + 1
  let v := u + a + a
  have k : MarkRange (plan g).word a u v :=
    ⟨le_rfl,by simp [v]⟩
  exact ⟨ζ,tie,u,v,k,shoot.leaf_exists tie⟩

variable (s)
  [Good (pt (l.roster Unit).k)]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [JetOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkerOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

/-- The incidence kernel for the marking group:

* no incidence off the bounded pegs;
* otherwise the integral on the sheet for this peg, on the indicated center.

All ranges/shoots/leaves allowed (in particular based ones). -/
structure Stamp {a : ℕ} (x : (g.shape g.base).Scroll () a)
    (e : Powers g) (r : (l.roster Unit).J → ℂ) : Prop where
  off (j) : ¬ (j⁻¹).gauge.Bounded a → r j = 0
  period {j} {ζ : Peg l a} (tie : ζ.Seal j⁻¹)
      {u v : ℕ} {k : MarkRange (plan g).word a u v}
      (shoot : Q.Shoot (mount s)) (w : shoot.Leaf k ζ) :
    r j = shoot.period w x (coat s e)

variable {a : ℕ} {x : (g.shape g.base).Scroll () a}
  {e : Powers g} {s}
  {r r' : (l.roster Unit).J → ℂ}

lemma Stamp.unique (sh : Q.Shoot (mount s))
    (h : Stamp s x e r) (k : Stamp s x e r') : r = r' := by
  funext j
  by_cases hb : (j⁻¹).gauge.Bounded a
  · obtain ⟨_,tie,_,_,_,w,_⟩ := leaf hb sh
    rw [h.period tie sh w, k.period tie sh w]
  · rw [h.off j hb, k.off j hb]

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

