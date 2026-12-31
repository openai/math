module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EchoLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Channel
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Replay

/-!
# Shift and replay across Era farms
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac


section
variable {N N' C : Type*} [Category* C] {T : Tram N C} {T' : Tram N' C}
  {P : Port T T'} {m n : N} {m' n' : N'} {F F' G G' : Face}

private lemma incl_across (e : F = F')
    (h : CommSq (T.incl F m n) (P.move F m m') (P.move F n n') (T'.incl F m' n')) :
    CommSq (T.incl F m n) (P.across e m m') (P.across e n n') (T'.incl F' m' n') := by
  cases e; exact h

private lemma enter_across (e : F = F') (v : G = G')
    (h : CommSq (T.enter F G m) (P.move F m m') (P.move G m m') (T'.enter F G m')) :
    CommSq (T.enter F G m) (P.across e m m') (P.across v m m') (T'.enter F' G' m') := by
  cases e; cases v; exact h
end
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {P P' : Type*} [Canvas P] [Canvas P'] [Preorder P] [Preorder P']
variable {a : S.Farm U P} {c : T.Farm V P'} {ρ : Face → Face}

variable {w : P → P' → Prop}

namespace Depot

structure Passage (D : Depot K) (k : Shift x b y) (β : TempoBand U) (γ : TempoBand V)
    (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ) (a : S.Farm U P) (c : T.Farm V P')
    (w : P → P' → Prop) (ρ : Face → Face) : Prop where
  left : D.Proud x β p s a ρ
  right : D.Proud y γ q s c ρ
  connected : (k.seam β γ a c w).Connected
  ignited : k.Ignited p q
  lets {z z'} : (k.seam β γ a c w).Match z z' →
    ∃ r, k.Lets β γ (a.patch z) (c.patch z') (shape z) r

namespace Passage
variable (h : D.Passage k β γ p q s a c w ρ)
include h

lemma air {d z m d' z' m' i i'} (u : (k.seam β γ a c w).Lift d z m d' z' m')
    (e : shape i = shape i') (t : (a.zone β).Active d z i) (t' : (c.zone γ).Active d' z' i') :
    ∃ r, k.Air p q s (ρ (shape i)) m m' r := by
  obtain ⟨_,g⟩ := h.lets u.pal
  have r := g.rate (h.left.under u.src.toLayout)
    (u.pal.shape ▸ h.right.under u.tgt.toLayout) u.sync u.src.works u.tgt.works
    (h.left.ne t.pal) (h.left.covers t)
  exact ⟨_, h.ignited,(h.left.age u.src t).grown,
    e ▸ (h.right.age u.tgt t').grown,u.lifts,r⟩

lemma valid [Theme.GrowLaw] [CableKit] (l : D.BasicLaw) :
    ((D.send k).see ρ).Valid (k.seam β γ a c w) where
  left := h.left.tram l
  right := h.right.tram l
  fit := Shift.fit h.left.valid h.right.valid h.connected h.ignited.stable
    (fun u t => (h.lets u).choose_spec.passage (h.left.under t))
  incl u v e i j t t' r r' := by
    obtain ⟨_,f⟩ := h.air u e.shape t t'
    obtain ⟨_,g⟩ := h.air v e.shape r r'
    have j' := h.right.incl j t' r'
    rw [← e.shape] at j'
    exact incl_across _ (l.air.incl f g (h.left.incl i t r) j')
  enter u e e' t t' r r' i j := by
    obtain ⟨_,f⟩ := h.air u e.shape t t'
    obtain ⟨_,g⟩ := h.air u e'.shape r r'
    have j' := h.right.gate u.tgt t' r' j
    rw [← e.shape,← e'.shape] at j'
    exact enter_across _ _ (l.air.enter f g (h.left.gate u.src t r i) j')

end Passage

structure Revival (D : Depot K) (x : Years K S) (f : V.Reindex U)
    (β : TempoBand U) (γ : TempoBand V)
    (p : x.Buttons) (s : ℕ → ℕ) (a : S.Farm U P) (c : (S.pull f).Farm V P')
    (w : P → P' → Prop) (ρ : Face → Face) : Prop where
  left : D.Proud x β p s a ρ
  right : D.Proud (x.pull f) γ (p.pull f) s c ρ
  connected : (Theme.replay f β γ a c w).Connected
  opens {z z'} : (Theme.replay f β γ a c w).Match z z' →
    ((a.patch z).pull f).Opens (c.patch z') γ (shape z')

variable {f : V.Reindex U} {c : (S.pull f).Farm V P'}

lemma Revival.valid [Theme.GrowLaw] (h : D.Revival x f β γ p s a c w ρ)
    (l : D.BasicLaw) (e : D.EchoLaw) :
    ((D.twice x f).see ρ).Valid (Theme.replay f β γ a c w) where
  left := h.left.tram l
  right := h.right.tram l
  fit := Theme.replay_fit h.left.valid h.right.valid h.connected
    (fun u t => h.opens u (h.right.under t))
  incl u v eq i j t t' r r' := by
    have j' := h.right.incl j t' r'
    apply incl_across
    rw [u.lifts,v.lifts] at j' ⊢
    rw [← eq.shape] at j'
    exact e.replay.incl (h.left.incl i t r) j'
  enter u eq eq' t t' r r' i j := by
    have j' := h.right.gate u.tgt t' r' j
    apply enter_across
    rw [u.lifts] at j' ⊢
    rw [← eq.shape,← eq'.shape] at j'
    exact e.replay.enter (h.left.gate u.src t r i) j'

end Depot
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
