module

public import OAI.NumberTheory.Langlands.Active.EscortActive
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads

/-! # Active scalars on seed edges -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply Filter
open scoped Ac

private theorem seen {N C : Ac.{0}} [Tensor N] (P : Apron N)
    {F : AF N C} (A : Active F) (s : Mor (F (tUnit N)) (F (tUnit N)))
    {x g} (h : P.Sees A (A.impulse s x) g) :
    g = A.impulse s (P.plug x) := by
  unfold Apron.Sees at h
  rw [A.impulse_wl, A.impulse_natural] at h
  exact (F.map_isIso (P.fit x).hom_isIso).cancel_left.mp h.symm

namespace Cache.Fanfare

variable {I : Type} (M : Machine I)

abbrev Blip (B : I → Bench) :=
  ∀ i, (B i).Arr (tUnit _) (tUnit _)

def plop (s : Blip M.bench) (a : Grain M.N) : Shoot M a a :=
  Shoot.fromWire M a a rfl (fun i => (M.bench i).A.impulse (s i) _)

/-- Fire the seed scalar in arbitrary annual context. -/
theorem plop_fire [Rollout.Tools] (s : Blip M.bench) (a : Grain M.N)
    (i : I) (p q : Pkt (M.N i) Grade) :
    Rollout.edge M i p ((plop M s a).val i) q =
      (M.bench i).A.impulse (s i) (Rollout.w M i p (a.atom i) q) :=
  seen (Rollout.apron M i p (a.atom i).g q) _ _ (Rollout.sees_add M i p _ q _)

variable {M}

def Hush (H : Hedge M) (s : Blip M.bench) : Prop :=
  ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (s i)

def Hush.sound {H : Hedge M} {s} (h : Hush H s) (o : H.Open)
    (a : Grain M.N) : H.Arrow a a where
  shoot := plop M s a
  legal := o.fromWire rfl (h.mono fun i hi =>
    ((M.bench i).s.supports_passive _ _).seq
      ((hi.wl _).seq ((M.bench i).s.supports_passive _ _)))

end Cache.Fanfare
end OAI.NumberTheory.Langlands.LatticeModifications
