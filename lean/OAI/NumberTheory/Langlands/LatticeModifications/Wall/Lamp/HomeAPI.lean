module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomePost
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Haven
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Warm

/-!
# Public Lamp interface for the chamber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Ordnance Lab Mint WT

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {E : A.Edition σ}

/-- Node map of a palette map compatible with the cap. -/
def capMap {a b : ℕ} {q r : Eon} {h : q.Valid S a} {h' : r.Valid S b}
    {i : R.I} {α β : Type} [Finite α] [Finite β]
    (u : (h'.reed i β).Map (h.reed i α))
    (sub : Space.ptMap u.f ⁻¹' h.band i α ⊆ h'.band i β) :
    (h'.node i β).Map (h.node i α) :=
  ⟨u.f, u.eqv.map, sub⟩

class HomeAPI (R : Roster) [ReelBase R] [Subsingleton R.I] : Prop extends GlowAPI R where
  scan : ScanAPI R
  plateau : PlateauAPI R
  blink : BlinkLaw R
  post {S : Shape R} {A : Ordnance S} {σ} [Finite σ] {d : Dial S σ}
    (b : A.Body) (v : d.Valid)
    {a q} (h : Eon.Valid q S a) (le : A.floor ≤ q.l)
    (i : R.I) (α : Type) [Finite α] :
    (homePost A d h i α).Valid (A.alcove d)
  city {S : Shape R} {A : Ordnance S} {σ} [Finite σ] {d : Dial S σ}
    (b : A.Body) (v : d.Valid) (i : R.I) (a : ℕ)
    {l} (le : A.floor ≤ l) (bright : S.Bright l) (α : Type) [Finite α] :
    (homeCity A d i a l α).Wealthy ∧
    (homeCity A d i a l α).Gates ∧
    (homeLit A d i a l α).Valid (A.alcove d)
  straight {S : Shape R} {A : Ordnance S} {σ τ} [Finite σ]
    {d : Dial S σ} {e : Dial S τ}
    (body : A.Body) (v : d.Valid)
    {g} (into : (A.chamber d).Into (A.chamber e) g)
    {a b q r} {h : Eon.Valid q S a} {h' : Eon.Valid r S b}
    {i : R.I} {α β : Type} [Finite α] [Finite β] {j : R.JAll} {c : β → Option α}
    {u} (hu : h.Echoes h' i j c u) (sub) :
    (homePost A d h i α).Permits (homePost A e h' i β)
      (.plain A g) (fun x y => y.Reads j (R.pitch (j i)) c x (R.keystone q.t))
      (capMap u sub).roof

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
