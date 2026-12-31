module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT
open AG Filter Lab Setting Lamp Mint Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {rad : ℕ} {d : Dial S σ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ} {x : Input S i rad}
    {p : Plan A d i j e x} {P : A.D.Batch}
    {K : Finset ℤ} {v : ℤ} {Y : A.Rig}
    {y : (A.alcove d).shelf.Active Y}

namespace Plan

variable (p)

theorem cheap {z t r}
    (cheap : p.offer.q.dir.Cheap p.offer.script t r (p.offer.q.dir.old.vec z))
    (a : p.offer.House P K v (A.alcove d) y) (k) :
    ((A.alcove d).q Y).dir.Cheap (a k).load t r (((A.alcove d).q Y).dir.old.vec z) := by
  have e := cheap.pass_old (a k).leg.pass
  have e' : rx (Chord.refl A σ).width z = z := Counter.Map.wd_id (P := p.offer.q) z
  simp [e'] at e
  exact e
-- Combine with p.recipe.issued to select rate from z.

/-- A simultaneous choice of actual activations at Rig Y
(one activation per request). -/
structure Play (P : A.D.Batch) (K : Finset ℤ) (v : ℤ) (Y : A.Rig) where
  act : P.I × K → p.model.Arrow Y.cell
  reads (k) : Turns (p.choice (k.2.val + v) (P.plaque k.1)) (act k)

lemma play (a : p.offer.House P K v (A.alcove d) y) :
    Nonempty (p.Play P K v Y) := by
  choose f u _ using p.activated a
  exact ⟨⟨f,u⟩⟩

namespace Play
variable {p} (h : p.Play P K v Y)

def map (k : P.I × K) : p.offer.q.Map ((A.alcove d).q Y) :=
  ⟨.id,(h.act k).transplant.fee⟩

/-- When applicable, this is pull of the script by the activation:
depth and vector both transported by the genuine fee map;
order, Old width unchanged. -/
def script (healthy : ((A.alcove d).q Y).Healthy) (k) (g : (h.map k).Good) :=
  (g.deskHom healthy).script p.offer.script

variable [ScanAPI R] (b : A.Body) (a : p.offer.House P K v (A.alcove d) y)

include b a

lemma same (k) : h.map k = (a k).leg.map := by
  obtain ⟨f,u,e⟩ := p.activated a k
  have w := b.activate_uniq (p.year.2.1.reed_valid i Unit) (h.reads k) u
  exact Counter.Map.ext (a k).leg.base.symm
    ((congrArg (fun g => g.transplant.fee) w).trans e)

lemma pull (k) : (h.map k).Good := by
  rw [h.same b a k]
  exact (a k).leg.good


lemma load (k) : ∀ g, h.script ((A.alcove d).quote Y y).healthy k g = (a k).load := by
  unfold script
  rw [h.same b a k]
  exact fun _ => rfl

end Play
end Plan

open Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ScanAPI R]

/-- Every menu is realized by activation of the recipe. At
all sufficiently high testing geometries, *every* simultaneous
choice of genuine activations at those selectors correctly measures.
Together with `Play.load`, this also lets one freely replace any
`House` pricing by script pulls (thus also rate estimates etc).
 -/
theorem Compact.play (u : Compact A d i j e) (b : A.Body)
    (m : p.offer.Menu P K v) (c) {t : (A.alcove d).Spot → ℂ}
    (rep : measure A d i j e (MarkCH.inject A.D.stepRep x (P.step c)) = t) :
    ∀ᶠ Y : A.Rig in atTop,
      ∃ y : (A.alcove d).shelf.Active Y,
        Nonempty (p.Play P K v Y) ∧
        ∀ h : p.Play P K v Y,
        ∃ g : ∀ k, (h.map k).Good, ∀ M : Meter ((A.alcove d).q Y),
          t ⟨Y,y,M⟩ = ∑ k, P.factors K c k •
            M.eval (h.script ((A.alcove d).quote Y y).healthy k (g k)) := by
  filter_upwards [u.active,u.cooks p m,u.reads p m c rep] with Y y r d
  obtain ⟨a⟩ := r y
  refine ⟨y,p.play a,fun h => ⟨h.pull b a,fun M => ?_⟩⟩
  rw [d a M]
  simp_rw [h.load b a]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
