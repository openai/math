module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Passage.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.PaidPlay

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Opal

open _root_.CategoryTheory AG Space Ordnance

variable {R : Roster} {S : Shape R} {A B : Ordnance S}
    {σ τ : Type} [Finite σ] [Finite τ] {d : Dial S σ} {w : Dial S τ}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {e : ℕ+} {X : (A.usingLabels B.D).Rig} {Y : B.Rig}

open Filter WT Lamp Mint Lab

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R] {i : R.I} {j : ℕ} {k : (S.profile i).Aux → ℕ}
    {rad : ℕ} {W : Input S i rad}
    {u : Plan (A.usingLabels B.D) d i j k W}
    {P : B.D.Batch} {K : Finset ℤ} {v : ℤ}

/-- Casting a shadow at a finer permission (through any Gem). -/
structure ShadowPlan (B : Ordnance S) (e : ℕ+) (w : Dial S τ) (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))
    (u : Plan (A.usingLabels B.D) d i j k W) where
  cell : B.Cell (u.year.2.1.layer i Unit)
  gem : Gem e u.model cell
  recipe : (homePost B w u.year.2.1 i Unit).Recipe j (u.year.2.1.legend i k W) cell
  high : B.floor ≤ A.floor
  shadow : Shadow f gem u.recipe recipe

lemma Zoom.shadowPlan [Full S] (z : Zoom A B e) (b : B.Body) (v : w.Valid)
    (inc : d.Includes w f) (u : Plan (A.usingLabels B.D) d i j k W) :
    Nonempty (ShadowPlan B e w f u) := by
  obtain ⟨V,⟨g⟩⟩ := z.rise u.cell
  obtain ⟨t,h⟩ := Full.shadow b v inc g u.recipe
  exact ⟨V,g,t,z.floor,h⟩

namespace ShadowPlan

variable (r : ShadowPlan B e w f u)

def plan : Plan B w i j k W :=
  ⟨⟨u.year.1,u.year.2.1,r.high.trans u.year.2.2⟩,r.cell,r.recipe⟩

lemma menu (m : u.offer.Menu P K v) : r.plan.offer.Menu P K v :=
  ⟨m.test,m.large⟩

-- Reduce compatibility to a square on counter maps.
omit [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelBase R] [ReelLegend R] in
private lemma transport {P Q : Counter S σ} {P' Q' : Counter S τ}
    {i : P.Map Q} {s : P.Map P'} {j : P'.Map Q'} {l : Q.Map Q'}
    (q : Q.Healthy) (p' : P'.Healthy) (q' : Q'.Healthy)
    (gi : i.Good) (gs : s.Good) (gj : j.Good) (gl : l.Good)
    {m n} (h : (gs.deskHom p').script m = n)
    (e : l.comp i = j.comp s) :
    (gl.deskHom q').script ((gi.deskHom q).script m) = (gj.deskHom q').script n := by
  rw [← h, ← Desk.Hom.script_comp, ← gl.deskHom_comp,
    ← Desk.Hom.script_comp, ← gj.deskHom_comp]
  simp only [e]

variable [LandAPI S] [ChartedAPI R.k] [ScanAPI R] [PlateauAPI R]
    (p : Passage e X Y)
    (a : (A.usingLabels B.D).Body) (b : B.Body) (inc : d.Includes w f)
    (x : ((A.usingLabels B.D).alcove d).shelf.Active X)
    (y : (B.alcove w).shelf.Active Y)

/-- Through a passage from X to Y, transporting the earlier activation
to Y gives exactly the script of the shadow activation. -/
theorem script (m : u.Play P K v X) (n : r.plan.Play P K v Y)
    (t) (g : (m.map t).Good) (h : (n.map t).Good) :
    (p.leg a b inc x y).hom.script (m.script x.healthy t g) =
      n.script y.healthy t h := by
  refine transport x.healthy r.recipe.healthy y.healthy g r.shadow.good h
    (p.leg a b inc x y).good r.shadow.script (Counter.Map.ext rfl ?_)
  have c := p.square a b r.gem (u.year.2.1.reed_valid _ _) (m.reads t) (n.reads t)
  exact congrArg Relay.fee c

lemma load (m : u.offer.House P K v _ x) (n : r.plan.offer.House P K v _ y) (t) :
    (p.leg a b inc x y).hom.script (m t).load = (n t).load := by
  obtain ⟨i⟩ := u.play m
  obtain ⟨j⟩ := r.plan.play n
  rw [← i.load a m t (i.pull a m t), ← j.load b n t (j.pull b n t)]
  exact r.script p a b inc x y i j t ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.ShadowPlan
