module

public import OAI.NumberTheory.Langlands.AG.HeightTransport
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Charged

/-!
# Positivity and valuation transfer criteria
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Farm

/-- Mapping criterion: lift valuation rings centered over the special
fibre (or generically). -/
def Map.LiftsVal {M : Farm O} {N : Farm P} (f : N.Map M) : Prop :=
  ∀ A : ValEnv R.k, IsAlgClosed A.K →
    ∀ x : M.space A.R, M.param.val x ≠ 0 → ∃ y, f.map.app y = x

end Farm

namespace Crewed

class PermitAPI (S : Shape R) : Prop where
  cultivate {O : Layer S} {M : Farm O} (m : M.Climate)
    {Z : Space R.k} {f : M.space ⟶ Z}
    (v : ∃ L : VLine M.job.param, RelAmple f L.line.val)
    {X : Space R.k} {H : GD X} {i : X ⟶ Z}
    (hx : Charted X) (air : H.Airy) (tiles : H.Tiled) (closed : ClosedImm i)
    {g : M.special.space ⟶ X} (a : GD.Map M.special.gd H g)
    (cart : a.Cart) (sq : g ≫ i = M.spIncl ≫ f) :
    M.special.gd.Tiled ∧ ∀ w ∈ H.positive, M.Charged (EPicR.pull a w)
  transfer {O P : Layer S} {M : Farm O} {N : Farm P} {f : N.Map M}
    (l : f.LiftsVal) (m : M.Climate) (n : N.Climate)
    (w) (hw : N.Charged (EPicR.pull f.special.gdMap w))
    {r s : ℝ} (eqn : r = (f.layer.e : ℕ) * s) :
    f.transplant.Transfer r s

end Crewed

alias Farm.Climate.cultivate := PermitAPI.cultivate
alias Farm.Map.LiftsVal.transfer := PermitAPI.transfer

namespace Farm

lemma Climate.day [ClimateAPI S] {M : Farm O} (m : M.Climate)
    (air : M.special.gd.Airy) (flat : Flat M.special.gd.src)
    (tiles : M.special.gd.Tiled) {d} (short : M.special.gd.Short d) :
    M.Day d :=
  ⟨m.sees, m.good, m.center, m.rows, m.sp, air, tiles, flat, short⟩

/-- A way to prove the lifting condition through a square, e.g.
when the vertical maps are modifications. The `Transport`
hypotheses can be obtained by `PQPProper.transport`. -/
lemma Map.liftsVal {M : Farm O} {N : Farm P} (f : N.Map M)
    {X Y : Space R.k} {g : Y ⟶ X}
    {H : GD X} {I : GD Y} {t : Parameter H} {u : Parameter I}
    {a : M.space ⟶ X} {b : N.space ⟶ Y}
    (sq : f.map ≫ a = b ≫ g)
    (ta : t.Transport a) (tb : u.Transport b)
    (ha : M.param.Away t a)
    (l : ∀ A : ValEnv R.k, IsAlgClosed A.K →
      ∀ x : X A.R, t.val x ≠ 0 → ∃ y, g.app y = x ∧ u.val y ≠ 0) :
    f.LiftsVal := by
  intro A h x hx
  have hn := ha.ne A hx
  obtain ⟨y,e,ny⟩ := l A h _ hn
  obtain ⟨z,hz⟩ := (tb A y ny).exists
  refine ⟨z,(ta A _ hn).unique ?_ rfl⟩
  change (f.map ≫ a).app z = _
  rw [sq,comp_app,hz,e]

end Farm
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
