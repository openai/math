module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Apiece
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.EyeFire

/-! Build a likeness from two-stage pinning. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Friendly.Apiece

open _root_.CategoryTheory DG PIT Supply Emission Bench Reservoir

lemma chain {C D : Type} [Category.{0} C] [Category.{0} D]
    (L : C ⥤ D)
    {a b a' b' : C} {c c' : D}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {u : a ⟶ b} {u' : a' ⟶ b'}
    {r : L.obj b ⟶ c} {r' : L.obj b' ⟶ c'}
    (p : f ≫ u' = u ≫ g)
    (q : L.map g ≫ r' = r ≫ h) (k : c ⟶ c') (e : h = k) :
    L.map f ≫ L.map u' ≫ r' = (L.map u ≫ r) ≫ k := by
  rw [← Category.assoc, ← L.map_comp, p, L.map_comp, Category.assoc, q,
    Category.assoc, e]

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable {R : River I} {x : CloudYears K S R.A} {U : UFrame I}
variable {W : Width} {F G : Face} {m : S.Records}
variable {h : Perch (x.years W) U F G m} {M : Type} {t : Trolley h M}
variable [GeneralizedBooleanAlgebra M]
variable {V : h.X.Obj → Prop} {n : Nick M h.X h.Y} {p : h.tX.Packet}


variable [Rollout.Tools] {f : t.Friendly n p} {i : h.Inlay V}
    {Γ : (h.X.full V).Obj ⥤ (Eff U R.P W).Obj}
    {L : (Eff U R.P W).Obj ⥤ h.Y.Obj}
    {moon : t.Eligible} {k : h.hedgeY.Oar}

def boost (a : f.Apiece i Γ) (l : Launcher moon k L)
    (still : h.Still k) (lock : Rivet (Stand.gen h.ey U G m)) :
    f.Likeness i (Γ ⋙ L) where
  pin v hv := L.mapIso (a.pin v hv) ≪≫ l.lit (f.cord v hv)
  edge {v w} hv hw e g _ hg hr := chain L
    (a.moves v w hv hw e g hg)
    (l.edge (f.cord v hv) (f.cord w hw) (f.weft hv hw e))
    _ (f.roll_weft moon still lock hv hw e hr)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Friendly.Apiece
