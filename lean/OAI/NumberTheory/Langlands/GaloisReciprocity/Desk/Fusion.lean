module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Push
public import OAI.NumberTheory.Langlands.RawPP.PPOps

/-!
# Fusion relation on desks

Contains just the fusion product assertions needed by measurement consumers:
unary independence, also unary versus graph-shaped for proving actions preserve
opposite cuts, independently pitched strong unary independence, and switches.
Each factor independently has *all* of its joint pitch ranks preserved by
the push, here probability ranks on the whole band; we aren't tracking
conditional (evaluation) ranks.
Cf. P8.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
open ArithmeticIntersections.Packet

variable {t : Terrain} {D E I J : Desk t}

/-- Oriented assertions of fusion (x-side unary and acting in switches). -/
structure FusionSide (l : D.Push I) (r : E.Push I) : Prop where
  indep (x : D.F.Single) (y : E.F.Single) : rk (l.f x ⊓ r.f y) = rk x * rk y
  binary (x : D.F.Single) (y : E.F.pred (bip Mat.one Mat.one)) :
    rk (l.f (D.F.prod x x) ⊓ r.f y) = rk x * rk y
  indep_read (p i j) (x : D.S.Single) (y : E.S.Single) :
    rk (I.read p i (l.s x) ⊓ I.read p j (r.s y)) = rk x * rk y
  switch (p i) {x x' : D.S.Single} (h : IsCompl x x') (y : E.F.Single) :
    I.Switch p i (l.s x) (l.s x') (r.f y)

/-- Two embeddings fuse. -/
structure Fusion (l : D.Push I) (r : E.Push I) : Prop where
  left : FusionSide l r
  right : FusionSide r l

variable {l : D.Push I} {r : E.Push I}

theorem Fusion.symm (h : Fusion l r) : Fusion r l := ⟨h.right, h.left⟩

theorem FusionSide.push (h : FusionSide l r) (u : I.Push J) :
    FusionSide (u.comp l) (u.comp r) where
  indep x y := by
    rw [Push.comp_f, Push.comp_f, RankPP.Emb.comp_app, RankPP.Emb.comp_app,
      ← u.f.app_inf, u.f.rk_app, h.indep]
  binary x y := by
    rw [Push.comp_f, Push.comp_f, RankPP.Emb.comp_app, RankPP.Emb.comp_app,
      ← u.f.app_inf, u.f.rk_app, h.binary]
  indep_read p i j x y := by
    rw [Push.comp_s, Push.comp_s, RankPP.Emb.comp_app, RankPP.Emb.comp_app,
      ← u.w_read, ← u.w_read, ← (u.w p).app_inf, (u.w p).rk_app, h.indep_read]
  switch p i _ _ hx y := u.switch (h.switch p i hx y)

theorem Fusion.push (h : Fusion l r) (u : I.Push J) :
    Fusion (u.comp l) (u.comp r) :=
  ⟨h.left.push u, h.right.push u⟩

variable {K : Desk t}

theorem FusionSide.pull (h : FusionSide l r) (u : J.Push D) (v : K.Push E) :
    FusionSide (l.comp u) (r.comp v) where
  indep x y := by
    simp only [Push.comp_f, RankPP.Emb.comp_app, h.indep, RankPP.Emb.rk_app]
  binary x y := by
    have hp : u.f (J.F.prod x x) = D.F.prod (u.f x) (u.f x) := by
      simp only [RawPP.prod, u.f.app_inf, u.f.app_pre]
    simp only [Push.comp_f, RankPP.Emb.comp_app, hp, h.binary, RankPP.Emb.rk_app]
  indep_read p i j x y := by
    simp only [Push.comp_s, RankPP.Emb.comp_app, h.indep_read, RankPP.Emb.rk_app]
  switch p i x x' hx y :=
    have hm : IsCompl (u.s x) (u.s x') :=
      hx.map (u.s.hom Mat.one).toBoundedLatticeHom
    h.switch p i hm (v.f y)

theorem Fusion.pull (h : Fusion l r) (u : J.Push D) (v : K.Push E) :
    Fusion (l.comp u) (r.comp v) :=
  ⟨h.left.pull u v, h.right.pull v u⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
