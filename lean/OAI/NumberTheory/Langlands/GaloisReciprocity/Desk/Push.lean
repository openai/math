module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk

/-!
# Push API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Push


variable {t : Terrain} {D E I : Desk t}

/-- Identity push. -/
protected def id (D : Desk t) : D.Push D where
  h := .id D.H.toRankPP
  s := .id D.S.toRankPP
  f := .id D.F.toRankPP
  w p := .id (D.wheel p).toRankPP
  s_hs _ := rfl
  f_sf _ := rfl
  w_read _ _ _ _ := rfl
  switch := id

/-- Composition. -/
def comp (g : E.Push I) (u : D.Push E) : D.Push I where
  h := g.h.comp u.h
  s := g.s.comp u.s
  f := g.f.comp u.f
  w p := (g.w p).comp (u.w p)
  s_hs x := by simp only [RankPP.Emb.comp_app, s_hs]
  f_sf x := by simp only [RankPP.Emb.comp_app, f_sf]
  w_read _ _ _ _ := by simp only [RankPP.Emb.comp_app, w_read]
  switch h := g.switch (u.switch h)

variable (g : E.Push I) (u : D.Push E)

@[simp] theorem comp_h : (g.comp u).h = g.h.comp u.h := rfl
@[simp] theorem comp_s : (g.comp u).s = g.s.comp u.s := rfl
@[simp] theorem comp_f : (g.comp u).f = g.f.comp u.f := rfl
@[simp] theorem comp_w (p) : (g.comp u).w p = (g.w p).comp (u.w p) := rfl

@[simp] theorem id_h : (Push.id D).h = .id D.H.toRankPP := rfl
@[simp] theorem id_s : (Push.id D).s = .id D.S.toRankPP := rfl
@[simp] theorem id_f : (Push.id D).f = .id D.F.toRankPP := rfl
@[simp] theorem id_w (p) : (Push.id D).w p = .id (D.wheel p).toRankPP := rfl

theorem f_hf {a} (x : D.H.pred a) : u.f (D.hf x) = E.hf (u.h x) := by
  simp only [Desk.hf, RankPP.Emb.comp_app, f_sf, s_hs]

theorem horiz {a} {x : D.F.pred a} : D.Horiz x → E.Horiz (u.f x) := by
  rintro ⟨y,rfl⟩
  exact ⟨_, (u.f_hf y).symm⟩

/-- A pitch extension after pushing also qualifies downstairs. -/
def pitch {p} (q : E.Pitch p) : D.Pitch p where
  ambient := q.ambient
  lift := q.lift.comp (u.w p)
  focus := q.focus.comp u.f
  focus_sf x := by simp only [RankPP.Emb.comp_app, f_sf, q.focus_sf, w_read]
  switch h := by
    simp only [RankPP.Emb.comp_app, w_read]
    exact q.switch (u.switch h)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Push
