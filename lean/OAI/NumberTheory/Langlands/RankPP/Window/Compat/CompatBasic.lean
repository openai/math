module

public import OAI.NumberTheory.Langlands.RankPP.Window.Compat
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankPP.Window.Compat

variable {C : Ac} {R : Type} [AddCommGroup R] [Mul R] [PartialOrder R]
  {S T A : RankPP C R}
  {U : S.Window} {V : T.Window} {W : A.Window}
  {f : S.Hom T} {g : T.Hom A}

theorem id (U : S.Window) : U.Compat U (.id _) :=
  ⟨.id _, fun _ => rfl, fun _ => rfl⟩

theorem comp (k : V.Compat W g) (h : U.Compat V f) :
    U.Compat W (g.comp f) := by
  obtain ⟨F,Flen,Fsp⟩ := h
  obtain ⟨G,Glen,Gsp⟩ := k
  exact ⟨G.comp F, by simp [Flen,Glen], by simp [Fsp,Gsp]⟩

variable {X : C}

theorem gap (h : U.Compat V f) (p q : S.pred X) :
    V.gap (f p) (f q) = U.gap p q := by
  obtain ⟨F,Flen,Fsp⟩ := h
  unfold Window.gap RawPP.Length.gap
  rw [← Fsp, ← Fsp, ← F.app_inf, Flen, Flen]

theorem bonus (h : U.Compat V f) (p q : S.pred X) :
    V.bonus (f p) (f q) = U.bonus p q := by
  obtain ⟨F,Flen,Fsp⟩ := h
  unfold Window.bonus
  rw [← f.app_inf, ← Fsp, ← Fsp, ← Fsp, ← F.app_inf, Flen, Flen]

end OAI.NumberTheory.Langlands.RankPP.Window.Compat
