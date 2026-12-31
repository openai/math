module

public import OAI.NumberTheory.Langlands.RankPP.Window.WindowRestr
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightComp

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Height

variable {C : Ac} {S T : RankPP C ℝ} {h : T.Height}
  {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ι → T.Window}

theorem Pays.restr (H : h.Pays w W) (f : S.Hom T)
    (hf : ∀ {X} (p : S.pred X), T.len (f p) = S.len p) :
    (h.comp f).Pays w (fun i => (W i).restr f hf) := by
  intro X p q
  simpa using H (f p) (f q)

end OAI.NumberTheory.Langlands.RawPP.Height
