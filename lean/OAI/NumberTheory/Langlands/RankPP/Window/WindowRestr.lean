module

public import OAI.NumberTheory.Langlands.RankPP.Window.Compat
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP.Window

variable {C : Ac} {R : Type} [AddCommGroup R] [Mul R] [PartialOrder R]
  {S T : RankPP C R}

/-- Restriction along a length-preserving hom. Destination unchanged. -/
@[instance_reducible] def restr (V : T.Window) (f : S.Hom T)
    (hf : ∀ {X} (p : S.pred X), T.len (f p) = S.len p) :
    S.Window where
  dst := V.dst
  sp p := V.sp (f p)
  sp_top := by simp
  sp_bot := by simp
  inc g p q h := by
    apply V.inc
    rw [← f.app_map]
    exact f.mono h
  scale := V.scale
  nonneg := V.nonneg
  len p := by rw [V.len, hf]

variable (V : T.Window) (f : S.Hom T)
  (hf : ∀ {X} (p : S.pred X), T.len (f p) = S.len p)

theorem restr_compat : (V.restr f hf).Compat V f :=
  ⟨.id _, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem restr_sp {X} (p : S.pred X) :
    (V.restr f hf).sp p = V.sp (f p) := rfl

@[simp] theorem restr_scale : (V.restr f hf).scale = V.scale := rfl

@[simp] theorem restr_gap {X} (p q : S.pred X) :
    (V.restr f hf).gap p q = V.gap (f p) (f q) := rfl

@[simp] theorem restr_bonus {X} (p q : S.pred X) :
    (V.restr f hf).bonus p q = V.bonus (f p) (f q) := by
  unfold bonus
  rw [← f.app_inf]
  rfl

theorem Depth.restr {U V W : T.Window} (h : U.Depth V W) :
    (U.restr f hf).Depth (V.restr f hf) (W.restr f hf) := by
  intro X p q r
  simpa using h (f p) (f q) (f r)

end OAI.NumberTheory.Langlands.RankPP.Window
