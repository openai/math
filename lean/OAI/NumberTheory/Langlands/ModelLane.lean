module

public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.TI.Relabel
public import OAI.NumberTheory.Langlands.WireSys.Over

/-!
# Embedding over interval wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {A B C : Ac.{u}} [Tensor A] [Tensor B] [Tensor C]

def regroup (T : WireSys C) (F : TFun A B) (G : TFun B C) :
    (T.pull (F.seq G)).Emb ((T.pull G).pull F) where
  toHom := .id _
  app_cyl Y X p := by
    change T.map ((F.seq G).mul X Y).hom _ = T.map (G.map (F.mul _ _).hom) (T.map _ _)
    exact T.map_seq ..
  rk_app _ := rfl

end OAI.NumberTheory.Langlands.WireSys

namespace OAI.NumberTheory.Langlands.WireSquare

open WireSys
open scoped Ac

universe u

variable {A B C : Ac.{u}} [Tensor A] [Tensor B] [Tensor C]
  [Abel B] [Abel C] [Measured B] [Measured C] [TensorMeasured B] [TensorMeasured C]
  {F : TFun A B} {G : TFun A C} (s : WireSquare F G)

/-- Extend to interval wires (objects of B). -/
def lane : G.wireSys.EmbOver F s.emb.wireSys :=
  (((ofCategory C).regroup F s.emb).comp s.iso.symm.relabel).asOver

/-- Compare intervals to ambient. -/
def roof : WireSquare (.id B) s.emb where
  emb := s.emb
  scales := s.scales
  iso := (TI.refl s.emb).copyEnds (s.emb.id_seq).symm rfl

theorem roof_cut {Y : B} (p : Sb Y) : s.roof.cut p = s.emb.sub p :=
  Mor.aid_push _

theorem lane_cut {X : A} (p : F.wireSys.pred X) : s.lane (s.cut p) = s.roof.cut p := by
  rw [roof_cut]
  exact s.iso.symm_relabel_app _

omit [TensorMeasured B] in
theorem lane_surjective {X : A} (p : s.emb.wireSys.pred (F X)) : ∃ q, s.lane q = p :=
  ⟨_,s.iso.symm_relabel_app p⟩

end OAI.NumberTheory.Langlands.WireSquare
