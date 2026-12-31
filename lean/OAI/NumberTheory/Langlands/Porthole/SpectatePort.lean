module

public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.WireSys.Spectate
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Left spectator on a realized wire system -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Porthole

open scoped Ac
universe u

variable {K C : Ac.{u}} [Tensor K] [Abel C] [Measured C]
    {F : AF K C} (p : Porthole F)
    {X Y : K} (E : K) (h : p.sys.mass E = 1)

/-- Realization of the left spectator system. -/
@[instance_reducible]
def leftSpectator (E : K) (h : p.sys.mass E = 1) : Porthole ((tLeft E).seq F) where
  ten := p.ten.spectate E
  W := p.W
  pos := p.pos
  unit := by
    change len _ (F (E ⊗ₒ _)) = p.W
    rw [p.len_val, ← p.mass_eq, p.sys.mass_tensor, h, p.sys.mass_unit, mul_one, mul_one]
  sz {Z} s V := by
    change (len _).sb ((F.iso (tAssoc ..)).hom.push (p.cyl V s)) = _ * p.rank (E ⊗ₒ V)
    rw [(len _).sb_push_monic (F.iso _).hom_monic, ← p.mass_eq, p.sys.mass_tensor, h, one_mul,
      p.mass_eq]
    exact p.sz s V

theorem leftSpectator_sys : (p.leftSpectator E h).sys = p.sys.spectate E h :=
  rfl

theorem leftSpectator_wr (f : Mor (F (E ⊗ₒ X)) (F (E ⊗ₒ Y))) (Z : K) :
    p.active.wr f Z ≫ₐ F.map (tAssoc ..).hom =
      F.map (tAssoc ..).hom ≫ₐ (p.leftSpectator E h).active.wr f Z := by
  let l := (tLeft E).seq ((tRight Z).seq F)
  let r := (tRight Z).seq ((tLeft E).seq F)
  let t : AT l r :=
    ⟨fun _ => F.map (tAssoc ..).hom, by
      intro A B g
      change F.map ((_ ◁ₐ _) ▷ₐ _) ≫ₐ _ = _ ≫ₐ F.map (_ ◁ₐ (_ ▷ₐ _))
      rw [← F.map_seq, ← F.map_seq]
      congr 1
      strings⟩
  apply t.natural_of_graph
  change (F.map _).push (l.graphSb (p.active.wr f Z)) ≤ r.graphSb _
  have g : p.cyl Z (((tLeft E).seq F).graphSb f) = l.graphSb (p.active.wr f Z) :=
    (p.ten.cylWireHom Z).wireSb_graph_seq (tLeft E) f
  rw [← g]
  exact ((p.leftSpectator E h).ten.cyl_graph f Z).le

end OAI.NumberTheory.Langlands.Porthole
