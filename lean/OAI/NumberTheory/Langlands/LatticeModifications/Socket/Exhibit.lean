module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeDepot

/-!
# The passive shelf

Some observations are built over a smaller system of cuts already
sufficient for interpreting passive arrows. Salability means the cut
comes from that system and has empty support.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {B : Bench} {X Y : B.N}

namespace Socket

variable (s : Socket B)

@[instance_reducible]
def palet : Palet B.N s.H.C where
  rank := B.rank
  isRank := {
    nonneg := B.rank_nonneg
    iso e := B.rank_eq (B.F.iso e)
    bip := B.rank_bip
    tensor := B.rank_tensor
  }
  unit_rank := B.rank_unit
  W := s.eye.scale
  pos := s.eye.scale_pos
  ev := s.eye.eval
  len_ev := s.eye.len_eval
  wr S Y := s.port.cyl Y S
  sz S Y := (s.port.sz S Y).trans (congrArg _ (s.fit.rank _))
  sup S T Y := s.port.ten.cyl_sup Y S T
  push f S Y := (s.port.ten.cyl_map Y f S).symm
  post S g := s.port.ten.cyl_nat g S
  assoc S Y Z := s.port.ten.cyl_assoc S Y Z


/-- Subsystem for interpreting sale items. -/
structure Exhibit where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  ev : AF B.N C
  port : Porthole ev
  showCut : port.Emb s.port

attribute [instance] Exhibit.abel Exhibit.measured

/-- Use all observed cuts, whether supported or not. -/
def full : s.Exhibit where
  C := s.H.C
  ev := s.eye.eval
  port := s.port
  showCut := .id _

namespace Exhibit

variable {s} (e : s.Exhibit)

def sal (P : s.palet.Cut X) : Prop :=
  (∃ a, e.showCut.sb a = P) ∧ s.ctrl.Supports ⊥ P

theorem sal_bot : e.sal (⊥ : s.palet.Cut X) := by
  refine ⟨⟨⊥, e.showCut.app_bot⟩, fun {m n} _ => ?_⟩
  exact (s.ctrl.run m).app_bot.trans (s.ctrl.run n).app_bot.symm


def shelf : Mirror.Shelf s.palet where
  sal := e.sal
  top _ := ⟨⟨⊤, e.showCut.app_top⟩, fun {m n} _ =>
    (s.ctrl.run m).app_top.trans (s.ctrl.run n).app_top.symm⟩
  bot _ := e.sal_bot
  sup := by
    rintro X _ _ ⟨⟨a,rfl⟩,ha⟩ ⟨⟨b,rfl⟩,hb⟩
    exact ⟨⟨a ⊔ b, e.showCut.app_sup a b⟩, fun {m n} h =>
      ((s.ctrl.run m).app_sup _ _).trans
        ((congrArg₂ (· ⊔ ·) (ha h) (hb h)).trans ((s.ctrl.run n).app_sup _ _).symm)⟩
  inf := by
    rintro X _ _ ⟨⟨a,rfl⟩,ha⟩ ⟨⟨b,rfl⟩,hb⟩
    exact ⟨⟨a ⊓ b, e.showCut.app_inf a b⟩, fun {m n} h =>
      ((s.ctrl.run m).app_inf _ _).trans
        ((congrArg₂ (· ⊓ ·) (ha h) (hb h)).trans ((s.ctrl.run n).app_inf _ _).symm)⟩
  map := by
    rintro X Y f _ ⟨⟨a,rfl⟩,ha⟩
    exact ⟨⟨_, e.showCut.app_map f a⟩, ha.map _ fun m => (s.ctrl.run m).app_map _ _⟩
  comap := by
    rintro X Y f _ ⟨⟨a,rfl⟩,ha⟩
    exact ⟨⟨_, e.showCut.app_pre f a⟩, ha.map _ fun m => (s.ctrl.run m).app_pre _ _⟩
  wr := by
    rintro X _ ⟨⟨a,rfl⟩,ha⟩ Y
    exact ⟨⟨_, e.showCut.cyl a _⟩, s.ctrl.supports_cylSb ha _⟩

theorem sal_graph (f : Mor X Y) :
    e.sal (s.eye.eval.graphSb (s.eye.eval.map f)) :=
  ⟨⟨e.ev.graphSb (e.ev.map f), by rw [e.showCut.graph, e.showCut.map_map]⟩,
    (s.fit.supports_graph_iff _ _).mpr (s.eye.store.supports_passive _ _)⟩

open Classical in
/-- Pick any representative. -/
def take (P : s.palet.Cut X) : Sb (e.ev X) :=
  if h : ∃ a, e.showCut.sb a = P then h.choose else ⊥

theorem sb_take {P : s.palet.Cut X} (h : e.sal P) :
    e.showCut.sb (e.take P) = P := by
  rw [take, dite_eq_left h.1]
  exact h.1.choose_spec

theorem take_sb (a : Sb (e.ev X)) : e.take (e.showCut.sb a) = a := by
  have h : ∃ b, e.showCut.sb b = e.showCut.sb a := ⟨a,rfl⟩
  rw [take, dite_eq_left h]
  exact le_antisymm (e.showCut.sb_le_sb.mp h.choose_spec.le)
    (e.showCut.sb_le_sb.mp h.choose_spec.ge)

end Exhibit
end Socket
end OAI.NumberTheory.Langlands.LatticeModifications
