module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Lantern
public import OAI.NumberTheory.Langlands.Low.Dock.Label

/-!
# Low labels power lanterns
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands
open ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {N N' : Ac.{0}} [Tensor N] [Tensor N']

omit [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
private theorem type_ext {V : AF N C} (p q : Porthole V)
    (hw : p.W = q.W)
    (hc : ∀ (Y : N) {X} (x : Sb (V X)), p.cyl Y x = q.cyl Y x) : p = q := by
  cases p; cases q
  congr
  · rename_i ten _ _ _ _ ten' _ _ _ _
    cases ten; cases ten'
    congr
    funext Y X x
    exact hc Y x

theorem port_seq (G : TFun N N') (F : TFun N' (FB C)) {d} (hd : 0 < d) :
    port (G.seq F) hd = (port F hd).pull G := by
  refine type_ext _ _ rfl ?_
  intro Y X x
  rw [port_cyl, Porthole.pull_cyl, port_cyl]
  change ((win d).map ((F.mul (G X) (G Y)).hom ≫ₐ F.map (G.mul X Y).hom)).push _ = _
  rw [AF.map_seq, Mor.seq_push]
  rfl

namespace Dock.Label

variable [Wires.ExtensionKit.{0,0}]
  {B : Cloud} [B.Central] {F : TFun B.N (FB C)}
  {S : Store.{0}} {J : ChartBook S}
  {L : Dock B F} {G : TFun N B.N} {K : PackOn J N} (l : L.Label G K)

theorem batteries {d} (hd : 0 < d) :
    ∃ a : (port (G.seq F) hd).sys.Amplifier K ((B.R.port hd).pull G).sys,
      a.Dances l.ρ (fun X => (B.R.controller d).storage (G X)) ∧
      (∀ i {X} (p : Sb (win d (F (G (K.bat i ⊗ₒ X))))), a.close i p = l.hide hd i p) ∧
      ∀ {X} (p : Sb (win d (F (G X)))), a.base p = L.cut hd p := by
  rw [port_seq]
  exact ⟨l.amp hd, l.dances hd, fun _ _ _ => rfl, l.base hd⟩

/-- A low label powers a low lantern on the specified wires. -/
def lantern (l : L.Label G K) : Lantern K (G.seq F) where
  raw := B
  F := G
  hop := l.ρ
  amp hd := (l.batteries hd).choose
  dances hd := (l.batteries hd).choose_spec.1
  down_push hc h i p := by
    rw [(l.batteries _).choose_spec.2.1, (l.batteries _).choose_spec.2.1]
    exact l.down_push hc h i p

variable {d : ℝ} (hd : 0 < d)

theorem lantern_close (i) {X} (p : Sb (win d (F (G (K.bat i ⊗ₒ X))))) :
    (l.lantern.amp hd).close i p = l.hide hd i p :=
  (l.batteries hd).choose_spec.2.1 i p

theorem lantern_bare {X} (p : Sb (win d (F (G X)))) :
    l.lantern.bare hd p = L.cut hd p :=
  (l.batteries hd).choose_spec.2.2 p

end Dock.Label
end OAI.NumberTheory.Langlands.Low
