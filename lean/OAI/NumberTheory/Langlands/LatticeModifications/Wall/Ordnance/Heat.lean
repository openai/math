module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still

/-!
# Working above a first-level model
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
variable {R : Roster} {S : Shape R}

structure Heat (A : Ordnance S) where
  M : Model (Layer.plain S 1) A.T
  min : ℕ

namespace Heat
variable {A : Ordnance S} (h : A.Heat)

structure Valid : Prop where
  polarized : h.M.Polarized
  loose : h.M.Loose A.N

variable {O P : Layer S}

def On (X : A.Cell O) : Prop :=
  h.min ≤ O.level ∧ ∃ a : X.M.Map h.M,
    a.layer.e = 1 ∧ X.M.act.Equivariant h.M.act a.map

variable {h}

lemma On.next {X : A.Cell O} {Y : A.Cell P} (hx : h.On X) (a : X.Arrow Y) :
    h.On Y := by
  obtain ⟨le,b,hb,he⟩ := hx
  exact ⟨le.trans (ENat.natCast_le_natCast.mp a.layer.le),
    a.map.trans b,by change a.layer.e * _ = 1; rw [hb,mul_one]; exact a.unit,
    a.equivariant.trans he⟩

lemma On.mono {X Y : A.Rig} (hx : h.On X.cell) (hle : X ≤ Y) :
    h.On Y.cell := hle.elim fun a => hx.next a.cell


lemma Valid.some (hv : h.Valid) (b : A.Body) (ho : A.Holds O) (hm : h.min ≤ O.level) :
    ∃ X : A.Cell O, h.On X := by
  obtain ⟨X,a,ha,he⟩ := b.rise (O.forgetPlain (b.high.trans ho.high)) _
    rfl ho hv.polarized hv.loose
  exact ⟨X,hm,a,by rw [ha]; rfl,he⟩

lemma Valid.rig [ScreenAPI R] (hv : h.Valid) (b : A.Body) (l) :
    ∃ X : A.Rig, h.On X.cell ∧ l ≤ X.O.level := by
  obtain ⟨U, hu⟩ := ScreenAPI.any A.D S
  obtain ⟨V,hv',-,e⟩ := ScreenAPI.raise hu (le_max_left _ (max A.floor (max l h.min)))
  obtain ⟨X,hx⟩ := hv.some b ⟨hv', by omega⟩ (by omega)
  exact ⟨X.rig V.reading,hx,show l ≤ V.level by omega⟩


def none (A : Ordnance S) : A.Heat where
  M := A.trivial _
  min := 1

lemma on_none (h : 1 ≤ A.floor) (X : A.Cell O) : (none A).On X :=
  let hm := h.trans X.high
  let f := O.forgetPlain hm
  ⟨hm,Model.toPlain f rfl,rfl,X.M.equivariant.trans (f.equivariant_total rfl)⟩

lemma valid_none (b : A.Body) (hp : (Layer.plain S 1).Valid) :
    (none A).Valid := ⟨(b.root _ hp).1.toPolarized,(b.root _ hp).2⟩

end Heat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
