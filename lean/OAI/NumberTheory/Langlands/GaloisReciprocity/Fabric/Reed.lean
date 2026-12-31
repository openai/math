module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.PanelModel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.FabricLines
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Stencil

/-!
# One active side

Work on the two-axis product system; choose one axis as active.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)

/-- Two-axis product system. -/
abbrev duo := T.prod Bool

abbrev Motif (X : B.R.N) := Stencil (Profile T.K) ((duo T).pred X)

variable {T}

/-- Active-side data, with phantom atlas index for the ensuing constructions. -/
structure Reed (_ : T.Atlas) where
  y : Bool
  x : Bool
  ne : x ≠ y
  e : T.Active y
  d : e.Diagonal

namespace Reed

variable {A : T.Atlas} (r : Reed A)

abbrev L := r.d.lines r.x r.ne

abbrev M := r.e.model

abbrev Pan := r.M.Pan

abbrev slot (p : Profile T.K) (X) : r.Pan X := r.L.slot p _

variable {X : B.R.N}

abbrev red (p : Profile T.K) (x : (duo T).pred X) : r.Pan X :=
  r.L.redSlot p (r.M.cut x)

def pan (s : Motif T X) : r.Pan X := s.eval r.red

@[simp] theorem pan_red (p : Profile T.K) (x : (duo T).pred X) :
    r.pan (.red p x) = r.red p x := rfl

@[simp] theorem pan_join (s t : Motif T X) : r.pan (s.join t) = r.pan s ⊔ r.pan t := rfl

@[simp] theorem pan_meet (s t : Motif T X) : r.pan (s.meet t) = r.pan s ⊓ r.pan t := rfl

def Woven (x : r.Pan X) : Prop := x ∈ closure (Set.range r.pan)

/-- A woven panel carried by a slot. This includes the whole woven upper
interval; we do not require generating expressions of limited extent. -/
structure Fits (p : Profile T.K) (x : r.Pan X) : Prop where
  woven : r.Woven x
  le : r.slot p X ≤ x

theorem isClosed_woven : IsClosed {x : r.Pan X | r.Woven x} := isClosed_closure

theorem isClosed_fits (p : Profile T.K) : IsClosed {x : r.Pan X | r.Fits p x} := by
  have e : {x : r.Pan X | r.Fits p x} = {x | r.Woven x} ∩ Set.Ici (r.slot p X) :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩
  rw [e]
  exact r.isClosed_woven.inter isClosed_Ici

theorem woven_pan (s : Motif T X) : r.Woven (r.pan s) :=
  subset_closure (Set.mem_range_self s)

end Reed
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric
