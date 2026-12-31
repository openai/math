module

public import OAI.NumberTheory.Langlands.Low.Door.Knob
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Lantern
public import OAI.NumberTheory.Langlands.WireSys.Preamp

/-!
# Firm full door as a lantern

For actual probes, chart readings will use the knob's amplifier,
therefore literally agree with through-chart readings at each point,
before taking any limits.
-/

@[expose] public section
noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.Low
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K N : Ac.{0}} [Tensor K] [Tensor N]

/-- Identity payload, composing wires (compare `Low.port_seq`; here an
identity-on-cuts embedding to keep literal agreement). -/
def portPayload (G : TFun K N) (F : TFun N (FB C)) {d} (hd : 0 < d) :
    (port (G.seq F) hd).sys.Emb ((port F hd).sys.pull G) where
  app p := p
  app_top := rfl
  app_bot := rfl
  app_inf _ _ := rfl
  app_sup _ _ := rfl
  app_map _ _ := rfl
  app_pre _ _ := rfl
  rk_app _ := rfl
  app_cyl Y X p := by
    change ((win d).map ((F.mul (G X) (G Y)).hom ≫ₐ F.map (G.mul X Y).hom)).push
      ((p : Sb (win d (F (G X)))).tensor ⊤) = _
    rw [(win d).map_seq,Mor.seq_push]
    rfl

end OAI.NumberTheory.Langlands.Low

namespace OAI.NumberTheory.Langlands.Low.Door.Knob

open scoped Ac
open ArithmeticShtukas.Diagonal

variable [Wires.ExtensionKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {B : Cloud} [B.Central] {F : TFun B.N (FB C)}
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {J : ChartBook S}
  {L : Door B F} {G : TFun K B.N} {P : PackOn J K}

def AllOn (L : Door B F) : Prop :=
  ∀ {d} (hd : 0 < d) {X} (u : Sb (win d (F X))), L.On hd u

/-- All cuts can be routed through a full door. -/
def fillDoor (full : AllOn L) {d} (hd : 0 < d) :
    (port F hd).sys.Emb (L.sub hd).sys :=
  (L.sub hd).lift (.id _) (full hd)

variable (k : L.Knob G P) (full : AllOn L) (firm : k.Firm)

include firm in
theorem filled_down_push {c d X} (hc : 0 < c) (h : c ≤ d) (i : J.Chart)
    (p : Sb (win d (F (G (P.bat i ⊗ₒ X))))) :
    (k.amp hc).close i ⟨(down _ h).push p,full ..⟩ =
      (B.W.down h (G X)).push ((k.amp (hc.trans_le h)).close i ⟨p,full ..⟩) := by
  obtain ⟨a,ha⟩ := firm i X
  erw [ha.decode,ha.decode]
  have hcut : L.cut hc ((down _ h).push p) =
      (B.W.down h _).push (L.cut (hc.trans_le h) p) :=
    (L.down_push hc h (full _ p).pair).cut
  rw [hcut, ← Mor.seq_push, ← Mor.seq_push,B.W.coeff_down]

@[instance_reducible] def lantern (k : L.Knob G P) (full : AllOn L) (firm : k.Firm) :
    Lantern P (G.seq F) where
  raw := B
  F := G
  hop := k.ρ
  amp hd := (k.amp hd).pre (((fillDoor full hd).pull G).comp (portPayload G F hd))
  dances hd := (k.dances hd).pre _
  down_push hc h i p := k.filled_down_push full firm hc h i p

theorem lantern_close {d} (hd : 0 < d) (i : J.Chart) {X}
    (p : Sb (win d (F (G (P.bat i ⊗ₒ X))))) :
    ((k.lantern full firm).amp hd).close i p =
      (k.amp hd).close i ⟨p,full ..⟩ := rfl

theorem lantern_bare {d} (hd : 0 < d) {X} (p : Sb (win d (F (G X)))) :
    (k.lantern full firm).bare hd p = L.cut hd p := by
  change (k.amp hd).base ⟨p,full ..⟩ = _
  rw [k.base]
  rfl

end OAI.NumberTheory.Langlands.Low.Door.Knob
