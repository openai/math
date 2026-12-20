/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.NSA.PouchLog

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Mesh
public import OAI.NumberTheory.RankCircuits.MW.Mill.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

namespace Pack
variable {R} (P : R.Pack)
open Book Stage Tariff

section Pool
variable (I : NSA.Obj.{0})

@[internal] def Pool : NSA.Obj.{0} := ★(Option I)
@[internal] def core : Pool I := ★(none)
variable {I}
@[internal] def atRec (i : I) : Pool I := ★(some i)

instance [n : HFinite I] : HFinite (Pool I) := by standardize with n; infer_instance
theorem atRec_inj : Function.Injective (@atRec I) := by
  intro i j e; standardize with e; exact Option.some.inj e

private theorem embroider (z : I ⟶ᵢ fixed EC.Z) :
    ∃ y : Pool I ⟶ᵢ fixed EC.Z, y (core I) = 0 ∧ (∀ i, y (atRec i) = z i)
      ∧ ∀ i, y i = 0 ∨ ∃ j, y i = z j := by
  standardize
  refine ⟨fun o => o.elim 0 z,rfl,fun _ => rfl, ?_⟩
  rintro (_|i)
  · exact .inl rfl
  · exact .inr ⟨i,rfl⟩

end Pool

variable (x : C.Loop) {I : NSA.Obj.{0}}

structure Run (z : I → Ink) (U : I → S.V.Sub) where
  y : Pool I → Ink
  net : P.Mesh x y
  stitch (i) : y (atRec i) = z i
  root : y (core I) = 0
  fixed : net.ink (core I) = 0
  legal_z : Legal z
  legal_U : Legal U
  token (i) : R.Token x (z i) (U i)
  small : S.r.Mod (hcard I)
  size : C.G.res (hcard I) / P.T ≼ₐ[R.B] 1


theorem run [C.G.Small I]
    (z : I → Ink) (U : I → S.V.Sub) (t : ∀ i, R.Token x (z i) (U i))
    (size : C.G.res (hcard I) / P.T ≼ₐ[R.B] 1)
    (lz : Legal z := by legal) (lu : Legal U := by legal) :
    Nonempty (P.Run x z U) := by
  obtain ⟨z,rfl⟩ := lz.internal
  obtain ⟨y,r,s,h⟩ := embroider z
  have fin := C.G.small_hFinite I
  have small : S.r.Mod (hcard I) := by rtrop only [Scale.Small.mod (G:=C.G) (I:=I),size,P.T_good]
  have hs : S.r.Mod (hcard (Pool I)) := by
    rw [show (hcard (Pool I):ℝˢ) = hcard I + 1 by
      standardize with fin; let := Fintype.ofFinite I; simp]
    trop -triggers only [small]
  obtain ⟨net,g⟩ := P.mesh x (core I) y (by legal) hs (fun i => by
    rcases h i with h|⟨j,h⟩
    · rw [h]; exact R.mark_zero
    · rw [h]; exact (t j).mark)
  exact ⟨⟨_,net,s,r,g.trans r,lz,lu,t,small,size⟩⟩

namespace Run
variable {P x} {z : I → Ink} {U : I → S.V.Sub} (u : P.Run x z U)

def fresh (i : I) := u.net.ink (atRec i)
def seat (i : I) := (flash S x (u.fresh i - z i)).image (U i)

@[legal] theorem legal_fresh : Legal u.fresh := by unfold fresh; legal


@[legal] theorem legal_seat : Legal u.seat := by
  have hz : Legal z := u.legal_z
  have hu : Legal U := u.legal_U
  unfold seat; legal

theorem repaint (i) : R.Repaint (z i) (u.fresh i) :=
  u.stitch i ▸ u.net.repaint (atRec i)

include u in
theorem mark (i) : R.Mark (z i) := (u.token i).mark
theorem bright (i) : R.Mark (u.fresh i) := (u.repaint i).fresh
theorem active (i) : R.Token x (u.fresh i) (u.seat i) :=
  (u.repaint i).token (u.token i)

def δ (v : Pool I) (k : I) (s) := u.net.edge v (atRec k) s
@[legal] theorem legal_δ : Legal u.δ := by unfold δ; legal

theorem fund (v k s) : S.Fund (u.δ v k s) := u.net.fund ..
theorem fee (v k s) : S.fee (u.δ v k s) =ₐ[S.D.r] R.charge (u.y v - z k) / P.T := by
  simpa only [δ,u.stitch] using u.net.fee v (atRec k) s

theorem apart (v k s l t) (h : k ≠ l ∨ s ≠ t) :
    (u.δ v k s).Apart (u.δ v l t) :=
  u.net.apart _ _ _ _ _ (h.imp atRec_inj.ne id)

theorem hit (v k s t) {D}
    (g : (P.score x (u.fresh k) t).image D ≤ u.seat k) :
    P.source.send D (P.score x (u.net.ink v) s) ≤
      (Rotor.label S (u.net.ink v)).cut
          ((flash S x (u.net.ink v - u.fresh k)).image (u.seat k)) ⊔
        (S.label (stamp C (u.net.ink v) - u.δ v k (P.turn s t))).cut ⊤ :=

  (u.net.hit v (atRec k) s t).test (u.fund ..) (u.net.repaint _).fresh
    (u.bright _) (u.active _).cheap g

variable [C.G.Small I] [Nonempty I]

def mill : Mill S.D.book S.V where
  I := I
  J := P.Sheet
  testSample := C.G.pocket_fun I P.Sheet (hlog_card_mod _ _)
  V := P.Space
  s := P.source
  a := baseLabel S
  T := P.T
  b := R.B
  label i := Rotor.label S (u.fresh i)
  f := P.score x 0
  g i := P.score x (u.fresh i)
  A := u.seat
  refCut i := refCut S x (u.fresh i) (u.seat i)
  opp i := (flash S x (-(u.fresh i))).image (u.seat i)
  r i := R.charge (z i)
  pair i k := R.charge (z i - z k)
  edge i s := S.label (0 - u.δ (core I) i s)
  turn := P.turn
  legal_label := by legal
  legal_f := by legal
  legal_g := by legal
  legal_A := by legal
  legal_refCut := by legal
  legal_opp := by legal
  legal_r := by have : Legal z := u.legal_z; legal
  legal_pair := by have : Legal z := u.legal_z; legal
  legal_edge := by legal
  legal_turn := by legal

theorem price : u.mill.p = R.p := by
  change (C.G.res (hcard P.Sheet) / 2) / P.T = _
  rw [← P.W_half,T]
  field_simp [P.W_pos.ne',R.pos.ne']
