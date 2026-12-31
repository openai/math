module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tablet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Responds
import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match

/-! Putting exchange into a new light via Ledger Tilt. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

namespace Diadem.Header

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} {h : D.Opens}
variable (t : D.Header h)
variable {σ : Type} (paint : (σ → ℝ) →ₗ[ℝ] g.Palette)

set_option backward.isDefEq.respectTransparency.types false in
theorem strip_blue {O} (X : D.A.Cell O) (hx : t.On X) (w) :
    (t.color X hx).strip g.top w = t.right X hx (w ∘ (D.rattle h).perm) := by
  obtain ⟨w,rfl⟩ := (g.width g.top).surjective w
  rw [t.strip_top]
  congr 1
  rw [← Diadem.rattle_width (h := h)]
  ext i
  symm
  simp

theorem blue {O} (X : D.A.Cell O) (hx : t.On X)
    (w x) (e : paint x = g.strip g.top ((g.width g.top).symm w)) :
    (t.edition paint).price X x = t.right X hx (w ∘ (D.rattle h).perm) := by
  rw [t.edition_price _ _ hx, e, ← t.strip_blue]
  rfl

end Diadem.Header

namespace Sunset.Tables.Enamel

open FieldSetup.Scope.Quake

variable {l : S.Scope p}
variable {s : Sunset l} {b : s.Tables} {c : Census}
variable (hb : b.Enamel c)
variable {q : l.Quake} (h : q.SoundWave)

include hb

theorem rattle_responds (o : (s.diadem q h).Opens) (fit : s.Fits q)
    (x : (q.bank true).Pair) (y : q.Pair)
    (hl : x.label = y.label) (hs : Ident (x.string false) (y.string true)) :
    ((s.diadem q h).rattle o).Responds id
      ((b.table _ (h.bank true)).call x) ((b.table q h).call y) := by
  let g := q.rise h
  let D := s.diadem q h
  let z : g.Tags := fun _ => q.tag
  let Y : g.Sites z := fun _ => y
  rw [hb.call, hb.call]
  refine ⟨l.field, s.t, g.scene g.base z, g.scene g.top z,
    Scene.costume _ (Rise.strings g.base Y),
    Scene.costume _ (fun _ => x.string false), g.stone z Y,
    fit.active h, (fit.bank true).active (h.bank true),
    (fun j => (D.rattle_tag o z j).symm), ?_, ?_, rfl⟩
  · have e : x.string false = y.string true :=
      Tags.String.ext (funext fun _ => hs.lat _ _ rfl) (funext hs.aux)
    erw [Scene.costume_strings, Scene.costume_strings, e]
    exact D.rattle_tied o Y
  · show Ordnance.Call.mk .. = Ordnance.Call.mk ..
    congr 1
    let dd := l.setting Unit
    let := dd.action
    exact congrArg (fun a => dd.plaques.diagram (fun _ => a)) hl

end Sunset.Tables.Enamel

end OAI.NumberTheory.Langlands.LatticeModifications
