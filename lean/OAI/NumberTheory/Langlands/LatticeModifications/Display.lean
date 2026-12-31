module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Blaze
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Spell
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word.Edition
import OAI.NumberTheory.Langlands.LatticeModifications.Unseal

/-!
# Model activation helpers for Pressure

* Construct the Diadem of the word for given spelling,
  including the opening. One depth threshold uniform over
  all the spelling choices given parameter.
* Directly use a rig over the incidence base, if already
  at high level.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

theorem spell (w : Word l) (t : unitBall l.field.K) (nz : t ≠ 0) (sm : ‖t‖ < 1) :
    ∃ d, ∀ T N, TraitBridge.ReadAt (w.rise.scene w.rise.base w.tags) T N t →
      Crewed.Deep N d →
      ∀ n, ∃ D : Diadem w.rise,
        D.A.T = T ∧ D.A.N = N ∧ D.stamp.t = t ∧ D.floor = n ∧
        D.Fits w.tags ∧ D.Opens := by
  obtain ⟨d,h⟩ := Signet.open_high (g := w.rise) (z := w.tags) t
    (fun i => (w.gallery i i.prop).orders)
  refine ⟨d,fun T N read deep n => ?_⟩
  obtain ⟨D,e,rfl,s,b,fit⟩ := TraitBridge.spell _ _ T N t nz sm read n
  refine ⟨D,e,rfl,s,b,fit,h D.stamp s fit ?_⟩
  intro i x y _
  have key (j) (m) (e : D.stamp.N i j = some m) : d ≤ (m : ℕ+) := by
    let E := w.rise.panel w.rise.base
    let a := E.symm (i,j)
    apply deep a m
    change D.stamp.N (E a).1 (E a).2 = _
    rw [show E a = _ from E.apply_symm_apply (i,j)]
    exact e
  exact ⟨key _, key _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire

variable {R : Roster} {S : Shape R} {A : Ordnance S} {r : S.Rattle} {o : r.Spark A}

-- Use with `Model.autoMap`.
theorem on_incidence (b : r.Bonfire o) (auto : Model.AutoMap)
    (X : A.Rig) (inc : TraitBridge.Incidence X.M.map r o.order)
    (level : b.min ≤ X.O.level) :
    b.f.toHeat.On X.cell := by
  obtain ⟨g,unit,z,hz⟩ := inc.toBlowup b.blowup
  obtain ⟨j,rfl,-,eq⟩ :=
    auto g unit b.sound.polarized.toValid X.nice.toValid z hz
  exact ⟨level,j,unit,eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}

/-- Literal raising among rigs (in particular, a refinement for wall testing).
Use with `polyBlaze`. -/
theorem raisingArrow (poly : PolyBlaze) (X : A.Rig) (pos : 0 < X.O.level)
    (l) (high : X.O.level ≤ l) :
    ∃ (Y : A.Rig) (a : X.Arrow Y), Y.O.level = l ∧
      IsPullback a.map.layer.map Y.O.base X.O.base (S.forget a.map.layer.le) ∧
      IsPullback a.map.map Y.M.map X.M.map a.map.layer.map := by
  have cyl : X.M.Cylinder := by
    obtain ⟨_,amp⟩ := X.nice.ample
    exact ⟨X.nice.layer, X.nice.charted, ⟨_,amp⟩, X.nice.proper.universallyClosed,
      X.nice.iso, X.nice.dense⟩
  obtain ⟨Y,e,⟨m,u,r,layer,model,act⟩,-⟩ :=
    poly A pos X.M cyl X.loose X.nice.normal X.r l high (X.high.trans high)
  exact ⟨Y,⟨m,u,r,act⟩,e,layer,model⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
