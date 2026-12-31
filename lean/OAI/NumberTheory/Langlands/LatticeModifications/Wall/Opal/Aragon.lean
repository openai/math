module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Gem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Cut
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Spotlight

/-!
# Earlier rigs through a root change

Zoom (chamber model sharpening/root motion) transports cells on Reed layers.
Here we strengthen to **all** cells; thus it applies also to rigs.
Key trick: move the monomial layer endomorphism through recovery.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal

open _root_.CategoryTheory AG Space Shape Crewed

variable {R : Roster} {S : Shape R}

class Aragon (S : Shape R) : Prop where
  marshal {A B : Ordnance S} {e : ℕ+} {O : Layer S} :
    Zoom A B e → ∀ X : A.Cell O, ∃ Y : B.Cell O, Nonempty (Gem e X Y)

variable {O : Layer S}
variable [ScanAPI R]

-- We give a local argument via Recover; compare the more general inflation
-- for a pair of layers (../Sheeting).
lemma tide (v : O.Valid) (e : ℕ+) : ∃ m : O.Map O, m.e = e ∧ m.sp = 𝟙 _ := by
  let r := O.recover
  have : IsIso r.map := ScanAPI.recover v
  let g := (Reed.Map.refl O.reed).total e
  have s : g.sp = r.sp := (cancel_mono O.reed.openDry).mp
    (((Reed.Map.refl O.reed).sp e).trans ((Reed.Map.refl O.reed).sp 1).symm)
  let f := g.map ≫ inv r.map
  have over {A} (x : O.space A) : r.map.app (f.app x) = g.map.app x := by
    rw [← comp_app]
    simp [f]
  have t {A} (x : O.space A) : O.t.app (f.app x) = (R.ram e).app (O.t.app x) := by
    have h := r.t (f.app x)
    rw [over, g.t] at h
    exact (R.ram_one _).symm.trans h.symm
  let m : O.Map O := {
    e := e
    le := le_rfl
    map := f
    t := t
    base := by
      intro A x
      have b := r.base (f.app x)
      rw [over, g.base] at b
      exact (S.forget_refl _).symm.trans b.symm
    lift := by
      intro A q a x ha hq
      apply app_injective r.map
      rw [over, g.lift, r.lift]
      exact O.reed.layer.lift_congr rfl (Actor.lower_lower ..).symm (over x).symm
  }
  refine ⟨m, rfl, ?_⟩
  ext A x : 2
  refine Subtype.ext (app_injective r.map ?_)
  rw [show (m.sp.app x).val = f.app x.val from rfl, over]
  exact congrArg (fun k => (k.app x).val) s

lemma aragon [AirAPI S] [ClimateAPI S] [DeltaAPI R.toGround] [RecastAPI S] : Aragon S where
  marshal {A B e O} h X := by
    obtain ⟨f, rfl, sp⟩ := tide X.nice.layer e
    obtain ⟨Z, n, s, m, hf, i, _⟩ := pullLoose f X.nice.layer X.nice.toPolarized X.loose
    obtain ⟨Y, ny, sy, ⟨u⟩⟩ := n.retag s B.T B.N h.fit h.precision
    exact ⟨⟨Y, ny, sy, h.floor.trans X.high⟩,
      combine n m i (by rw [hf]) (by rw [hf]; exact sp) u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
