module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-! Picture prices do not change under reframing. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open AG Plaque MGL Wall Filter MulOpposite

private lemma diagram_view
    {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D] [Nonempty D]
    [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
    [Group H] [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
    [IsTopologicalGroup J]
    {G : Geo J D H} (ok : G.OK) (d : D) (j v) :
    G.plaques.diagram (G.view d (1,j,v)) = op j • G.plaques.diagram d := by
  rw [← G.plaques.diagram_smul]
  change G.plaques.diagram (G.blur (op j • G.shift d 1) v) = _
  rw [ok.shift_one]
  apply Subtype.ext
  funext s
  simp only [Plaques.diagram, Plaques.profile]
  exact decide_eq_decide.mpr (((ok.matches.large _).mp s.property).mem_blur ..)

section
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
    {D : Setting R}

private def Linked (x y : C.Strings) (d e : D.Stone) :=
  ∃ j : R.JAll, e = op j • d ∧ y = j⁻¹ • x

private lemma Linked.frames {x y : C.Strings} {d e : D.Stone} (h : Linked x y d e)
    {O : Layer S} {T : Trait S} (M : Model O T) (r : Wall.Reading D O) (t : unitBall F.K) :
    ∃ f g : C.Framed, f.strings = x ∧ g.strings = y ∧
      M.measure r t f.pilot d = M.measure r t g.pilot e := by
  obtain ⟨j,rfl,rfl⟩ := h
  obtain ⟨f,rfl⟩ := Scene.strings_surjective x
  refine ⟨f,j⁻¹ • f,rfl,Scene.Framed.strings_smul ..,?_⟩
  rw [Scene.Framed.pilot_smul, Model.measure_smul, op_inv, inv_smul_smul]
end

variable [HaveLocale]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

section Guards

variable {B : Type} [Fintype B] [DecidableEq B] {r : Rise l B}
    {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
    (G : r.Guard y Z)

local notation "sites" => G.sites (v := v) (Z' := Z) le_rfl
local notation "stone" => r.stone (G.tags v)
local notation "strings" => Rise.strings r.base

private lemma sync {x x' : v.Pose Z} (h : Reframe x x') :
    Linked (D := l.setting B) (strings (sites x)) (strings (sites x'))
      (stone (sites x)) (stone (sites x')) := by
  induction G using Rise.Guard.casesRefl
  rename_i e _
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) B
  choose j n eq using (fun i => h.slot (e i))
  let d := fun i => (x.pair (e i)).label
  let d' := fun i => (x'.pair (e i)).label
  let P := l.geometry.pi B
  refine ⟨j, ?_, ?_⟩
  · have lab : d' = P.view d (1,j,n) := by
      funext i
      dsimp only [d']
      rw [eq]
      rfl
    change P.plaques.diagram d' = _
    rw [lab]
    exact diagram_view (l.geometry_OK.pi _) d j n
  · funext i
    change (x'.pair (e i)).string _ = _
    rw [eq]
    rfl

public lemma Reframe.frames {D : Diadem r} (X : D.Rig) {x x' : v.Pose Z}
    (h : Reframe x x') :
    ∃ f g : (r.scene r.base (G.tags v)).Framed,
      f.strings = strings (sites x) ∧ g.strings = strings (sites x') ∧
      X.M.measure X.r D.stamp.t f.pilot (stone (sites x)) =
        X.M.measure X.r D.stamp.t g.pilot (stone (sites x')) :=
  (sync G h).frames ..

end Guards

namespace Word

variable {w : Word l}
    {D : Diadem w.rise} {X : D.Rig} {c : Column X} {Λ : Lab S p}

/-- Height price for a fixed divisor, eventually invariant everywhere. -/
public lemma Edition.picture_price (ed : w.Edition D X c Λ)
    (a : Lab.Trial Λ w) (h) :
    ∀ᶠ i in a.U.f, ∀ x x' : a.r.station.poses w.a i, Reframe x x' →
      w.costs D X a.r h ⟨i,x⟩ = w.costs D X a.r h ⟨i,x'⟩ := by
  filter_upwards [ed.repr a h] with i eq x x' refr
  obtain ⟨f,g,hf,hg,heq⟩ := refr.frames w.guard X
  exact (eq _ f hf).trans ((DFunLike.congr_fun heq h).trans (eq _ g hg).symm)

end Word
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
