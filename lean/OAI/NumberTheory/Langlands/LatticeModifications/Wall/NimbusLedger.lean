module

public import OAI.NumberTheory.Langlands.LatticeModifications.NimbusLift
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Average
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import all OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate

/-!
# Keeping ledger rows unchanged

The canonical charge (trace) integrates against mass on the actual
labels, not on the Stone space. A cloud over the base setting agrees
on masses, so we can integrate upstairs too. The reading of a rig is
unchanged on actual labels, so we can keep ledger charges unchanged.

Integration here uses `Setting/ByIntegral` (which generalizes
`../FieldSetup/Scope/Quorum` to plaques not assumed Jordan).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.MeasureTheory Set MulOpposite

variable {R : Roster} {D : Setting R}

namespace Setting

/-- Traces charge the same on pointwise coincident readings. -/
@[expose] public def Cloud.Agrees (w : D.Cloud) (u : D.Trace) (v : w.setting.Trace) : Prop :=
  ∀ f g, (∀ d, f (D.plaques.diagram d) = g (w.plaques.diagram d)) → u f = v g

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B]

open MGL

public lemma Cloud.agree [HaveLocale] (G : l.Globe B) (w : G.setting.Cloud) :
    letI := (l.setting B).action
    ∃ v, w.setting.Average v ∧
      (∀ r, w.setting.weight v r = w.plaques.μ r.S / (l.roster B).Haar.real r.K) ∧
      w.Agrees G.trace v := by
  let := l.action
  let := l.jointAct B
  have ok := l.joint_ok B
  let : MeasurableSpace w.setting.D :=
    inferInstanceAs (MeasurableSpace (B → AutoSpace S.n F))
  have := ok.prob
  have mass : ∀ s, w.plaques.μ s = (l.geometry.pi B).μ.real s :=
    fun s => (w.overcast.mass s).trans (G.sandwich.mass s)
  obtain ⟨v, vf⟩ := byIntegral_exists (D := w.setting) _ mass
  refine ⟨v, vf.average mass ok.smul_measure, vf.weight mass, fun f g eq => ?_⟩
  rw [G.trace_apply, vf]
  exact integral_congr_ae (.of_forall eq)

end Setting

namespace Reading

open AG Space _root_.CategoryTheory
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
    [Good (pt R.k)] {S : Shape R} {O : Layer S} (r : Reading D O)
    {w : D.Cloud} {u : D.Trace} {v : w.setting.Trace}

private lemma rating [NeZero O.level] (h : w.Agrees u v) :
    (r.upstairs w).Rated v = r.Rated u := by
  have sample (b) {X : Space R.k} (f : X ⟶ O.sp) (z) :
      u (r.wingSample b f z) = v ((r.upstairs w).wingSample b f z) :=
    h _ _ fun _ => rfl
  funext μ; apply propext
  constructor
  · exact fun a => ⟨a.valid, fun o _ _ t c z => by simp_rw [sample]; exact a.orchard o t c z⟩
  · exact fun a => ⟨a.valid, fun o _ _ t c z => by simp_rw [← sample]; exact a.orchard o t c z⟩

/-- Even the totalized recipe gives exactly the same degree upstairs,
by how it's chosen. -/
public lemma upstairs_rate (h : w.Agrees u v) :
    (r.upstairs w).rate v = r.rate u := by
  unfold rate
  by_cases e : NeZero O.level
  · rw [dite_eq_left e, dite_eq_left e, r.rating h]
  · rw [dite_eq_right e, dite_eq_right e]

end Reading
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
