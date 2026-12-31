module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cirro.Proximity

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cirro
open Filigree Wall Supply KH Filter PIT Moray Anther
open scoped _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {D : Daylight S} {r : Reservoir} {c : Census} {p q : S.FanMap}

omit [GenericKit] [VelocityKit] in
private lemma fuzz {ε : ℝ} (w m : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℝ, n ≤ m → m < n + δ → m*w - n*w < ε := by
  have h : Continuous (fun n => m*w - n*w) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have lt : m*w - m*w < ε := by simpa
  obtain ⟨δ,pos,sm⟩ := Metric.eventually_nhds_iff.mp
    ((h.tendsto m).eventually (gt_mem_nhds lt))
  refine ⟨δ,pos,fun n lo hi => sm ?_⟩
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith

variable [HaveLocale] {a : Offset S.n F}

open FieldSetup.FanMap

omit [GenericKit] [VelocityKit] in
lemma sleeve {π : Nat.Primes} (l : S.Scope π)
    (shift : p.ShiftsTo q a) (w : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ s : S.FanMap, s.Sub q ∧ q.mass*w - s.mass*w < ε ∧
      ∀ᶠ a' in 𝓝 a, ∀ r, p.ShiftsTo r a' → s.Sub r ∧ r.mass*w - s.mass*w < ε := by
  obtain ⟨δ,pos,cheap⟩ := fuzz w q.mass he
  obtain ⟨s,sub,thick,near⟩ := q.tailor l pos
  have cost := cheap _ (sub.mass_le l) thick
  refine ⟨s,sub,cost,?_⟩
  have offset : Tendsto (fun a' => (a⁻¹ * a')⁻¹) (𝓝 a) (𝓝 1) := by
    have h : Continuous (fun a' => (a⁻¹ * a')⁻¹) := (continuous_const.mul continuous_id).inv
    simpa using h.tendsto a
  filter_upwards [offset.eventually near] with a' slide r move
  constructor
  · exact slides_one.mp (by simpa using slide.mul (shift.inv.mul move).1)
  · rwa [move.mass l, ← shift.mass l]

theorem wake [Serre.Available.{0}] (we : Weather D r c o l) :
    Wake o l D r := by
  constructor
  intro g P K y t f j p q W turn a gust gate shift ε pos lo hi nn lt n
  have he : 0 < ε/3 := by positivity
  obtain ⟨x,b,big,lft,rgt,live,freq⟩ := gust _ he lo hi nn lt n
  refine ⟨x,b,big,lft,rgt,live,?_⟩
  obtain ⟨s,sub,cost,near⟩ := sleeve l shift
    (P.L.weave.form.vol (g.cloth (t.sched.paint f fun i => x i), b)) he
  obtain ⟨a',⟨v,move,sniff⟩,close⟩ := (freq.and_eventually near).exists
  obtain ⟨sub',cost'⟩ := close v move
  exact waft we gate live (nn.trans_lt lft) sniff sub' sub cost' cost

end OAI.NumberTheory.Langlands.LatticeModifications.Cirro
