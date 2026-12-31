module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Machine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAPI.LimAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Rechart
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal.SealAX
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal.SealGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal.SealWitness
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.SealExist
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.ST.SplitTests
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.SplitFuel

/-! # Initializing the machine -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Entangle Filter _root_.Topology MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace Entangle.Seal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {ι : Type} [Fintype ι] {c d : Chart L ι}
    {f : Filter ℕ} [f.NeBot] (h : Seal f c d)
    {n} {G : FlagChain L n} (g : c.Good G)

include h g

lemma θ_eq : c.θ G = d.θ G := by
  obtain ⟨X,hx⟩ := (tests_cone ι).thick
  have w := h.cut_deg G g.reg hx (g.finite X (interior_subset hx))
  funext j
  simp only [Chart.θ,FlagChain.hi,FlagChain.lo,w]

lemma gW_eq {X} (hx : X ∈ tests ι) : c.gW G X = d.gW G X := by
  obtain ⟨Y,hy⟩ := (tests_cone ι).thick
  simpa only [Chart.grade_w _ hx] using
    (h.grade G g.reg hy (g.finite Y (interior_subset hy))).w hx

lemma good : d.Good G :=
  ⟨h.isGrade G g.reg,fun _ hx => by rw [← h.gW_eq g hx]; exact g.finite _ hx⟩

lemma center {X} (hx : X ∈ tests ι) :
    ((c.centerGrade G g.reg).w X).toReal =
    ((d.centerGrade G (h.good g).reg).w X).toReal := by
  rw [← g.state_r_eq 0 0 hx,← (h.good g).state_r_eq 0 0 hx,
    State.r,State.r,c.state_w _ _ _ hx,d.state_w _ _ _ hx,h.gW_eq g hx]
  congr 1
  change c.g G X X = d.g G X X
  simp only [Chart.g_apply,h.θ_eq g]

end Entangle.Seal

namespace Reactor

private lemma transferLight {I : Type} {U : UFrame I} {s : I → ℝ}
    {S : I → Scene} {f : Filter ℕ} [f.NeBot]
    (p : ∀ i, Patch f (S i)) {T} (hT : T ∈ ST.K)
    (h : Light U s (fun i => (S i).X) T) :
    Light U s (fun i => (p i).stage.X) T := by
  obtain ⟨n,F,g,t,C,v⟩ := h
  refine ⟨n,F,fun i => (p i).sealX.good (g i),?_,C,?_⟩
  · exact t.congr (fun i => congrArg (s i * ·) ((p i).sealX.center (g i) hT))
  · filter_upwards [v] with i hi
    rwa [(p i).sealX.θ_eq (g i)] at hi

public theorem Armed.machine [LimAPI.{0,0,0}]
    {Ω : Type} [MeasurableSpace Ω] {β σ} {μ : Measure Ω} {h cost}
    (data : Armed β σ μ h cost) :
    ∃ I : Type, ∃ U : UFrame I, U.CI ∧ Nonempty (Machine U β σ μ h cost) := by
  rcases data with ⟨I,U,ci,s,S,κ,hκ,hB,post,q,witness,b,ready,landed⟩
  rcases ready with ⟨f,launch,regG,regH,dG,dH⟩
  obtain ⟨E,ambient,ground⟩ := hB.ambient
  obtain ⟨e,core,floor,euler⟩ := hB.core
  let v := UFrame.omega
  have ex i : Nonempty (Patch v.f (S i)) := by
    obtain ⟨c,p,t⟩ := (ambient i).seal v
    exact ⟨⟨hB.valid i,c,p,t⟩⟩
  let p i := (ex i).some
  have ha := interior_subset (ST.a σ)
  have z i : Seal v.f (S i).chart (p i).stage.chart := by
    refine (p i).sealZ.grade (S i).F (S i).regular (ST.a σ) ?_
    rw [← Chart.grade_w (S i).regular ha]
    exact hB.finite i
  exact ⟨I,U,ci,⟨{
    s := s
    S := fun i => (p i).stage
    κ := κ
    coeff := hκ
    pos := hB.pos
    rank := hB.rank
    valid := fun i => (p i).valid
    E := E
    e := e
    ambient := fun i => (p i).seal.ax (ambient i)
    core := fun i => (p i).sealX.ax (core i)
    ground := ground
    floor := floor
    euler := euler
    closed := fun i => (p i).closed_X
    total := fun T => (hB.total T).congr fun i =>
      congrArg (s i * ·) (DFunLike.congr_fun (p i).sealX.total T)
    light := transferLight p ha hB.light
    finite := fun i => by erw [← (z i).w ha]; exact hB.finite i
    bound := hB.bound.imp (fun _ t => t.mono fun i hi => by erw [← (z i).w ha]; exact hi)
    post := post
    q := q
    witness := Seal.witness z witness
    b := b
    f := f
    launch := launch
    regG := fun i j => (p i).seal.reg (regG i j)
    regH := fun i k => (p i).seal.reg (regH i k)
    dG := fun j _ hx _ hr =>
      ((dG j _).eventually (lt_mem_nhds hr)).mono fun i hi => lt_of_lt_of_le hi
        (mul_le_mul_of_nonneg_left ((p i).seal.le hx (regG i j)) (hB.pos i).le)
    dH := fun k _ hx _ hr =>
      ((dH k _).eventually (lt_mem_nhds hr)).mono fun i hi => lt_of_lt_of_le hi
        (mul_le_mul_of_nonneg_left ((p i).seal.le hx (regH i k)) (hB.pos i).le)
    landed := landed
  }⟩⟩

end Reactor
end OAI.NumberTheory.Langlands.FundamentalCurve
