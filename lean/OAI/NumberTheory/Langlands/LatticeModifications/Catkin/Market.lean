module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Program.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.Clarity
public import OAI.NumberTheory.Langlands.LatticeModifications.PriceLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Judges
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Clarity.Lucid
import OAI.NumberTheory.Langlands.LatticeModifications.Strict

/-!
# Contact spot market

Apply Pie activation individually at each sufficiently late year.
Produce claim Terms simultaneously for every site observing a claim;
no fixed price policy on a sky necessary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {L : Patch l} {h : L.Fit} {K : Type} {M : Program h K}
  {I : Type} {U : UFrame I} {q : ℕ → S.QuakeShape} {r : Station I l q}
  {A : Badges} {d δ : ℝ} {a : L.Around d δ r A}
  {Ω : Set (Offset S.n F)} {ρ : ℝ}

  [GenericKit.{0}] [VelocityKit.{0}]
  {N : LabelKit} {R : RateAtlas N} {f : Fleet R p} {T : f.Round I}
open Rates Engine _root_.Topology Patch
variable {v : PieSeason} {F₀ : S.Metar} {n : ℕ}
def Echo (f : Fleet R p) (S : FieldSetup F) (s : ℝ) : Prop :=
  ∀ {G : EN.Geo N} {Q : Choir R G p}, Q.Valid →
    ∀ {q : Setup R f.tuner S.chassis s}, q.Fits → q.MimeLaw Q

structure Know (f : Fleet R p) (l : S.Scope p) : Prop where
  rig : f.Rigorous
  lie : S.OkLie
  kin : l.Kinematics
  det : l.Detection
  clarity : f.Clarity l

namespace Program

structure Summer (M : Program h K) (f : Fleet R p) (F₀ : S.Metar)
    (v : PieSeason) (d δ ρ : ℝ) (Ω : Set (Offset S.n F)) (n : ℕ) : Prop where
  week : f.HeatWeek S.chassis v.s
  echo : Echo f S v.s
  season : ∀ᶠ m in comap Micro.M atTop,
    h.tiara.Issues l M.ranking M.D M.L₀ M.K₀ F₀ {M.g₀} v m
  valid : ρ ∈ Set.Ioc 0 v.u0
  spend : M.Afloat v.B
  margin : ρ / v.B ≤ M.error ρ
  cap : ρ / Rates.cap v.s ≤ M.height ρ
  tier : M.Tier ρ Ω n
  close : M.Close ρ
  reach : 0 < M.depth ρ
  dry : M.Dry F₀ v.s ρ
  beam : M.Beam v d δ ρ Ω

abbrev play (D : L.Deletion r A δ (1-M.a)) (m : Micro) {i} (P : r.poses A i) :=
  (batch D).songs r.x m (r.s i) P (fun _ hb => Finset.mem_image_of_mem _ (D.sub hb))

section

variable [ShellAPI] (T) (know : Know f l)
  (s : M.Summer f F₀ v d δ ρ Ω n) (hr : r.Valid U A) (a : L.Around d δ r A)
  (D : L.Deletion r A δ (1-M.a))
include know s hr

private lemma taut :
    ∀ᶠ i in U.f,
      ∀ m, (batch D).Uniform (r.lens i) m →
      ∀ {P Q : r.poses A i} {y}, Peek P Q → M.Spot a Ω ρ Q y →
      (stock D m).Taut (T.D i) (play D m P) := by
  obtain ⟨m,court⟩ := Station.court_of_tier hr.flight know.lie n
  filter_upwards [court,hr.keeps_strict,eventually_all.mpr (know.clarity.joint T.has hr m)]
    with i judge strict joint mic unif P Q y peek sp
  have q := (sp.quay s.tier).1
  have clear := judge Q q.tier (fun b hb => (S.chartAt (r.x b).style).cube_mono
    (Chip.side_le_rim ..) (q.inside b hb))
  have good (b : Badge) (hb : b ∈ D.core) (hz : b.slot ∈ A.slots)
      (u : Micro) (e : r.micro i b = u) (j) :
      ((T.D i).vibe (P.songs (r.s i) b hz u j)).Taut (r.x b) := by
    subst u
    rw [← Peek.vibe T know.rig know.kin know.det peek strict b (D.sub hb)]
    exact (joint ⟨_,D.sub hb⟩ Q clear j).1
  exact fun j => good _ j.1.property _ _ (unif _ j.1.property) _

omit know s hr [ShellAPI] [GenericKit] [VelocityKit] in
private lemma lit {i m} {r' : Rig S.clock (stock D m) Empty} (layout : v.Layout r')
    (lights : M.Illuminates a v Ω ρ i)
    {P Q : r.poses A i} {y X}
    (pq : Peek P Q) (sp : M.Spot a Ω ρ Q y) (cl : M.Clasp a Q y X) :
    Garland.Lit (pair h X) v ρ (tag D h m) r' (r'.hire.film (play D m P)) := by
  intro j
  let b := (r'.hire.leaf j).1
  let e := route h b.val.col
  have eq : e.val = (b.val.slot,L.color b.val.col) := route_val h (D.act _ b.2)
  exact lights _ (D.sub b.2) e (congrArg Prod.fst eq)
    (by rw [eq]; exact D.color _ b.2)
    pq sp cl _ (r'.hire.variant j) (r'.R.summand j.1) _ (layout.range j)

variable {H : ℝ} (bound : M.height ρ ≤ H) (k : K)
  {m : I → Micro} (big : BigMicro U m)
  (unif : ∀ i, (batch D).Uniform (r.lens i) (m i))
include bound big unif

private lemma offers :
    ∀ᶠ i in U.f,
      let w := stock D (m i)
      Terms (fun P : r.poses A i => w.ticket (T.D i) H (play D (m i) P))
        1 H w.target (w.toll (ρ+H)) (fun P => M.claim a Ω ρ H k ⟨i,P⟩) := by
  filter_upwards [taut T know s hr a D, s.beam.illuminates know.kin know.det know.lie hr a,
    s.spend.requests big D k, (tendsto_comap_iff.mpr big).eventually s.season]
    with i tight lights req issue
  obtain ⟨r',lease⟩ := issue _ _ req
  obtain ⟨π,F,fit,get⟩ := lease.plan _ s.valid M.g₀ rfl
  let q := r'.setup R f.tuner S.chassis v.s
  have ok : q.Fits := lease.layout.fits ..
  have echo : q.MimeLaw (T.D i).choir := s.echo (know.rig.consistent (T.has i)).choir ok
  intro _ Z lo hi c
  simp only [one_mul]
  have each (P : Z) : let x := play D (m i) P.val
      q.Testable (T.D i) x ∧
      q.Rehearses (T.D i).choir ρ H π F (q.hire.film x) (lo P) (hi P) := by
    obtain ⟨Q,y,X,peek,sp,cl,k⟩ := clasp (c P) s.margin
    have helps := get _ (cl.mild sp s.dry) (cl.ratio sp s.reach) _
      (lit a D lease.layout lights peek sp cl)
    exact ⟨⟨tight _ (unif i) peek sp, helps.reasonable⟩, helps.rehearses _ _ k echo⟩
  exact s.week.price (T.has i) ok s.valid.1 (s.cap.trans bound) fit
    (fun P => (each P).1) (fun P => (each P).2)

lemma relay {vv : Viewport U} (width : ∀ i, vv.width i = 1) :
    Relay r A T.D vv H (batch D) m (M.claim a Ω ρ H k) := by
  have hp : 0 < H := lt_of_lt_of_le (div_pos s.valid.1 (cap_pos _)) (s.cap.trans bound)
  have tiny : Tendsto (fun i => super (m i) * (ρ+H)) U.f (𝓝 0) := by
    have t : Tendsto (fun i => super (m i)) U.f (𝓝 0) :=
      tendsto_inv_atTop_zero.comp <| Real.tendsto_exp_atTop.comp <|
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.001)).comp big
    simpa using t.mul_const (ρ+H)
  refine ⟨D.sub,big,.of_forall unif,fun ε p => ?_⟩
  filter_upwards [vv.wide H,tiny.eventually (ge_mem_nhds p),
      offers T know s hr a D bound k big unif] with i w t o
  rw [width] at w ⊢
  rw [one_mul] at w ⊢
  exact ⟨H,_,le_rfl,w,(add_pos s.valid.1 hp).le, by simpa using t,o⟩

end
end Program
end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
