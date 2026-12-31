module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Hostess
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool.Bath
import OAI.NumberTheory.Langlands.LatticeModifications.Strict

/-! # Paying and refunding at a Study -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
open _root_.Filter _root_.Topology Drift Terrain Rates
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {I : Type} {o : Beacon B I} {l : S.Scope o.p}
  {s : Study l I} {D : Dress} {C : Set S.clock.Color}

omit [VelocityKit] in
lemma party_face (w : s.Wears D) (b : Badge) (hb : b ∈ D.hull) : b.col ∈ s.f := by
  rw [← w.face, ← D.hull_face]
  exact Finset.mem_image_of_mem _ hb

omit [VelocityKit] in
lemma wash (s : Study l I) : ∃ C, Bath s.r s.U s.f s.j C := by
  have side : ∀ c ∈ s.f, s.t.side c = false := by
    intro c hc
    apply s.side
    have e : c.1 ∈ s.f.slots := Finset.mem_image_of_mem _ hc
    rwa [s.slots, Finset.mem_singleton] at e
  obtain ⟨C,a⟩ := bath s.climate s.slots side (FieldSetup.ordered_open ..) (fun _ _ => 0)
  exact ⟨C,a.comp,a.good,a.eventual⟩

omit [VelocityKit] in
lemma period (w : s.Wears D) (a : Bath s.r s.U s.f s.j C)
    (ahead : ∀ q : l.Quake, q.Ahead) :
    Season s.r s.U D.hull s.j D.a D.wide C where
  valid := w.valid
  slots := w.hull
  ahead := Eventually.of_forall fun _ => ahead _
  fastest := w.fastest
  tight := by change (s.x D.wide).radius = none; rw [w.wide_chip]; rfl
  mem := D.keep_sub D.wide_keep
  micro := Eventually.of_forall fun i => (w.wide i).symm
  side := a.eventual.mono fun _ hi b hb => (hi _ (party_face w b hb)).1
  color := a.eventual.mono fun _ hi =>
    (hi _ (party_face w _ (D.keep_sub D.wide_keep))).2

def masked (P : s.Party o D) : Shift s.r D.hull where
  take := D.take
  reserve := D.reserve
  split := D.splits
  m := s.m D
  uniform := P.w.uniform
  cam := P.trueBand

lemma active (P : s.Party o D) : Active s.U (masked P) D.wide := by
  have h : ∀ k, D.reserve D.wide k := by
    simp [Livery.reserve, Finset.disjoint_left.mp D.disjoint D.wide_keep]
  exact ⟨h _,h _,Eventually.of_forall fun i => (P.w.wide i).symm⟩

omit [VelocityKit] in
lemma wide_width (w : s.Wears D) : (s.r.x D.wide).width = D.W := by
  change (s.x D.wide).width = _
  rw [w.wide_chip]
  change (D.wide.q : ℝ) = _
  rw [D.wide_width]

lemma image (P : s.Party o D) (i : I) (H : ℝ) :
    (masked P).image i H = P.image i H := funext fun x => (P.image_true i H x).symm

lemma target (P : s.Party o D) (i : I) :
    ((masked P).stock i).target = (s.stock D i).target := rfl

lemma voucher {P : s.Party o D} {T : Tray l s.shore} {m : T.ι} {d' u c t}
    (pay : P.Credit T m d' u c t) :
    Voucher P.w.slot.property (masked P) T m s.blotter s.blot.w P.v d' u c (T.skip m t) := by
  obtain ⟨δ,dp,hy⟩ := pay
  refine ⟨δ,dp,hy.mono ?_⟩
  intro i hi
  rw [P.width i, one_mul, image, target]
  exact hi

variable [Serre.Available.{0}]
lemma optic (P : s.Party o D) : P.maskPic = (masked P).optic P.v := by
  refine congrArg (((s.day o D).sound P.v).printPic) (funext fun i => ?_)
  exact congrArg (win (P.v.W i)).map (P.full_true i)

public section

/-- Local ingredients. -/
structure Gala (o : Beacon B I) (l : S.Scope o.p)
    (f : Fleet B.rates o.p) : Prop where
  roof {y : ℕ → S.QuakeShape} {U : UFrame I} {r : Station I l y} {A k}
    {f : Fleck r.v k} {x} {v : Viewport U} [U.CI]
    (h : r.Valid U A) {hc : (page r A).Valid U} :
    (y k).Ordinary → A.slots = {k} →
    S.clock.Native o.p ((y k).order false) f.blot.w → f.FirstLight U x →
    v.Macro → (job (r := r) A f).Roof hc v
  mem : ∀ i, f.has (o.out i).vox
  gear : f.gears S.chassis = B.gears
  rank : ∀ i, (o.out i).vox.RankLaw
  choir : ∀ i, (o.out i).choir.Valid
  kin : l.Kinematics
  det : l.Detection
  ahead (q : l.Quake) : q.Ahead
  painter : Fleet.Painter.{0} f l
  ice : IcingPlus f.has l

theorem Gala.hostess [HaveLocale] [ShellAPI] {f : Fleet B.rates o.p}
    (g : Gala o l f) : Beacon.Hostess o l where
  serve s := by
    obtain ⟨C,ba⟩ := wash s
    obtain ⟨d',acc⟩ := s.cove_focus
    obtain ⟨V,sp⟩ := Fleck.solo_spaced s.cove_light.reads
    have pair : (({s.cove} : Finset _) : Set s.shore.Coast).Pairwise Wall.Shape.Coast.Apart := by
      simp
    obtain ⟨j,jp,pay⟩ := funds g.mem g.gear g.painter g.ice s.U s.ordinary s.native
      ba.comp ba.good pair (Fintype.card (s.blotter.solo s.cove).ι)
    refine ⟨(s.u+1)/j,?_⟩
    intro D w big hc v mac d hd x hx
    have act : Active s.U (blank s.r D.hull (s.m D)) D.wide :=
      ⟨rfl,rfl, Eventually.of_forall fun i => (w.wide i).symm⟩
    refine subsidize g.rank (g.roof w.valid s.ordinary w.hull s.native s.light mac) acc
      (pay (period w ba g.ahead) sp le_rfl act w.slot.property) hd hx.1 ?_
    rw [wide_width w]
    exact hx.2.trans ((div_lt_iff₀' jp).mp big)
  award s := by
    intro M pair N
    obtain ⟨C,ba⟩ := wash s
    obtain ⟨j,jp,pay⟩ := funds g.mem g.gear g.painter g.ice s.U s.ordinary s.native
      ba.comp ba.good pair N
    refine ⟨j,jp,?_⟩
    intro D P T V sp card m root foot d' acc d K b t loss hd le hj hb ht lt gap credit x retain
    rw [← root] at acc
    obtain ⟨fs,reg,mark⟩ := register s.ordinary foot.symm acc
    have sigma : s.r.s0.sigma D.hull * T.size = T.size := by
      change s.t.sched.sigma _ * _ = _
      rw [s.sigma D, one_mul]
    rw [← sigma] at gap ⊢
    have mac : P.v.Macro := ⟨1,one_pos,Eventually.of_forall fun i => (P.width i).ge⟩
    have roof j : (job (r := s.r) D.hull (fs j)).Roof P.hd P.v := by
      refine g.roof P.w.valid s.ordinary P.w.hull ?_ (reg.light sp j) mac
      rw [reg.weight]
      exact s.native
    rw [← wide_width P.w] at hj
    rw [optic]
    exact award reg mark roof s.native
      (ba.mobile P.w.hull (party_face P.w) g.kin g.det g.choir) P.width
      (pay (period P.w ba g.ahead) sp card (active P) P.w.slot.property)
      hd le hj hb ht lt gap (credit.mono fun _ => voucher) retain

end
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
