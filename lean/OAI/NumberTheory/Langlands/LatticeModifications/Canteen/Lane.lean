module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Luggage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.AG.ChowDegree

/-!
# Matching coordinates in the two étale neighborhoods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall Lintel Shape

attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R} {O : Layer S} {P : Layer S.duo} {f : Fan S}
  {X : Farm O} {X' : Farm P}
  {j : f.Jib} {π : X.space ⟶ O.space} {π' : X'.space ⟶ P.space}
  {view : X.space ⟶ f.yacht}
  {b : Badge S (baseAlg R.k)} {p : O.space.Pt} {p' : P.space.Pt}
  {u : Fire X} {u' : Fire X'}
  {x : EPicR X.special.gd} {x' : EPicR X'.special.gd}
  (h : Stitch j π π' view b p p' u u' x x')

abbrev River (S : Shape R) := R.line ×ₛ R.meadow S.Rung
abbrev Bay (S : Shape R) := River S ×ₛ R.meadow S.Rung

abbrev spring (S : Shape R) : pt R.k ⟶ River S :=
  prod.lift R.origin (earth R.toGround _)

abbrev buoy (S : Shape R) : pt R.k ⟶ Bay S :=
  prod.lift (spring S) (earth R.toGround _)

abbrev bell : Bay S ⟶ R.line := prod.fst ≫ prod.fst

abbrev reach (U : Set (R.meadow S.Rung).Pt) : Set (Bay S).Pt :=
  ptMap bell ⁻¹' R.generic ∩ ptMap prod.snd ⁻¹' U

structure Lane (S : Shape R) (X : Space R.k) where
  Y : Space R.k
  a : Y ⟶ Bay S
  g : Y ⟶ X

structure Curve (S : Shape R) (X : Space R.k) (f : Fan S) extends Lane S X where
  k : Y ⟶ f.yachtOpen.space

local instance {A : R.Alg} {l : ℕ∞} : Group (S.atlas l A) :=
  inferInstanceAs (Group (S.Matrices _))

namespace Stitch

section Coordinates
variable (j π π' view b p p')

structure Central (l : Curve S X.space f) : Prop where
  time : l.a ≫ bell = l.g ≫ X.t
  see : l.g ≫ view = l.k ≫ f.yachtOpen.ι
  delta : l.a ≫ prod.snd = l.k ≫ j.delta
  through (x : _) : ptMap l.a x = bpt (buoy _) → ptMap π (ptMap l.g x) = p
  base {A} (y : l.Y A) :
    (π ≫ O.base).app (l.g.app y) = (riser (b.low O.level)).app (l.a.app y).1.2

structure Joint (l : Lane S X'.space) : Prop where
  time : l.a ≫ bell = l.g ≫ X'.t
  through (x : _) : ptMap l.a x = bpt (buoy _) → ptMap π' (ptMap l.g x) = p'
  left {A} (y : l.Y A) :
    side false ((π' ≫ P.base).app (l.g.app y)) =
      (riser (b.low P.level)).app (l.a.app y).1.2
  right {A} (y : l.Y A) :
    side true ((π' ≫ P.base).app (l.g.app y)) =
      (riser (b.low P.level)).app (l.a.app y).1.2 *
      (S.reedRise P.level).app (l.a.app y).2

end Coordinates

def boost (A : ValEnv R.k) (d : ℝ) (hd : 0 < d) : ValEnv R.k where
  __ := A
  val x := A.val x / d
  val_mul hx hy := by rw [A.val_mul hx hy, add_div]
  mem hx := by rw [le_div_iff₀ hd, zero_mul]; exact A.mem hx

lemma seconds (A : ValEnv R.k) (z : Bay S A.R)
    (g : point (bell.app z) ⊥ ∈ R.generic) (e : A.center z = bpt (buoy _)) :
    let d := core.proj R.p _ z.1.1
    d ≠ 0 ∧ 0 < A.val (A.ι d) := by
  rw [Ground.generic_eq, QC.Sec.zeroSet_eq, compl_compl,
    QC.Sec.point_mem_nonvanishing_frame _ (QC.Line.Frame.one _)] at g
  have h : point (bell.app z) (IsLocalRing.closedPoint _) ∈ R.coordinate.zeroSet := by
    rw [← Ground.range_origin, ← ptMap_point]
    change ptMap bell (A.center z) ∈ _
    rw [e, ← bpt_comp]
    exact ⟨_, rfl⟩
  rw [QC.Sec.zeroSet_eq, Set.mem_compl_iff,
    QC.Sec.point_mem_nonvanishing_frame _ (QC.Line.Frame.one _), not_not] at h
  intro d
  have ne := A.ι_eq_zero.not.mpr g
  exact ⟨g, (A.val_nonneg ne).lt_of_ne (Ne.symm ((A.val_eq_zero_iff ne).not.mpr h))⟩

variable {l : Curve S X.space f} {l' : Lane S X'.space}
    {U : Set (R.meadow S.Rung).Pt}

lemma at_buoy (keep : Central j π view b p l) (keep' : Joint π' b p' l')
    (hx : X.param.Regular) (hz : ∀ i, ptMap j.delta ⁻¹' U ⊆ (j.v i).zeroSetᶜ)
    (A : ValEnv R.k) (y : l.Y A.R) (y' : l'.Y A.R) (e : l.a.app y = l'.a.app y')
    (big : point (l.a.app y) ⊥ ∈ reach U)
    (center : A.center (l.a.app y) = bpt (buoy _)) :
    u.mark.ideal.val (l.g.app y) = u'.mark.ideal.val (l'.g.app y') ∧
    (A.center (l.g.app y) ∈ u.mark.zeros →
      (h.wage l.g l.k).ideal.val y = h.v'.mark.ideal.val (l'.g.app y')) := by
  have time := congrArg (fun g => Space.Hom.app g y) keep.time
  have time' := congrArg (fun g => Space.Hom.app g y') keep'.time
  have δ : (l.a.app y).2 = j.delta.app (l.k.app y) :=
    congrArg (fun g => Space.Hom.app g y) keep.delta
  let frame := fun i => Classical.choice (QC.Line.Frame.nonempty
    ((f.yachtEll i).pull f.yachtOpen.ι) (l.k.app y))

  have nz (i) : (frame i).coeff ((j.v i).eval (l.k.app y)) ≠ 0 := by
    have g : point (l.k.app y) ⊥ ∈ ptMap j.delta ⁻¹' U := by
      rw [Set.mem_preimage, ptMap_point, ← δ]; exact big.2
    have good := hz i g
    rw [QC.Sec.zeroSet_eq, compl_compl, QC.Sec.point_mem_nonvanishing_frame _ (frame i)] at good
    exact good
  obtain ⟨ne, pos⟩ := seconds A (l.a.app y) big.1 center
  let t := core.proj R.p _ (l.a.app y).1.1
  let d := A.val (A.ι t)
  let B := boost A d pos
  have nc : B.val (B.ι t) = 1 := div_self pos.ne'
  have ti : t = X.param.val (l.g.app y) := congrArg (core.proj R.p _) time
  have ti' : t = X'.param.val (l'.g.app y') :=
    congrArg (core.proj R.p _) ((congrArg bell.app e).trans time')
  have tc' : A.center (l'.a.app y') = bpt (buoy _) := by rw [← e]; exact center
  let q : Juniper j X X' π π' view b p p' := {
    a := ⟨B, l.g.app y, (ne_of_eq_of_ne ti.symm ne),
      (congrArg (fun t => B.val (B.ι t)) ti.symm).trans nc⟩
    y := l'.g.app y'
    hy := ne_of_eq_of_ne ti'.symm ne
    norm_y := (congrArg (fun t => B.val (B.ι t)) ti'.symm).trans nc
    same := time.symm.trans ((congrArg bell.app e).trans time')
    through := keep.through (A.center y) center
    through' := keep'.through (A.center y') tc'
    u := l.k.app y
    eq_u := congrArg (fun g => Space.Hom.app g y) keep.see
    z := (l.a.app y).1.2
    plumb := keep.base y
    left := (keep'.left y').trans (by rw [← e]; rfl)
    right := (keep'.right y').trans (by rw [← e, δ]; rfl)
    origin := congrArg (ptMap (prod.fst ≫ prod.snd)) center
    delta := ((congrArg A.center δ).symm.trans (congrArg (ptMap prod.snd) center))
    e := frame
    nonzero := nz }
  obtain ⟨d₁, d₂⟩ := h.compare q
  have u₁ := u'.reads q.a'
  rw [← d₁] at u₁
  constructor
  · exact (u.reads q.a).eq u₁
  intro hu
  have wd := d₂ ((u.through hx q.a).mp hu)
  have wage : (h.wage l.g l.k).Reads B y (h.v'.atTouch q.a') := by
    rw [wd]; exact Mark.Reads.add ((h.v.reads q.a).pull) ((h.cargo_reads q).pull)
  exact wage.eq (h.v'.reads q.a')

lemma live (keep : Central j π view b p l) (hx : X.param.Regular) (v : Fire X) {z}
    (t : ptMap l.a z ∈ reach U) : ptMap l.g z ∉ v.mark.zeros := by
  intro n
  have hz := t.1
  rw [Set.mem_preimage, ← ptMap_comp, keep.time, ptMap_comp,
    Ground.generic_eq, Set.mem_compl_iff] at hz
  apply hz
  rw [← Set.mem_preimage, ← QC.Sec.zeroSet_pull]
  exact v.ext.effective.subset hx ((v.ext.supp hx).ge n)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [ChernAPI R.k] [Good (pt R.k)] [ChartDimAPI R.k] [ECyAPI R.k]
  [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]
  [Well.Inputs R.k] [EulerOnAPI R.k]

lemma agree
    (keep : Central j π view b p l) (keep' : Joint π' b p' l')
    (hx : X.param.Regular) (hz : ∀ i, ptMap j.delta ⁻¹' U ⊆ (j.v i).zeroSetᶜ)
    (ho : ClosedImm (buoy S)) (hB : PerfectQP (Bay S)) {n c q q'}
    (s : Seated n (reach U) c (buoy S) h.coefficient l.a
      (u.mark.pull l.g) (h.wage l.g l.k) q)
    (s' : Seated n (reach U) c (buoy S) h.coefficient l'.a
      (u'.mark.pull l'.g) (h.v'.mark.pull l'.g) q') : q' = q := by
  refine Seated.compare ho hB s s' (fun {Z} a a' e => ?_)

  have range : Set.range (ptMap (buoy S)) = {bpt (buoy S)} := by
    have : Nonempty (pt R.k).Pt := ⟨basePt _⟩
    rw [Set.range_eq_singleton]
    intro p
    rw [eq_basePt p]; rfl

  have stay (A : ValEnv R.k) (z : Z A.R)
      (n : A.center (l.g.app (a.app z)) ∈ u.mark.zeros) :
      ptMap (a ≫ l.a) (A.center z) = bpt (buoy S) := by
    have t := s.1
    rw [Mark.pull_zeros, range] at t
    exact t (a := ptMap a (A.center z)) n
  constructor
  · intro z t
    rw [← Set.notMem_compl_iff, ← QC.Sec.zeroSet_eq, ← Mark.zeros, Mark.pull_zeros, Mark.pull_zeros]
    rw [Set.mem_preimage, ptMap_comp] at t
    exact live (U := U) keep hx u (z := ptMap a z) t
  · intro z t
    rw [← Set.notMem_compl_iff, ← QC.Sec.zeroSet_eq, ← Mark.zeros, Mark.pull_zeros,
      Set.mem_preimage, wage, Mark.add_zeros, Mark.pull_zeros, Mark.pull_zeros]
    rw [Set.mem_preimage, ptMap_comp] at t
    refine not_or.mpr ⟨live (U := U) keep hx h.v (z := ptMap a z) t,
      Mark.pack_live _ _ _ (fun i => hz i ?_)⟩
    rw [Set.mem_preimage, ← ptMap_comp, ← keep.delta, ptMap_comp]
    exact t.2

  · intro A z t
    by_cases g : ptMap (a ≫ l.a) (A.center z) = bpt (buoy S)
    · exact (h.at_buoy keep keep' hx hz A (a.app z) (a'.app z)
        (congrArg (fun f => Space.Hom.app f z) e) t g).1.symm
    · exact (Mark.full (A := A) (x := l'.g.app (a'.app z)) (D := u'.mark) (fun n => g (by
        rw [e]
        have t := s'.1
        rw [Mark.pull_zeros, range] at t
        exact t (a := ptMap a' (A.center z)) n))).trans
          (Mark.full (fun n => g (stay A z n))).symm
  · intro A z t n
    rw [Mark.pull_zeros, Mark.pull_zeros] at n
    exact ((h.at_buoy keep keep' hx hz A (a.app z) (a'.app z)
      (congrArg (fun f => Space.Hom.app f z) e) t (stay A z n)).2 n).symm

end Stitch
end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
