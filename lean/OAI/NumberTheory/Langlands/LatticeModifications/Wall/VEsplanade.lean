module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Quill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReedOrientation

/-!
Glide and standard relative orientation
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


lemma canvas_cyclic {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [FlatAPI k] [Good (pt k)] [OpenSurjAPI k] [ChowPointAPI k] [LocalDegreeAPI k]
    {X Y : Space k} {x : AbsOp X} {y : AbsOp Y} {j : ℤ} {f : Y ⟶ X}
    (a : x.Cyclic) (b : y.Strong j) (h : OpenImm f) (z : pt k ⟶ Y)
    (e : localDegree f z (y.eval (ptClass k)) (x.eval (ptClass k)) = 1) : Canvas x y f := by
  obtain ⟨_,ax⟩ := a.strong
  have := ax.rep.source
  have := b.rep.source
  let c := x.divide (g:=f) rfl y
  have u : Sound x y c := Sound.divide _ ax b
  have d : c.localDegree z = 1 := by
    rw [← localDegree_eval ((pt_duality k).strong ax)]
    rw [← u.eval,Op.thenAs_eval x c] at e
    exact e
    exact u.rep
  obtain ⟨q,hq⟩ := a.scalar h c
  rw [hq,Op.localDegree_scalar,LocalDegreeAPI.degree_open h,mul_one] at d
  rw [d,one_smul] at hq
  exact ⟨h,by rw [← hq]; exact u.eval,ax.rep⟩

namespace Shape
open Ground
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable {m l : ℕ} [NeZero l]

variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]


class WindowLaw : Prop where
  calibrated (x : S.FullMat (baseAlg R.k)) (m : ℕ) :
    Canvas (S.trimOrient m) (S.skyOp m) (overlook x m)

variable [R.Basis] [FlatAPI R.k] [Good (pt R.k)] [AngleLaw R]
variable [OpenSurjAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k]
variable [S.WindowLaw] [S.Tidy] [NeZero m] {S}
variable (h : S.Fits m l) (x : S.FullMat (baseAlg R.k))

include h in
lemma glide_canvas : Canvas (S.atlasOp l) (S.platformOp l) (glide l 0 x l) := by
  refine canvas_cyclic ?_ (AngleLaw.platform S l) ?_ _ (AngleLaw.glide_degree l 0 x)
  · exact R.chart_cyclic reed_open.2
  · have e := (WindowLaw.calibrated x m).openImm.base (overlook_square x h).flip
    have r := (OpenImm.of_isIso (inv (annex h.depth))).comp e
    simpa using r

section
omit [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E] [AngleLaw R]
    [Good (pt R.k)] [S.WindowLaw] [S.Tidy] [NeZero m]
    [OpenSurjAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k]
lemma sky_strong : (S.skyOp m).Strong (-(Fintype.card (S.Sky m) : ℤ)) := by
  rw [← (S.blue_canvas m).chain]
  exact R.chart_strong (S.blue_canvas m).openImm
lemma plume_strong (g : m ≤ l) :
    (S.plumeOp g).Strong (-(Fintype.card (S.Air g) : ℤ)) := R.chart_strong (S.plume_open g)
end

variable [TrimOrientLaws R]
lemma overlook_standard :
    (S.bridgeOp h).base (overlook_square x h) =
      (S.plumeOp h.depth).base (prod.isPullback _ _).flip := by
  have a := (glide_canvas h x).comp (S.annex_canvas h.depth)
  have b := (WindowLaw.calibrated x m).base (S.sound_bridge h).rep (overlook_square x h)
    (z:=S.bridgeOp h)
  unfold Op.chain at b
  rw [(S.sound_bridge h).eval] at b
  exact Sound.unique ⟨sky_strong.rep, (S.sound_bridge h).rep.base (overlook_square x h),
      b.chain.symm.trans a.chain⟩
    sky_strong ⟨sky_strong.rep, (plume_strong h.depth).rep.base (prod.isPullback _ _).flip, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
