module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wave
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.River.Snowpack
public import OAI.NumberTheory.Langlands.AG.ChowDegree

/-!
# Reading specialization after frame removal

Orientation criterion for the two-chain specialization claim (§11 in Wall settings),
complement to `Wave`. Given the specialization cycle read in raw frames, we recover
the precise correspondence after internal frame removal or even comparing cycles
on incidence without the output frame. Namely via ratios with respect to orientations:
we prove that pulling up by the comparison orientation gives the actual raw specialization
**if and only if** we have the predicted correspondence downstairs (top graded cycle).
Not a claim of separate model with fewer frames.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space

namespace Assay

/-! A Course reflects equality in top dimension. -/

section
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  [CycleAPI k]

lemma detects {X Y : Space k} [Good X] [Good Y] {f : Y ⟶ X}
    {α : Op f} {n d : ℤ} (c : Course α d) (h : PerfectQP X) (e : DimLE Y (n+d))
    {a b : CH X} (ha : a ∈ grade X n) (hb : b ∈ grade X n)
    (eq : α.eval a = α.eval b) : a = b := by
  obtain ⟨u,hu,rfl⟩ := Cy.classMap_surj ha
  obtain ⟨v,hv,rfl⟩ := Cy.classMap_surj hb
  have cut : Cy.cut α u = Cy.cut α v := Cy.classMap_inj
    (fun z _ => (show iDim z ≤ n - -d by rw [sub_neg_eq_add]; exact e.iDim_le z))
    (Cy.cut_graded c.degree hu) (Cy.cut_graded c.degree hv)
    (by rw [Cy.classMap_cut, Cy.classMap_cut]; exact eq)
  have w := c.wet (.id_horiz _) h
  rw [Op.base_id] at w
  congr 1
  ext x
  obtain ⟨y₀,h₀⟩ := c.surj x
  obtain ⟨y,_,rfl,hy⟩ := w.lift _ h₀.ge
  obtain ⟨t,ht,rate⟩ := w.drip y hy
  exact mul_right_cancel₀ ht.ne' (by rw [← rate u hu, ← rate v hv, cut])

end

/-! Orientation transfer for pullbacks of a correspondence. -/

section
variable {k : Type} [Field k]
  {X Y B P : Space k} (p : P ⟶ B) (f : Y ⟶ X) (b : X ⟶ B)

def rise : pb p (f ≫ b) ⟶ pb p b :=
  pb.lift (pb.fst ..) (_ ≫ f) (pb.condition ..)

lemma sq : IsPullback (pb.snd ..) (rise p f b) f (pb.snd ..) := by
  apply IsPullback.flip
  exact .of_right (pb.isPullback ..) rfl (pb.isPullback ..)

variable {p f} [BM (Space k)] [Biv (Space k)]
  [Good (pt k)] [Good X] [Good Y] [Good (pb p b)]

lemma transfer (t : Op p)
    {x : Op X.toPt} {y : Op Y.toPt} {α : Op f} (s : Sound x y α) (z : CH (pt k)) :
    α.act (sq p f b) (t.act (pb.isPullback ..) (x.eval z)) =
      t.act (pb.isPullback ..) (y.eval z) := by
  rw [← s.eval, Op.thenAs_eval _ _ _ s.rep]
  exact (t.comm α s.rep (pb.isPullback ..) (.id_horiz _)
    (sq p f b).flip (x.eval z)).symm

end

variable {R : Roster} {S : Shape R} (r : S.Rattle)

abbrev outlets (m : ℕ) : S.trim m ⟶ r.rivers := S.leave m ≫ r.wells
abbrev cistern (m : ℕ) := r.lake (outlets r m)

abbrev size (S : Shape R) (m : ℕ) : ℤ := S.dim + R.jetDimens m

variable {m l : ℕ}

lemma rawSq (k : S.Fits m l) :
    IsPullback (pb.snd ..) (rise r.flow (S.bridge k) (outlets r m))
      (S.bridge k) (pb.snd ..) := sq ..

lemma retSq (m : ℕ) :
    IsPullback (pb.snd ..) (rise r.flow (S.leave m) r.wells)
      (S.leave m) (pb.snd ..) := sq ..

variable [ChowBM R.k] [Biv (Space R.k)]

section
variable [Crossing R.p R.k R.n R.E]

def Weights : Prop :=
  ∀ z : r.Hot, (show Op z.inlet from Corr.bare ..).HasDegree 0

lemma tokenDegree (h : Weights r) : r.token.HasDegree 0 := by
  let : Fintype r.Hot := Fintype.ofFinite _
  rw [← show (∑ _ : r.Hot, (0 : ℤ)) = 0 from Finset.sum_const_zero]
  exact Op.HasDegree.family h

end

variable [Orientation R.k] [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [NeZero l]

section
variable [S.River] [ChartDimAPI R.k]

lemma cisternSize (k : S.Fits m l) (h : r.Reeds) (p : PerfectQP (S.trim m)) :
    PerfectQP (cistern r m) ∧ DimLE (cistern r m) (size S m) := by
  have q : PerfectQP (cistern r m) := h.rep (pb.isPullback ..) p
  exact ⟨q, (((River.bridge k).base (rawSq r k)).dim q.charted
    (by unfold size; omega)).mp (h.size k).2⟩

end

variable [Good (pt R.k)] [CycleAPI R.k] [Crossing R.p R.k R.n R.E]
  [Good (S.trim m)]

def inner : CH (cistern r m) :=
  r.token.act (pb.isPullback ..) ((S.trimOrient m).eval (ptClass _))

section
variable [S.River] [AngleLaw R] [TrimOrientLaws R] [ChartChow R.k] [ChartChowAPI R.k]
  [Good (cistern r m)]
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T} {l' : ℕ}
  {B : Ordnance r.dst} {p : r.Roll A M B l l'} {e : r.Hot → EStamp M.gd}
  {k : S.Fits m l} {k' : r.dst.Fits m l'}

/-- Specialization criterion on the two chains with one output frame.
Use in particular with `Wave` given by `Flame.Ok.wave`. -/
theorem internal (weights : Weights r) (pq : PerfectQP (cistern r m))
    (h : p.Wave e k k') (w : p.Wake e k k') (x : CH (cistern r m)) :
    x = inner r ↔
    x ∈ grade _ (size S m) ∧
      (S.bridgeOp k).act (rawSq r k) x = push w.map p.spool.foam := by
  have : Good (pb r.flow (S.bridge k ≫ outlets r m)) := (h.reeds.size k).1.good
  have := (S.atlas_strong l).rep.source
  have gi : inner r ∈ grade (cistern r m) (size S m) := by
    rw [show size S m = 0 - (-(S.dim : ℤ) - R.jetDimens m) - 0 by unfold size; omega]
    exact (tokenDegree r weights) (pb.isPullback ..)
      ((S.strong_trimOrient m).degree (.id_horiz _) (ptClass_grade _))
  have eq : (S.bridgeOp k).act (rawSq r k) (inner r) = push w.map p.spool.foam :=
    (transfer (outlets r m) r.token (S.sound_bridge k) (ptClass _)).trans (h.spray w).symm
  constructor
  · rintro rfl; exact ⟨gi,eq⟩
  · rintro ⟨gx,ex⟩
    refine detects ((River.bridge k).base (rawSq r k)) pq ?_ gx gi ?_
    · rw [show size S m + (S.overhead l - R.jetDimens m) = S.overhead l + S.dim by
        unfold size; omega]
      exact (h.reeds.size k).2
    · rw [Op.base_eval]
      exact ex.trans eq.symm

end

variable [ArenaLaws R] [Good S.arena] [Good r.pool]

def bare : CH r.pool :=
  r.token.act (pb.isPullback ..) (S.arenaOrient.eval (ptClass _))

/-- Additional comparison without output frame. -/
theorem stripped (weights : Weights r) (x : CH r.pool) :
    x = bare r ↔
    x ∈ grade _ S.dim ∧ (S.leaveOrient m).act (retSq r m) x = inner r := by
  have strong : S.arenaOrient.Strong (-(S.dim : ℤ)) :=
    (ArenaLaws.strong S).base (pb.isPullback ..)
  have g : bare r ∈ grade _ S.dim := by
    rw [show (S.dim : ℤ) = 0 - -(S.dim : ℤ) - 0 by omega]
    exact (tokenDegree r weights) (pb.isPullback ..)
      (strong.degree (.id_horiz _) (ptClass_grade _))
  have leave := ArenaLaws.leave S m
  have eq : (S.leaveOrient m).act (retSq r m) (bare r) = inner r :=
    transfer r.wells r.token ⟨strong.rep, leave.rep, S.arenaOrient_comp m⟩ (ptClass _)
  constructor
  · rintro rfl; exact ⟨g,eq⟩
  · rintro ⟨_,h⟩
    exact (leave.bijective (retSq r m)).1 (h.trans eq.symm)

end Assay

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
