module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tailwind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VEsplanade

/-!
Orientation of the bridge on the shaved flight.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


lemma cyclic_detect {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [FlatAPI k] [Good (pt k)] [OpenSurjAPI k] [ChowPointAPI k] [LocalDegreeAPI k]
    {X Y A B : Space k} {x : AbsOp X} (hx : x.Cyclic)
    {f : X ⟶ Y} {g : A ⟶ B} {u : A ⟶ X} {v : B ⟶ Y} [Good A]
    (s : IsPullback u g f v) (z : pt k ⟶ A) {α β : Op f}
    {d : ℤ} (h : α.Strong d) (e : β.base s = α.base s) : β = α := by
  obtain ⟨Δ,rfl⟩ := (h.bijective (BRep.id _) (Category.id_comp f)).2 β
  let r := IsPullback.id_vert u
  have eq : Δ.base r = Op.unit A := by
    apply (h.base s).injective (BRep.id _) (Category.id_comp g)
    dsimp only
    rw [Op.thenAs_unit _ (h.base s).rep]
    exact (Op.thenAs_base α Δ h.rep (BRep.id _) s r _ s).symm.trans e
  obtain ⟨_,xs⟩ := hx.strong
  have := xs.rep.source
  obtain ⟨q,hq⟩ := hx.scalar (OpenImm.of_isIso _) Δ
  have l := LocalDegreeAPI.degree_base r Δ ((OpenImm.of_isIso _).isolatedAt z)
  rw [flatOp_id] at hq
  rw [eq,LocalDegreeAPI.degree_unit,hq,Op.localDegree_scalar,
    LocalDegreeAPI.degree_unit,mul_one] at l
  dsimp only
  rw [hq,← l,one_smul,Op.thenAs_unit α h.rep]

lemma base_parallel {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
    {X Y A B : Space k} {f : X ⟶ Y} {g : A ⟶ B} {u u' : A ⟶ X} {v v' : B ⟶ Y}
    (α : Op f) (e : u = u') (d : v = v')
    (s : IsPullback u g f v) (s' : IsPullback u' g f v') : α.base s = α.base s' := by cases e; cases d; rfl

lemma slice_pb {k : Type} [Field k] {X : Space k} (x : pt k ⟶ X) (Y : Space k) :
    IsPullback (prod.lift (toPt Y ≫ x) (𝟙 _)) (toPt Y) prod.fst x :=
  IsPullback.of_right (.id_horiz _) rfl (prod.isPullback ..).flip

lemma slice_base {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
    {X Y : Space k} (x : pt k ⟶ X) (y : AbsOp Y) :
    (y.base (prod.isPullback ..).flip).base (slice_pb x _) = y := by
  rw [Op.base_base]; exact Op.base_id y

namespace Shape

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
variable [R.Basis] [FlatAPI R.k] [Good (pt R.k)] [AngleLaw R]
variable [OpenSurjAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k]
variable [S.WindowLaw] [S.Tidy] [TrimOrientLaws R]
variable {a t m l : ℕ} [NeZero m] [NeZero l] (x : S.FullMat (baseAlg R.k))

lemma shaved_standard (h : S.Fits m l) (c : R.knob m ⟶ S.trim m)
    (hc : Catches x h c)
    (e : R.still m ≫ c = ((ptIso _).hom ≫ ofPoint (jet l x)) ≫ S.bridge h) :
    (S.bridgeOp h).base (shaved_square x h c hc) =
      (S.plumeOp h.depth).base (prod.isPullback _ _).flip := by
  have pl := plume_strong (S:=S) h.depth
  have := pl.rep.source
  have cy : (S.loftOp l).Cyclic := R.chart_cyclic loft_open.2
  have := (AngleLaw.loft S l).rep.source
  have can := S.perch_canvas h.depth
  have := can.rep'.source
  refine cyclic_detect (cy.restrict can.openImm) (slice_pb (R.still m) _)
    (S.loftOrigin l ≫ S.liftCrow h.depth) (pl.base _) ?_
  rw [slice_base]
  refine Eq.trans ?_ (slice_base (S.lookout m) _)
  rw [← overlook_standard h x,Op.base_base,Op.base_base]
  exact base_parallel _ (shaved_flash x _) (e.trans (lookout_overlook x h).symm) _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
