module

public import OAI.NumberTheory.Langlands.LatticeModifications.J.AllValid.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Obtain
public import OAI.NumberTheory.Langlands.LatticeModifications.AmountStd
public import OAI.NumberTheory.Langlands.AG.ChowEuler
import OAI.NumberTheory.Langlands.LatticeModifications.Root
import OAI.NumberTheory.Langlands.LatticeModifications.J.Factor
import OAI.NumberTheory.Langlands.AG.Op.RightFactor
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-!
# Inserting a class on the endpoint-equality locus

Over that locus we can add a marker via the empty word
(same clutch, same root). There is a branch operation there pushing
to the unit: start with the standard postmark, normalize by index
as in the Amount calculation. So here Euler, for example, lifts to
a branch operation, hence by PD corresponds to some marked class.
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Obtain
open AG Space uBranch

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

-- Impose exact endpoint equality; on perfect tests it is already imposed,
-- so no cost to supports.
private lemma rectify [ChowModelAPI k] {X Y Z : Space k} [Zariski Y]
    {i : Z ⟶ X} (hi : BProper i) {a : Op i} {d : ℤ} (ha : a.HasDegree d)
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] (s t : X ⟶ Y)
    (e : ∀ {R : CommAlgCat.{0} k} [PerfectRing R p] (z : Z R), (i ≫ s).app z = (i ≫ t).app z) :
    ∃ (W : Space k) (j : W ⟶ X) (b : Op j), BProper j ∧ j ≫ s = j ≫ t ∧ b.HasDegree d ∧
      b.post j (Category.comp_id _) = a.post i (Category.comp_id _) := by
  let g := prod.lift (𝟙 Y) (𝟙 Y)
  let h := prod.lift (i ≫ s) (i ≫ t)
  let f := pb.snd g h
  have eq : PerfectEquiv p f := by
    intro R _
    constructor
    · rintro ⟨⟨x,z⟩,hx⟩ ⟨⟨y,z'⟩,hy⟩ (rfl : z = z')
      have xy := congrArg Prod.fst (hx.trans hy.symm)
      exact Subtype.ext (Prod.ext xy rfl)
    · intro z
      exact ⟨⟨(_,z), Prod.ext rfl (e z)⟩,rfl⟩
  have q : BEquiv f := ChowModelAPI.perfect_equiv eq
    (ChowModelAPI.perfect_rep eq ((relZariski _).base (pb.isPullback ..)))
  refine ⟨_,_,a.thenAs q.op rfl,q.proper.comp hi,?_,?_,?_⟩
  · exact Space.hom_ext fun _ w =>
      (congrArg Prod.fst w.property.symm).trans (congrArg Prod.snd w.property)
  · simpa only [add_zero] using ha.thenAs q.op_degree rfl
  · rw [← Op.post_post _ q.proper hi (.id _) rfl (Category.comp_id _),
      Op.thenEquiv_post hi.rep]

variable [ProperCancel (Space k)]

-- Carry a class on Z over to P via bridge Q.
private lemma carry {X Z P Q : Space k} {i : Z ⟶ X} {b : P ⟶ X} {p : Q ⟶ Z} {u : Q ⟶ P}
    (hi : BProper i) (hb : BProper b) (hp : BProper p) (e : u ≫ b = p ≫ i)
    {a : Op i} {d : ℤ} (da : a.HasDegree d)
    {w : Op p} (dw : w.HasDegree 0) (ew : w.post p (Category.comp_id _) = Op.unit _) :
    ∃ y : Op b, y.HasDegree d ∧
      y.post b (Category.comp_id _) = a.post i (Category.comp_id _) := by
  have hu := BProper.of_comp (by rw [e]; exact hp.comp hi) hb.rep
  let z := a.thenAs w rfl
  have h : z.post p rfl = a := by
    unfold z
    rw [← Op.thenAs_post a w hi.rep hp (.id _) (Category.comp_id _) (Category.id_comp _),
      ew, Op.thenAs_unit _ hi.rep]
  refine ⟨z.post u e, ?_, ?_⟩
  · exact (show z.HasDegree d from (add_zero d) ▸ da.thenAs dw rfl).post _
  · rw [Op.post_post _ hu hb (.id _) _ _ (by rwa [Category.comp_id]), ← h,
      Op.post_post _ hp hi (.id _) _ _ (Category.comp_id _)]
    simp only [e]

variable [Orientation k]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
  [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]
  [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E]
  [MarkerOrientationLaws p k n E] [MarkerProper p k n E]
  [DropHomotopy p k n E] [JetAcyclic p k n E] [Dome p k n E]
  [ChernAPI k] [chain.BrickMass p k n E] [SingleTop p k n E] [GradeLaw (Space k)]
  [IsAlgClosed k] [PointMarkerAPI p k n E] [MarkerAPI p k n E]
  [OpDetectAPI k] [FlatBasic k] [ChowModelAPI k] [AffineEtaleAPI k]
  [PostmarkAPI p k n E] [Pristine p k n E] [PristinePD p k n E]

omit [ProperCancel (Space k)] in
private lemma recovery [J.Valid p k n σ] (r : MarkRange ([] : List (Step n E)) a t l) :
    let f := project t l (Postmark.std p k n σ a).mark
    BProper f ∧ ∃ w : Op f, w.HasDegree 0 ∧ w.post f (Category.comp_id _) = Op.unit _ := by
  let x := (Postmark.std p k n σ a).mark
  have hx : marked.MapsBounded x a := bounded.ι_mapsBounded.comp _
  let m : ℚ := J.levelIndex p k n σ t
  have hm : m ≠ 0 := by unfold m; exact_mod_cast J.levelIndex_ne p k n σ t
  have eq : crust t l x = m • (1 : A _) := by
    have h : amount t l x = m • (1 : A (pt k)) := by
      rw [show x = _ from Postmark.mark_std]; exact amount_std r
    simpa only [chain.brick_nil,map_one] using (amount_iff r hx (by simp) _).mp h
  refine ⟨homecoming r hx,m⁻¹ • portion t l x, ?_, ?_⟩
  · exact Op.mem_graded.mp (Submodule.smul_mem _ _ (Op.mem_graded.mpr (portion_degree r hx)))
  · rw [← Op.postₗ_apply,map_smul]
    change m⁻¹ • crust t l x = _
    rw [eq, inv_smul_smul₀ hm]
    rfl

variable [MarkProper p k n E]

private lemma supported [J.Valid p k n σ] (r : MarkRange w a t l)
    {Z : Space k} {i : Z ⟶ uAtlas p k σ w l} (hi : BProper i)
    (e : i ≫ returnLeg.path .. ≫ chain.src .. = i ≫ returnLeg.path .. ≫ chain.tgt ..)
    {d : ℤ} {α : Op i} (hα : α.HasDegree d) :
    ∃ x : Op (bounded p k σ w a).toPt, x.HasDegree (d - wordDim w) ∧
      (bounded.pd t l x).post (pieceProject ..) (Category.comp_id _) =
        α.post i (Category.comp_id _) := by
  let v : List (Step n E) := []
  let g : Z ⟶ uAtlas p k σ v l :=
    returnLeg.lift (i ≫ returnLeg.base ..)
      (i ≫ returnLeg.path .. ≫ chain.src .. ≫ chain.nil ..)
      (i ≫ returnLeg.clutch ..) (by simp [v]) (by simp)
      (by simpa [v, chain.tgt_nil] using e.symm)
  have s : MarkRange v a t l := ⟨(Nat.cast_le.mpr (by simp [v])).trans r.path,r.clutch⟩
  let z := Postmark.std p k n σ a
  let f := project t l z.mark
  let b := pieceProject p k σ w a t l
  obtain ⟨h,u,dw,ew⟩ := recovery (p := p) (k := k) (σ := σ) s
  -- Q bridges: over Z take the recovered branch from the empty word;
  -- maps into the desired branch by the common root.
  obtain ⟨Q,j,q,v'⟩ := obtain_pb f g
  let c := j ≫ uBranch.map _ _ z.peg rfl ≫ root p k σ s
  have m : c ≫ oak.clutch .. = (q ≫ i) ≫ returnLeg.clutch .. := by
    exact congrArg (· ≫ returnLeg.clutch ..) v'.w
  have hb : BProper b := MarkerProper.project r bounded.ι_mapsBounded bounded.proper
  have uw : (u.base v').post q (Category.comp_id _) = Op.unit _ := by
    rw [← Op.post_base u h (.id _) (.id_vert g) v' (e := Category.comp_id _),
        ew,Op.unit_base]
  obtain ⟨y,dy,ey⟩ := carry hi hb (h.base v')
    ((root_pb p k σ r).lift_snd _ _ m) hα (dw.base v') uw
  have law := bounded.pd_gradedIso (p := p) (k := k) (σ := σ) r
  obtain ⟨x,rfl⟩ := law.bijective.surjective y
  exact ⟨x,(law.degree ..).mp (by rwa [sub_add_cancel]),ey⟩

omit [FlatBasic k] in
theorem proof [J.AllValid] [EulerAPI k] [FlatAPI k] : Obtain p k n E where
  line σ {w} d s h _ _ l r := by
    let u := returnLeg.path w l (latSpace.F p k n 1 σ) (𝟙 _)
    let z := s.pull u
    have d1 : ((QC.pull u).obj d.sheaf).HasRank 1 := d.isLine.pull _
    obtain ⟨W,i,b,hi,e,hb,v⟩ :=
      rectify (z.zeros_proper d1) (euler_degree d1 z) p (u ≫ chain.src ..) (u ≫ chain.tgt ..)
        (fun x => h _ (z.mem_zeros.mp x.property))
    rw [c1, ← chern_pull d.isLine.isBundle, ← EulerAPI.top d1 z, ← v]
    exact supported r hi e hb

end OAI.NumberTheory.Langlands.LatticeModifications.Obtain
