module

public import OAI.NumberTheory.Langlands.AG.Reveal
public import OAI.NumberTheory.Langlands.AG.Plate
public import OAI.NumberTheory.Langlands.AG.SupOp.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Paint
public import OAI.NumberTheory.Langlands.AG.Chern
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Criteria for Paint / Print on raw nodes

Prove ungraded readout on profiles with rectangles after composing
to an acyclic groupoid. `Print` (for global use) is also allowed to
shrink to an invariant open neighborhood of the support.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

open AG Space _root_.CategoryTheory Set EO GD

variable {k : Type} [Field k]
  {S T Y : Space k} {G : GD Y}
  [ChowBM k] [Biv (Space k)] [Orientation k] {ι : Type}
  {X : Node k} {j : ℕ} {α : X.E}
  {P : MvPolynomial ι ℚ} {L : ι → ELine X.gd}

def enamel (M : ι → ELine (GD.discrete S)) : MvPolynomial ι ℚ →ₐ[ℚ] A S :=
  MvPolynomial.aeval (fun i => c1 (M i).val)

variable [ChernAPI k]

lemma pull_enamel (M : ι → ELine (GD.discrete S)) (b : T ⟶ S) :
    A.pull b (enamel M P) =
      enamel (fun i => (M i).pull (fromDiscrete _ b)) P := by
  suffices ((A.pull b).comp (enamel M)) = enamel (fun i => (M i).pull (fromDiscrete _ b)) by
    rw [← this]; rfl
  ext i : 1
  simp only [enamel, AlgHom.comp_apply, MvPolynomial.aeval_X]
  exact (c1_pull _ _).symm

lemma enamel_degree (M : ι → ELine (GD.discrete S)) (h : P.IsHomogeneous j) :
    (enamel M P).HasDegree (j : ℤ) :=
  Mosaic.aeval_degree k _ (fun _ => c1_degree _) h

variable [BMLaws (Space k)] [CycleAPI k]
  [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma Paint.of_rect
    {U : Set X.space.Pt} (stable : X.gd.Stable U)
    (clopen : IsClopen U) (full : U ⊆ X.cap)
    (hom : P.IsHomogeneous j)
    {f : X.space ⟶ Y} (F : X.gd.Map G f) (acy : G.Acyclic)
    (test : ∀ {S} (t : EO.Profile X.gd S) {s} (e : t.Cut X.cap s),
      t.Cut U univ →
      ∀ a, (t.post F).Rect a →
      ∀ M, (∀ i, t.Plate (L i) (M i)) →
        SupOp.ink (t.act e α) = enamel M P) :
    X.Paint U j α L P := by
  refine ⟨stable, clopen, full, hom, ?_⟩
  intro S t inside s e M hm
  have cs := e.closed X.closed
  have key : SupOp.ink (t.act e α) = enamel M P := by
    apply A.equal_rect (t.post F) acy
    intro T b a r
    rw [SupOp.pull_ink cs b rfl, (t.over_base b).act (e.base b) e rfl, pull_enamel]
    exact test _ _ (inside.base b) _ r _ (fun i => Profile.Plate.base (hm i) b)
  have part : t.act e (EO.part j α) = Op.part (t.act e α) j :=
    EO.eval_part X.closed (Profile.test e) j α
  unfold SupOp.ink at key
  rw [part, ← Op.part_post _ (locus.proper cs) (.iso _), key]
  exact (enamel_degree M hom).part_self (.iso _)

omit [ChernAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)] in
lemma Print.off
    (clopen : IsClopen X.cap)
    {d : EStamp X.gd} (sub : d.supp ⊆ X.cap)
    (hom : P.IsHomogeneous (j - 1)) (low : j = 0 → P = 0) :
    X.Print X.capᶜ j α d L P := by
  refine ⟨X.stable.compl, clopen.compl, inter_subset_right.trans sub, hom, low, ?_⟩
  intro _ t inside s e _ _ _ _
  apply Op.ext
  intro T U _ _ v _ sq _
  have : IsEmpty U.Pt := by
    refine ⟨fun p => ?_⟩
    obtain ⟨x,q⟩ := t.surj.fpqc.pt (ptMap (locus.incl s) (ptMap v p))
    exact (inside.iff x).mp trivial ((e.iff x).mp (by rw [q]; exact locus.mem _))
  have : Good U := (locus.proper (e.closed X.closed)).rep sq
  exact (Cy.classMap_surjective U).subsingleton.elim _ _

variable [FlatAPI k] [TotalChowAPI k]

lemma Print.of_rect
    {d : EStamp X.gd} (sub : d.supp ⊆ X.cap)
    (hom : P.IsHomogeneous (j - 1)) (low : j = 0 → P = 0)
    {V : Set X.space.Pt} (stable : X.gd.Stable V)
    (closed : IsClosed V) (miss : X.cap ⊆ Vᶜ)
    {f : X.space ⟶ Y} (F : X.gd.Map G f) (acy : G.Acyclic)
    (test : ∀ {S} (t : EO.Profile X.gd S) {s} (e : t.Cut X.cap s),
      t.Cut Vᶜ univ →
      ∀ a, (t.post F).Rect a →
      ∀ M, (∀ i, t.Plate (L i) (M i)) →
        ∀ b, t.Sees d b →
          t.act e α = Op.scale (enamel M P) (SupOp.traceInk b s)) :
    X.Print univ j α d L P := by
  refine ⟨X.gd.stable_univ, isClopen_univ, inter_subset_right.trans sub, hom, low, ?_⟩
  intro S t _ s e M hm b hb
  have cs := e.closed X.closed
  have rep := (locus.proper cs).rep
  suffices key : t.act e α = Op.scale (enamel M P) (SupOp.traceInk b s) by
    have part : t.act e (EO.part j α) = Op.part (t.act e α) j :=
      EO.eval_part X.closed (Profile.test e) j α
    rw [part, key]
    refine Op.HasDegree.part_self ?_ rep
    obtain rfl|pos := Nat.eq_zero_or_pos j
    · rw [low rfl, map_zero]
      have z : (0 : A S).HasDegree (-1) := (Op.graded _ _).zero_mem
      exact z.thenAs (SupOp.traceInk_degree b s) (Category.comp_id _)
    · exact (show ((j - 1 : ℕ) : ℤ) + 1 = j by omega) ▸
        (enamel_degree M hom).thenAs (SupOp.traceInk_degree b s) (Category.comp_id _)
  let V' := (t.loc V)ᶜ
  let i := locus.incl V'
  have cut : t.Cut Vᶜ V' := by
    unfold Profile.Cut V'
    rw [preimage_compl, t.cut stable, preimage_compl]
  apply SupOp.equal_open (u := i) rep
    (openImm_onSet (((t.cut stable).closed closed).isOpen_compl))
    (by dsimp only [i,locus.incl]; rw [range_ptMap_onSet]; exact e.mono cut miss)
  rw [(t.over_base i).act (e.base i) e rfl, SupOp.pull_scale cs, pull_enamel,
    SupOp.traceInk_pull cs (hb.cut.mono e sub) (fromDiscrete _ i)]
  have inside : (t.base i).Cut Vᶜ univ :=
    (show ptMap i ⁻¹' V' = univ from eq_univ_of_forall (fun x => locus.mem x)) ▸ cut.base i
  have cs' := (e.base i).closed X.closed
  apply SupOp.equal_rect ((t.base i).post F) (locus.proper cs').rep acy
  intro T g a r
  rw [((t.base i).over_base g).act ((e.base i).base g) (e.base i) rfl,
    SupOp.pull_scale cs', pull_enamel,
    SupOp.traceInk_pull cs' ((hb.base i).cut.mono (e.base i) sub) (fromDiscrete _ g)]
  exact test _ _ (inside.base g) _ r _ (fun j => (Profile.Plate.base (hm j) i).base g)
    _ ((hb.base i).base g)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
