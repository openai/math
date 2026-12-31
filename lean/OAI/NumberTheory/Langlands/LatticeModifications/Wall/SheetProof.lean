module

public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionTuple
public import OAI.NumberTheory.Langlands.AG.Separated
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Envelope
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI

/-! Extending a cartesian GD map to a product with invariant coordinate. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y T : Space k} {G : GD X} {H : GD Y}
  {f : X ⟶ Y} {q : X ⟶ T}

def spanning (H : GD Y) (T : Space k) : H.Action (prod.fst : Y ×ₛ T ⟶ Y) :=
  (GD.Action.trivial H).rightConst T

def spanLift (F : G.Map H f) (hq : G.src ≫ q = G.tgt ≫ q) :
    G.Map (spanning H T).gd (prod.lift f q) where
  arr := pb.lift F.arr (G.src ≫ prod.lift f q) F.square_src
  src _ := rfl
  tgt a := Prod.ext (F.tgt a) (congrArg (fun g => g.app a) hq)
  comp a b h :=
    Subtype.ext (Prod.ext (F.comp a b h) (congrArg (prod.lift f q).app (G.src_comp a b h)))

lemma spanStable {F : G.Map H f} (h : F.Cart) (hq : G.src ≫ q = G.tgt ≫ q) :
    (spanning H T).gd.Stable (Set.range (ptMap (prod.lift f q))) :=
  (show (spanLift F hq).Cart from GD.Map.Cart.of_trans (D := (spanning H T).map) h (spanning H T).cart).range

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! Endpoint projection of a stroke sheet. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space Cup Degree

variable {k : Type} [Field k] {X Y T : Space k}
  {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

section
variable [ChartedAPI k]

lemma alongEnd (hs : Separated (ProjLine.π (pt k))) {g : Y ⟶ T}
    (ht : Charted T) {q : Y ⟶ (ProjLine (pt k)).perfection p}
    (hg : ClosedImm (prod.lift g q)) {j : X ⟶ Y}
    (hx : Charted X) (hj : ClosedImm j) {i : Fin 2}
    (hz : Set.range (ptMap j) ⊆ (coord q i).zeroSet) : ClosedImm (j ≫ g) := by
  have := hx.isPerfect p
  have := ht.isPerfect p
  let σ := ProjLine.face (pt k) i
  have hσ : ClosedImm σ :=
    .of_comp (by rw [ProjLine.face_π]; exact .of_isIso _) hs
  obtain ⟨a, ha⟩ := hσ.exists_lift hx.reduced (j ≫ q ≫ perfection.proj p _) (by
    rw [coord, QC.Sec.zeroSet_pull] at hz
    rintro _ ⟨x, rfl⟩
    rw [ptMap_comp]
    obtain ⟨z, he⟩ := hz (Set.mem_range_self x)
    rw [← he, ← ProjLine.faceZeros_inv, ptMap_comp]
    exact Set.mem_range_self _)
  let v := perfection.homLift p (T.toPt ≫ σ)
  have hv : (j ≫ g) ≫ v = j ≫ q := perfection.hom_ext p (by
    rw [Category.assoc (j ≫ _), perfection.homLift_proj, ← Category.assoc _ _ σ,
      Category.assoc j q, ← ha, show ((j ≫ g) ≫ T.toPt) = a from Subsingleton.elim ..])
  let b := prod.lift (𝟙 T) v
  have hb : Mono b :=
    have : Mono (b ≫ prod.fst) := inferInstanceAs (Mono (𝟙 T))
    mono_of_mono _ prod.fst
  refine .of_comp ?_ (.of_mono b)
  change ClosedImm (prod.lift (j ≫ g) ((j ≫ g) ≫ v))
  rw [hv]
  exact hj.comp hg

lemma squareAtEnd {W : Space k} {u : X ⟶ Y} {i : T ⟶ X} {j : W ⟶ Y}
    (hx : Charted X) (hy : Charted Y) (ht : Charted T) (hw : Charted W)
    (hi : ClosedImm i) (hj : ClosedImm j)
    (he : Set.range (ptMap i) = ptMap u ⁻¹' Set.range (ptMap j)) :
    ∃ b, IsPullback b i j u := by
  obtain ⟨b, hb⟩ := hj.exists_lift ht.reduced (i ≫ u) (by
    rintro _ ⟨x, rfl⟩
    rw [ptMap_comp]
    change ptMap i x ∈ ptMap u ⁻¹' Set.range (ptMap j)
    rw [← he]
    exact Set.mem_range_self _)
  let m := pb.lift b i hb
  have hj' := hj.pb_snd u
  have := hj'.mono
  have hm : ClosedImm m :=
    .of_comp hi (.of_mono (pb.snd j u))
  have : IsIso m := hm.isIso_of_reduced (hw.pullback hx hy (pb.isPullback ..)).reduced (by
    intro x
    have h : ptMap (pb.snd j u) x ∈ Set.range (ptMap i) := by
      rw [he, Set.mem_preimage, ← ptMap_comp, ← pb.condition, ptMap_comp]
      exact Set.mem_range_self _
    obtain ⟨z, hz⟩ := h
    exact ⟨z, hj'.pt.injective ((ptMap_comp ..).symm.trans hz)⟩)
  have hl : IsPullback m i (pb.snd j u) (𝟙 X) := .of_horiz_isIso ⟨rfl⟩
  exact ⟨b, hl.paste_horiz (pb.isPullback ..)⟩

end

variable [ChartDimAPI k]

lemma StrokeSheet.reel {W : Space k} (hs : Separated (ProjLine.π (pt k)))
    {G : GD T} {H : GD Y} {g : Y ⟶ T} {d : ℤ}
    {v : Y ⟶ (ProjLine (pt k)).perfection p}
    (h : StrokeSheet G d H g v)
    (hx : Charted X) (ht : Charted T) {u : X ⟶ Y} (hu : DenseRange (ptMap u))
    {i : Fin 2} {r : W ⟶ X} (hw : Charted W) (hd : DimLE W d) (hr : ClosedImm r)
    (he : Set.range (ptMap r) = (coord (u ≫ v) i).zeroSet) :
    ∃ (Z : Space k) (j : Z ⟶ Y) (b : W ⟶ Z),
      Fiber G d g (coord v i) j ∧ IsPullback b r j u := by
  let s := (coord v i).zeroSet
  have hy := h.stage.charted
  have := h.irred
  have hc : IsClosed s :=
    (coord v i).isClosed_zeroSet ((ProjLine.O1 (pt k)).isLine.isBundle.pull _)
  have hs' : H.Stable s := by
    intro a
    dsimp only [s, coord]
    rw [QC.Sec.zeroSet_pull, Set.mem_preimage, Set.mem_preimage, ← ptMap_comp,
      ← ptMap_comp, ← Category.assoc, ← Category.assoc, h.invariant]
  have he' : Set.range (ptMap r) = ptMap u ⁻¹' s :=
    he.trans ((coord v i).zeroSet_pull u)
  have hn : Slim s d := by
    by_cases e : s = Set.univ
    · rw [e, Set.preimage_univ] at he'
      refine (Slim.closure_range_image hw hy (r ≫ u) hd).subset ?_
      rw [show ptMap (r ≫ u) = ptMap u ∘ ptMap r from funext <| ptMap_comp r u,
        Set.range_comp, he', Set.image_univ, hu.closure_range]
      exact Set.subset_univ _
    · exact .of_dense hy h.dim hc (hc.isOpen_compl.dense (Set.nonempty_compl.mpr e))
  have hj := hy.red_closed hc
  have hz := hy.red hc.isLocallyClosed
  obtain ⟨b, square⟩ := squareAtEnd hx hy hw hz hr hj (by rw [range_red]; exact he')
  refine ⟨_, _, b, ⟨hj, range_red _, hz, hn.dim_red hy hc,
    alongEnd hs ht h.closed hz hj (range_red s).subset, ?_⟩, square⟩
  rw [show ptMap ((Y.red s).ι ≫ g) = ptMap g ∘ ptMap (Y.red s).ι from funext <| ptMap_comp _ _,
    Set.range_comp, range_red]
  obtain ⟨_, hf⟩ := h.stage.cart
  exact GD.Map.Cart.image hf hs'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! Raw stroke envelope as closure of the image relation. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space Cup Degree

variable {k : Type} [Field k] {B X Y T A P : Space k}

private lemma monoGraph {z : B ⟶ A} {g : Y ⟶ A} {v : Y ⟶ P}
    {t : T ⟶ B} {a : T ⟶ Y} (sq : IsPullback t a z g)
    (h : Mono (prod.lift g v)) :
    Mono (prod.lift t (a ≫ v)) where
  right_cancellation f f' e := by
    have h₁ : f ≫ t = f' ≫ t := congrArg (· ≫ prod.fst) e
    refine sq.hom_ext h₁ ((cancel_mono (prod.lift g v)).mp (prod.hom_ext ?_ ?_))
    · change f ≫ a ≫ g = f' ≫ a ≫ g
      rw [← sq.w, ← Category.assoc, h₁, Category.assoc]
    · change f ≫ a ≫ v = f' ≫ a ≫ v
      exact congrArg (· ≫ prod.snd) e

variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
  [EmbeddingAPI]

lemma line_proj : ProjMap (ProjLine.π (pt k)) :=
  ProjMap.of_closedImm (.of_isIso (𝟙 (ProjLine (pt k))))

variable [ChartDimAPI k]

private lemma lineProper : PQPProper ((ProjLine (pt k)).perfection p).toPt := by
  have := (PerfectQP.pt (k := k) p).charted.isPerfect p
  exact (line_proj.pqpProper p).comp (.of_isIso (perfection.proj p _))

variable {G : GD B} {I : GD A} {z : B ⟶ A}
  {H : GD X} {f : X ⟶ B} {d : ℤ}
  {q : X ⟶ (ProjLine (pt k)).perfection p}

private lemma sheetImg (hi : StrokeSheet G d H f q)
    {F : G.Map I z} (hF : Cart F) (ha : PerfectQP A) (hy : I.Airy) :
    ∃ (Y : Space k) (J : GD Y) (g : Y ⟶ A)
      (v : Y ⟶ (ProjLine (pt k)).perfection p) (e : X ⟶ Y),
      StrokeSheet I d J g v ∧ PerfectQP Y ∧ DenseRange (ptMap e) ∧
      e ≫ g = f ≫ z ∧ e ≫ v = q := by
  let P := (ProjLine (pt k)).perfection p
  let W := A ×ₛ P
  let u : X ⟶ W := prod.lift (f ≫ z) q
  let s := closure (Set.range (ptMap u))
  let i := (W.red s).ι
  let L := (spanning I P).gd
  have hx := hi.stage.charted
  have hw : PerfectQP W :=
    ha.prod (lineProper.rep.domain (PerfectQP.pt p))
  have hc : IsClosed s := isClosed_closure
  have hj : ClosedImm i := hw.charted.red_closed hc
  obtain ⟨e, he⟩ := hj.exists_lift hx.reduced u (by
    rw [range_red]
    exact subset_closure)
  have hd : DenseRange (ptMap e) := hj.pt.isInducing.dense_iff.mpr (by
    rw [← Set.range_comp, ← show ptMap (e ≫ i) = ptMap i ∘ ptMap e from funext <| ptMap_comp _ _,
      he]
    change ∀ x, ptMap i x ∈ s
    exact fun x => (range_red s).subset (Set.mem_range_self x))
  refine ⟨_, Cup.red L s, i ≫ prod.fst, i ≫ prod.snd, e, ?_, hw.red hc.isLocallyClosed,
    hd, congrArg (· ≫ prod.fst) he, congrArg (· ≫ prod.snd) he⟩
  refine ⟨?_, (Slim.closure_range_image hx hw.charted u hi.dim).dim_red hw.charted hc,
    ?_, ?_, hj⟩
  · have hc' := Cart.action (spanning I P)
    have hl : L.Airy := hc'.airy hy
    have hs : L.Stable s := by
      obtain ⟨_, hg⟩ := hi.stage.cart
      exact (spanStable (hg.trans hF) hi.invariant).close hw.charted hl
    exact (stage_red hw.charted hl hc hs).comp
      ⟨hw.charted, lineProper.base (prod.isPullback _ _).flip, _, hc'⟩
  · have := hi.irred
    have h := (IrreducibleSpace.isIrreducible_univ X.Pt).image _
      (continuous_ptMap e).continuousOn
    rw [Set.image_univ] at h
    have hh := h.closure
    rw [hd.closure_range] at hh
    exact (irreducibleSpace_def _).mpr hh
  · refine Space.hom_ext fun _ x => ?_
    change prod.snd.app (i.app _) = prod.snd.app (i.app _)
    rw [← (redMap L s).src, ← (redMap L s).tgt]
    rfl

lemma sheetProof {R : Roster} [ChartDimAPI R.k] {S : Shape R}
    (hp : ∀ l : ℕ, [NeZero l] → PerfectQP (S.atlas l))
    (ha : ∀ l : ℕ, [NeZero l] → (S.gd l).Airy) :
    S.EnvelopeAPI where
  raw {O} _ _ _ _ _ _ {X H f q} hi := by
    let z := O.spBase
    obtain ⟨Y, I, g, v, e, hj, hy, hd, hz, he⟩ :=
      sheetImg hi O.equivariant_spBase.actor_cart (hp _) (ha _)
    let u := pb.lift f e hz.symm
    have sq := pb.isPullback z g
    refine ⟨_, _, _, _, _, _, _, u, hj, sq, ?_, hy, rfl, he, ?_⟩
    · have := monoGraph sq hj.closed.mono
      refine .of_comp ?_ (.of_mono (prod.lift (pb.fst z g) (pb.snd z g ≫ v)))
      change ClosedImm (prod.lift f (e ≫ v))
      rw [he]
      exact hi.closed
    · intro i W k h
      exact hj.reel line_proj.proper.separated hi.stage.charted (hp _).charted hd
        h.thin.charted h.thin.dim h.closed (by rw [he, h.range])

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
