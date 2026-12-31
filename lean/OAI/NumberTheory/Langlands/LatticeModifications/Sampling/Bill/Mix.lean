module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Billow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
import OAI.NumberTheory.Langlands.AG.Space.External

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill

/-! ## Mix -/

@[expose] public noncomputable section

open AG Space Wall _root_.CategoryTheory

lemma prod_open {k : Type} [CommRing k] {X Y X' Y' : Space k}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : OpenImm f) (hg : OpenImm g) :
    OpenImm (prod.map f g) :=
  (hf.base (prod.map_fst_pb f Y)).comp (hg.base (prod.map_snd_pb X' g))

variable {G : Ground} {ι κ σ : Type} (e : σ ≃ ι ⊕ κ)

def parcel : G.meadow ι ×ₛ G.meadow κ ⟶ G.meadow σ where
  app x k := Sum.elim x.1 x.2 (e k)
  naturality f x := by
    funext k
    change Sum.elim ((G.meadow ι).map f x.1) ((G.meadow κ).map f x.2) (e k) =
      (core.map G.p f).hom (Sum.elim _ _ (e k))
    cases e k <;> rfl

abbrev left : ι → σ := e.symm ∘ Sum.inl

abbrev right : κ → σ := e.symm ∘ Sum.inr

lemma parcel_bij : Function.Bijective (Sum.elim (left e) (right e)) := by
  have h : Sum.elim (left e) (right e) = e.symm := by funext i; cases i <;> rfl
  exact h.symm ▸ e.symm.bijective

open Ground.meadow

lemma parcel_left : parcel (G := G) e ≫ reindex (left e) = prod.fst := by
  ext A x
  funext i
  change Sum.elim x.1 x.2 (e (e.symm _)) = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma parcel_right : parcel (G := G) e ≫ reindex (right e) = prod.snd := by
  ext A x
  funext i
  change Sum.elim x.1 x.2 (e (e.symm _)) = _
  rw [Equiv.apply_symm_apply]
  rfl

instance : IsIso (parcel (G := G) e) := by
  refine ⟨prod.lift (reindex (left e)) (reindex (right e)), ?_, ?_⟩
  · ext A x
    exact Prod.ext (congrArg (fun f => f.app x) (parcel_left e))
      (congrArg (fun f => f.app x) (parcel_right e))
  · ext A x
    funext i
    change Sum.elim (x ∘ left e) (x ∘ right e) (e i) = x i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    rw [Equiv.apply_symm_apply]
    cases j <;> rfl

variable {X Y : Space G.k}

def pack (f : X ⟶ G.meadow ι) (g : Y ⟶ G.meadow κ) : X ×ₛ Y ⟶ G.meadow σ :=
  prod.map f g ≫ parcel e

lemma pack_open {f : X ⟶ G.meadow ι} {g : Y ⟶ G.meadow κ}
    (hf : OpenImm f) (hg : OpenImm g) :
    OpenImm (pack e f g) :=
  (prod_open hf hg).comp (OpenImm.of_isIso _)

end

/-! ## Glass -/

@[expose] public noncomputable section

open AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]
  (x : S.atlas l (baseAlg R.k))

/-- New coordinates in the billow chart. -/
def scan : billow x ⟶ R.meadow (S.Rung ⊕ S.Wing l) :=
  pack (.refl _) (𝟙 _) (billReed x)

lemma scan_open : OpenImm (scan x) :=
  pack_open _ (OpenImm.of_isIso _) (bill_open x)

end

/-! ## PackOp -/

public section

open AG Space Wall _root_.CategoryTheory

section
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
  {X Y Z U V W : Space k} {a : Z ⟶ X} {b : Z ⟶ Y} {c : W ⟶ U} {d : W ⟶ V} {h : W ⟶ Z}

/- As `boxOp_equiv`. -/
lemma box_flat {m n} {f : U ⟶ X} {g : V ⟶ Y}
    (s : Rect a b) (t : Rect c d) (x : AbsOp X) (y : AbsOp Y)
    (hx : BRep (toPt X)) (hy : BRep (toPt Y))
    (hf : BFlat f m) (hg : BFlat g n)
    (ex : c ≫ f = h ≫ a) (ey : d ≫ g = h ≫ b) :
    boxOp t (x.chain (flatOp f)) (y.chain (flatOp g)) = (boxOp s x y).chain (flatOp h) := by
  obtain ⟨P,p,q,r⟩ := obtain_pb f a
  have s' : Rect p (q ≫ b) := r.paste_vert s
  obtain ⟨j,hp,hq⟩ := r.exists_lift c h ex
  have ev : d ≫ g = j ≫ (q ≫ b) := by rw [ey, ← Category.assoc,hq]
  have hu : BRep (toPt U) := hf.rep.comp hx
  have hv : BRep (toPt V) := hg.rep.comp hy
  have hz : BRep (toPt Z) := (hy.base s.flip).comp hx
  have r' := rect_factor s'.flip t.flip ev hp
  rw [← boxOp_flip t _ _ hu hv,
    boxOp_left s'.flip t.flip _ _ hy hu _ hg.rep ev hp,
    boxOp_flip s' _ _ hu hy,
    boxOp_left s s' _ _ hx hy _ hf.rep r.w rfl,
    Op.chain_assoc _ _ _ hz (hf.rep.base r) (hg.rep.base r') hq]
  congr 1
  rw [flatOp_base hf r, flatOp_base hg r']
  exact flatOp_thenAs (hf.base r) (hg.base r') hq

lemma box_prod {f : U ⟶ X} {g : V ⟶ Y}
    (x : AbsOp X) (y : AbsOp Y)
    (hx : BRep (toPt X)) (hy : BRep (toPt Y))
    (hf : OpenImm f) (hg : OpenImm g) :
    (boxOp (prod.isPullback ..) x y).chain (flatOp (prod.map f g)) =
      boxOp (prod.isPullback ..) (x.chain (flatOp f)) (y.chain (flatOp g)) :=
  (box_flat (h := prod.map f g) (prod.isPullback ..) (prod.isPullback ..) x y
    hx hy hf.bsmooth.flat hg.bsmooth.flat rfl rfl).symm

lemma chain_id (x : AbsOp X) (hx : BRep (toPt X)) :
    x.chain (flatOp (𝟙 X)) = x := by
  rw [flatOp_id]
  exact Op.thenAs_unit _ hx

lemma chain_flat {f : U ⟶ Y} {g : Y ⟶ X} {m n}
    (x : AbsOp X) (hx : BRep (toPt X)) (hg : BFlat g m) (hf : BFlat f n) :
    (x.chain (flatOp g)).chain (flatOp f) = x.chain (flatOp (f ≫ g)) := by
  rw [Op.chain_assoc _ _ _ hx hg.rep hf.rep rfl, flatOp_thenAs hg hf]

end

variable {G : Ground} [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [FlatBasic G.k] [G.Basis]
  {ι κ σ : Type} {X Y : Space G.k} [Fintype ι]

lemma chart_id : G.chartOp ι (𝟙 _) = G.meadowOp ι :=
  chain_id _ (G.meadow_strong ι).rep

lemma chart_flat {f : X ⟶ Y} {g : Y ⟶ G.meadow ι} {m n} (hg : BFlat g m) (hf : BFlat f n) :
    G.chartOp ι (f ≫ g) = (G.chartOp ι g).chain (flatOp f) :=
  (chain_flat _ (G.meadow_strong ι).rep hg hf).symm

lemma chart_pack [Fintype κ] [Fintype σ] (e : σ ≃ ι ⊕ κ)
    {f : X ⟶ G.meadow ι} {g : Y ⟶ G.meadow κ} (hf : OpenImm f) (hg : OpenImm g) :
    G.chartOp σ (pack e f g) =
      boxOp (prod.isPullback ..) (G.chartOp _ f) (G.chartOp _ g) := by
  rw [Ground.chartOp, G.meadow_split (parcel_bij e)]
  refine (box_flat _ _ _ _ (G.meadow_strong ι).rep (G.meadow_strong κ).rep
    hf.bsmooth.flat hg.bsmooth.flat ?_ ?_).symm
  · rw [pack, Category.assoc, parcel_left]; rfl
  · rw [pack, Category.assoc, parcel_right]; rfl

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill
