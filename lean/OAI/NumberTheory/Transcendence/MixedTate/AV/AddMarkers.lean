module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.SemiUVE
import OAI.NumberTheory.Transcendence.MixedTate.AV.MatrixHom
import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard
import OAI.NumberTheory.Transcendence.MixedTate.AV.Construct

/-!
# The extra vector factor for the lattice
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

namespace AGp

lemma Extension.prod_right {S : Scheme.{0}} {G H K : AGp S}
    {i : G ⟶ H} {p : H ⟶ K} (h : Extension i p) (V : AGp S) :
    Extension (prodMap i (𝟙 V)) (fst _ _ ≫ p) where
  inj s x y e := prod_pt_ext
    (h.inj s (by simpa using congrArg ((fst _ _).pt s) e))
    (by simpa using congrArg ((snd _ _).pt s) e)
  exact s x := by
    constructor
    · intro e
      obtain ⟨z,hz⟩ := (h.exact s ((fst _ _).pt s x)).mp e
      exact ⟨pairPt z ((snd _ _).pt s x), prod_pt_ext (by simp [hz]) (by simp)⟩
    · rintro ⟨y,rfl⟩; simp [h.zero_pt]
  surj s := (h.surj s).comp ((extension_inr_fst _ _).surj s)

end AGp

namespace OneMotive.VecExt

open AGp

variable {k : Type} [Field k] {M : OneMotive k}

public lemma exists_markers (M : OneMotive k) (U : M.G.VecExt) :
    ∃ E : M.VecExt, E.toVecExt = U := by
  obtain ⟨u,h⟩ := Module.projective_lifting_property
    (U.p.pt _).toIntLinearMap M.u.toIntLinearMap (U.seq.surj _)
  exact ⟨⟨U,u.toAddMonoidHom,DFunLike.congr_fun h⟩, rfl⟩

variable {V : AGp (Sp k)} (E : M.VecExt) (c : V.VectorCoords (Fin M.r))

@[implicit_reducible]
def enlarge : M.VecExt where
  total := E.total.prod V
  ker := E.ker.prod V
  i := prodMap E.i (𝟙 V)
  p := fst _ _ ≫ E.p
  vector := E.vector.prod c.isVector
  seq := E.seq.prod_right V
  u := .mk' (fun y => pairPt (E.u y) (c.intPoint y)) (by
    intros; rw [map_add, map_add, pairPt_add])
  projects y := by simp [E.projects]

lemma enlarge_map (F : M.VecExt) (g : E.total ⟶ F.total) (hg : g ≫ F.p = E.p) :
    ∃ f : (E.enlarge c).total ⟶ F.total,
      f ≫ F.p = (E.enlarge c).p ∧ ∀ y, f.pt _ ((E.enlarge c).u y) = F.u y := by
  have h (y) : ∃ v, F.i.pt _ v = F.u y - g.pt _ (E.u y) :=
    (F.seq.exact _ _).mp (by
      rw [map_sub, F.projects, ← E.projects]
      exact sub_eq_zero.mpr (congr_pt hg _).symm)
  choose v hv using h
  have ha (y z) : v (y+z) = v y + v z :=
    F.seq.inj _ (by simp [hv]; abel)
  obtain ⟨u,hu⟩ := c.exists_hom_intPoint F.vector (.mk' v ha)
  refine ⟨copair g (u ≫ F.i), ?_, ?_⟩
  · change _ = fst _ _ ≫ E.p
    simp [copair, Preadditive.add_comp, F.seq.zero, hg]
  · simp [enlarge, hu, hv]

variable [ExpTheory] {s : (Sp k).pt ℂ}

lemma enlarge_dim (hb : E.total.Balanced s) :
    (E.enlarge c).total.dim = M.rank := by
  change (E.total.prod V).dim = _
  rw [dim_prod,c.dim,Fintype.card_fin,rank,← finrank_lie_eq E.total s,hb.finrank,
    ← (E.toVecExt.liftZ s).finrank_eq, M.semi.dim_lattice]

lemma enlarge_balanced (hb : E.total.Balanced s) : (E.enlarge c).Balanced s := by
  let F := E.enlarge c
  refine (F.balanced_iff).mpr ⟨enlarge_dim E c hb, ?_⟩
  rw [F.range_lift]
  let i : E.total ⟶ F.total := inl _ _
  let p : F.total ⟶ V := snd _ _
  let L := Submodule.span ℂ (Set.range (Lambda.logLinear F.total F.u s))
  have hL (w : F.total.Lambda F.u s) : w.log ∈ L :=
    Submodule.subset_span ⟨w,rfl⟩
  have h₁ : ⊤ ≤ L.comap (i.d s) := by
    rw [← hb.span, Submodule.span_le]
    intro v hv
    exact hL (Lambda.incl _ _ _ ⟨_,d_lattice i v hv⟩)
  have pu (y) : p.pt _ (F.u y) = c.intPoint y := snd_pairPt ..
  have h₂ : ⊤ ≤ L.map (p.d s) := by
    rw [← ((Pi.basisFun _ _).map (c.lie s).symm).span_eq, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    obtain ⟨v,hv⟩ := F.exp_surjective s (F.total.ratMap s (F.u (Pi.basisFun ℤ _ j)))
    refine ⟨v, hL ⟨_,_,hv⟩, (c.lie s).injective ?_⟩
    funext l
    rw [← c.val_exp (p.d s v), ← pt_exp, hv, pt_ratMap, pu]
    simp [Pi.single_apply]
  apply top_unique
  intro v _
  obtain ⟨w,hw,ew⟩ := h₂ (Submodule.mem_top (x := p.d s v))
  have seq : Extension i p := extension_inl_snd ..
  obtain ⟨u,hu⟩ := (seq.exact_d s (v-w)).mp (by simp [ew])
  rw [← sub_add_cancel v w, ← hu]
  exact L.add_mem (h₁ (Submodule.mem_top (x := u))) hw

public lemma exists_weak [AVUVETheory] (M : OneMotive k) (s : (Sp k).pt ℂ) :
    ∃ E : M.VecExt, E.Balanced s ∧ ∀ F : M.VecExt, ∃ f : E.total ⟶ F.total,
      f ≫ F.p = E.p ∧ ∀ y, f.pt _ (E.u y) = F.u y := by
  obtain ⟨U,hb,h⟩ := M.semi.exists_weak s
  obtain ⟨P,rfl⟩ := exists_markers M U
  obtain ⟨_,⟨d⟩⟩ := exists_VectorCoords (Sp k) (Fin M.r)
  refine ⟨P.enlarge d, P.enlarge_balanced d hb, ?_⟩
  intro F
  obtain ⟨g,hg⟩ := h F.toVecExt
  exact P.enlarge_map d F g hg

end OneMotive.VecExt
end OAI.NumberTheory.Transcendence
