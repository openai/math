module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Rel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Hold

/-!
# Stationary nets

Suppose a BG is such that any stable closed piece containing a
center contains the generic object; and all its satellite objects
factor through some equivariant quasi-affine piece. In this situation
a constant string forces the curve not to move.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands Langlands

open _root_.CategoryTheory Langlands.AG Space Set Shape

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Special O} {A B : R.Alg}

variable {K : CFF.FunctionField R.k} {T : Finset K.Places} (b : BG Y K T)

/-- The stationary situation. -/
structure Eddy : Prop where
  generic (w : K.Places) {Z} (hc : IsClosed Z) (hs : Y.gd.Stable Z) :
    point (b.center w).pt ⊥ ∈ Z → point b.gen.pt ⊥ ∈ Z
  corner : ∃ (X : Space R.k) (_ : IsQuasiAffine X)
    (f : X ⟶ Y.space) (_ : Mono f) (G : GD X) (F : G.Map Y.gd f), F.Cart ∧
      ∀ w, (b.sat w).pt ∈ range f.app

variable {X : Space R.k}

variable [AmpleAPI]

lemma satellite_constant (hx : IsQuasiAffine X) (g : X K.Gen)
    (l : ∀ w, X (K.Loc w))
    (e : ∀ w, X.map (K.locGen w) (l w) = g) (v : K.Places) :
    X.map (fromBase K.Gen) (X.map (K.locRes v) (l v)) = g := by
  obtain ⟨A,j,hj⟩ := hx.openImm
  apply (Space.mono_iff_injective j).mp hj.mono _
  let a : A ⟶ K.Gen := j.app g
  let a' (w) : A ⟶ K.Loc w := j.app (l w)
  have aa (w) (x : A) : K.locGen w (a' w x) = a x := by
    have h : a' w ≫ K.locGen w = a := by
      rw [show a = j.app g from rfl, ← e w,j.naturality]
      rfl
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x
  rw [j.naturality,j.naturality]
  change (a' v ≫ K.locRes v) ≫ fromBase K.Gen = a
  ext x
  change fromBase K.Gen (K.locRes v (a' v x)) = a x
  obtain ⟨c,hc⟩ := K.constant (x := a x) fun w => by
    rw [← aa w]
    exact (a' w x).property
  have e : a' v x = algebraMap R.k _ c := Subtype.ext ((aa v x).trans hc.symm)
  rw [e]
  change fromBase K.Gen ((K.locRes v).hom _) = _
  rw [AlgHom.commutes]
  exact hc

theorem Eddy.constant (h : Eddy b) (c : Badge S (baseAlg R.k))
    (e : str b.gen.badge = str (c.map (fromBase K.Gen))) :
    ∃ x : RootPt Y (baseAlg R.k), Rel b.gen (x.map (fromBase K.Gen)) := by
  obtain ⟨X,hx,f,hf,G,F,hcart,r⟩ := h.corner
  obtain ⟨g,hg,eg⟩ := setBadge b.gen _ e
  have step (w) : ∃ y : RootPt Y (K.Loc w),
      y.pt ∈ range f.app ∧ y.badge = c.map (fromBase _) ∧ y.map (K.locGen w) = g := by
    have e' : (c.map (fromBase _)).map (K.locGen w) = g.badge := by
      rw [← Badge.map_comp, fromBase_comp, eg]
    have a : Rel b.gen ((b.sat w).map (K.locGen w)) := ⟨_,_,b.compat w⟩
    have d : str (b.sat w).badge = str (c.map (fromBase _)) := by
      apply str_desc (f := K.locGen w) (fun _ _ => Subtype.ext)
      rw [e']
      exact (a.symm.trans hg).str_eq
    obtain ⟨y,hy,ey⟩ := setBadge _ _ d
    refine ⟨y,?_,ey,(hy.symm.map _ |>.trans (a.symm.trans hg)).eq ?_⟩
    · obtain ⟨z,hz⟩ := r w
      obtain ⟨u,h₁,h₂⟩ := rel_arrow hy
      obtain ⟨u,rfl,_⟩ := hcart.sq.exists_app u z (h₁.trans hz.symm)
      exact ⟨_,(F.tgt u).symm.trans h₂⟩
    · change y.badge.map _ = _
      rw [ey,e']
  choose y hr eb em using step
  choose z ez using hr
  let v : K.Places := Classical.ofNonempty
  have e (w) : f.app (X.map (K.locGen w) (z w)) = g.pt := by
    rw [f.naturality, ez]
    exact congrArg RootPt.pt (em w)
  refine ⟨(y v).map (K.locRes v), ?_⟩
  convert hg using 1
  apply RootPt.ext
  · change ((y v).badge.map _).map _ = _
    rw [eb,eg,← Badge.map_comp,← Badge.map_comp,fromBase_comp]
  · change Y.space.map _ (Y.space.map _ (y v).pt) = _
    rw [← ez, ← f.naturality, ← f.naturality, ← e v]
    rw [satellite_constant hx (X.map (K.locGen v) (z v)) z]
    intro w
    exact (Space.mono_iff_injective f).mp hf _ ((e w).trans (e v).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
