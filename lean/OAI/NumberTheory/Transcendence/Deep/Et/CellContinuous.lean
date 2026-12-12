module

public import OAI.NumberTheory.Transcendence.Deep.Et.CellCont
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
import OAI.NumberTheory.Transcendence.Geo.Limit.Base
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Colimit

/-!
# Continuity for étale cell cohomology

Pass from site-theoretic continuity (a statement about a tower of
schemes) to continuity in a diagram and then with cells. The latter
allows an arbitrary cartesian arrow at each stage and at the tip;
we transport from a canonical model built from `cartAlong`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Spread Cell

universe v

namespace EtCellContinuous

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local irreducible] Cell.Along.pull Et.pull CxSh.sectionCx CxSh.god

variable {I : Type} [Preorder I]
    (S : Tower I) {T : Scheme.{0}} (u : ∀ i, S.obj i ⟶ T)
    (w : ∀ ⦃i j⦄ (e : i ≤ j), S.map e ≫ u i = u j)
    (A : Cell (SFT T))

abbrev D (i : I) : SFT T ⥤ SFT (S.obj i) :=
  SFT.baseChangeFunctor (u i)

abbrev cap (i : I) : SFT.CartNat (u i) (D S u i) (𝟭 _) :=
  SFT.cartNat (𝟭 _) (u i)

include w in
lemma nat : S.Natural (Tower.const I T) u :=
  fun _ _ e => (w e).trans (Category.comp_id _).symm


@[implicit_reducible] def base (Z : SFT T) : Tower I :=
  Tower.ofPullback (Tower.cartesian_const Z.π).natural (nat S u w)
    (fun i => ((cap S u i).app Z).pb)

lemma cart (Z : SFT T) : (base S u w Z).Cartesian S (fun i => ((D S u i).obj Z).π) :=
  (Tower.cartesian_const Z.π).ofPullback ..

instance [OrderTop I] [Stages I] [S.Good] (Z : SFT T) : (base S u w Z).Good :=
  (cart S u w Z).good_of_qcqs (fun _ => inferInstance) (fun _ => inferInstance)

variable {i j : I}

@[reassoc] lemma base_cap (Z : SFT T) (e : i ≤ j) :
    (base S u w Z).map e ≫ ((cap S u i).app Z).hom = ((cap S u j).app Z).hom :=
  (Tower.ofPullback_fst (Tower.cartesian_const Z.π).natural (nat S u w)
    (fun i => ((cap S u i).app Z).pb) e).trans (Category.comp_id _)

def trans (e : i ≤ j) : SFT.CartNat (S.map e) (D S u j) (D S u i) where
  app Z := ⟨_, cart S u w Z e⟩
  comm {Z Z'} g := by
    change _ ≫ (base S u w Z').map e = (base S u w Z).map e ≫ _
    apply ((cap S u i).app Z').pb.hom_ext
    · rw [Category.assoc, base_cap, Category.assoc, (cap S u i).naturality,
        base_cap_assoc, (cap S u j).naturality]
    · rw [Category.assoc, (cart S u w Z').w, Category.assoc, SFT.Hom.over_assoc,
        SFT.Hom.over, (cart S u w Z).w]

lemma trans_cap (e : i ≤ j) :
    ((trans S u w e).comp (cap S u i)).cast (w e) = cap S u j :=
  SFT.CartNat.ext (funext fun Z => SFT.Cart.ext (base_cap S u w Z e))

abbrev apex (i : I) : Along (A.map (D S u i)) A (u i) :=
  (A.cartAlong (cap S u i)).rcomp A.mapIdIso.hom

lemma apexCart (i : I) : (apex S u A i).IsCart :=
  (A.isCart_cartAlong _).rcomp A.mapIdIso.hom

lemma comp_apex (e : i ≤ j) :
    (A.cartAlong (trans S u w e)).comp' (apex S u A i) _ (w e) = apex S u A j := by
  rw [apex, apex, Along.comp'_rcomp, ← trans_cap S u w e,
    cartAlong_cast, cartAlong_comp]
  exact Along.base_injective (by simp)

variable {X : Cell (SFT (S.obj i))} {Y : Cell (SFT (S.obj j))}
  (M : Type v) [AddCommGroup M]

def compare (f : Along X A (u i)) :
    (A.map (D S u i)).Cet M ⟶ₖ X.Cet M :=
  ((apexCart S u A i).lift f _ (Category.id_comp _)).pullCet M

lemma compare_qiso {f : Along X A (u i)} (hf : f.IsCart) :
    (compare S u A M f).Qiso :=
  Cx.Hom.qiso_of_bijective _
    (((apexCart S u A i).isCart_lift hf _ (Category.id_comp _)).bijective_pullCet M)

lemma compare_comm {f : Along X A (u i)} (hf : f.IsCart)
    (g : Along Y A (u j)) (e : i ≤ j) :
    ((hf.lift g _ (w e)).pullCet M).comp (compare S u A M f) =
      (compare S u A M g).comp ((A.cartAlong (trans S u w e)).pullCet M) := by
  rw [compare, compare, ← Along.pullCet_comp' _ _ _ (Category.comp_id _),
    ← Along.pullCet_comp' _ _ _ (Category.id_comp _)]
  refine congrArg (Along.pullCet · M) ((apexCart S u A i).hom_ext ?_)
  rw [Along.comp'_base, Along.comp'_base, Category.assoc, Category.assoc,
    ← Along.comp'_base (A.cartAlong _) _ _ (w e), comp_apex]
  simp only [Along.IsCart.lift_base]

abbrev K (i : I) := Et.via (D S u i ⋙ SFT.forget _) M

abbrev step (e : i ≤ j) : Cx.NatX (K S u M i) (K S u M j) :=
  Et.viaPull M (trans S u w e).toNat

lemma step_r (i : I) : step S u w M (le_refl i) = .id _ := by
  refine Cx.NatX.ext fun z => ?_
  change Et.pull M ((base S u w z.unop).map _) = _
  rw [Tower.map_refl, Et.pull_id]
  rfl

lemma step_t {k : I} (e : i ≤ j) (e' : j ≤ k) :
    step S u w M (e.trans e') = (step S u w M e').comp (step S u w M e) := by
  refine Cx.NatX.ext fun z => ?_
  change Et.pull M ((base S u w z.unop).map _) = _
  rw [← Tower.map_comp _ e e', Et.pull_comp]
  rfl

variable [OrderTop I] [Stages I] [S.Good]
    [EtCoherence] [SiteTower.Continuity.{1,1,0,v,v}]

lemma aux₁ :
    Cx.IsHColim (I := Stage I)
      (fun i j e => A.cohNat (step S u w M (e : i.val ≤ j.val)))
      (fun _ => A.cohNat (step S u w M le_top)) :=
  A.isHColim_cohNat _ _ (fun _ => step_r ..) (fun e e' => step_t S u w M e e')
    (fun e => (step_t S u w M e le_top).symm)
    (fun a => Et.isHColim (base S u w (A.X a)) M)

lemma aux₂ :
    Cx.IsHColim (I := Stage I)
      (fun i j e => (A.cartAlong (trans S u w (e : i.val ≤ j.val))).pullCet M)
      (fun _ => (A.cartAlong (trans S u w le_top)).pullCet M) := by
  let a (i : I) : (A.map (D S u i)).Cet M ≅ A.coh (K S u M i) :=
    A.cohMapIso (D S u i) (Et.via (SFT.forget _) M)
  refine (Cx.IsHColim.transfer_iff (fun _ => (a _).hom) (a _).hom
    ?_ ?_ (fun _ => Cx.iso_qiso _) (Cx.iso_qiso _)).mpr (aux₁ S u w A M)
  · exact fun e => (Along.pullCet_cartAlong M A (trans S u w e)).symm
  · exact fun _ => (Along.pullCet_cartAlong M A (trans S u w le_top)).symm

public theorem assemblyStep : EtCellContinuous.{v} where
  continuity := by
    intro I _ _ _ S _ T u w A B b hb X f hf M _
    exact (Cx.IsHColim.transfer_iff (fun i : Stage I => compare S u _ M (f i)) (compare S u _ M b)
      (fun e => compare_comm S u w _ M (hf _) _ e)
      (fun i => compare_comm S u w _ M (hf i) _ le_top)
      (fun i => compare_qiso S u _ M (hf i)) (compare_qiso S u _ M hb)
      ).mp (aux₂ S u w _ M)

end EtCellContinuous
end OAI.NumberTheory.Transcendence
