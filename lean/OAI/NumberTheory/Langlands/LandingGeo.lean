module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.PolarizeTrait
public import OAI.NumberTheory.Langlands.AG.Probing.FiniteSense
public import OAI.NumberTheory.Langlands.AG.ThinPatch.PatchMap
public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Landing modifications
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

lemma ThinPatch.Setup.desc {l : ℕ} [Fact l.Prime] [ZeroCast k l] [PerfectRing k l]
    {t : ThinPatch.Param X} {f : U ⟶ X} [FpqcSheaf Y] [FpqcSheaf Z]
    (h : ThinPatch.Setup l t f) (x : PlotPerfect l X)
    {p : Y ⟶ Z} (s : Separated p) (g : X ⟶ Z)
    (a : U ⟶ Y) (ha : a ≫ p = f ≫ g)
    (one : ∀ ⦃A⦄ (z : X A), IsUnit (t.val z) → ∃! y, p.app y = g.app z) :
    ∃ d, d ≫ p = g ∧ f ≫ d = a :=
  ThinPatch.desc h.both h.thin (h.pair (h.dom x)).reduced s g a ha one

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space ThinPatch

variable {R : Roster} {S : Shape R} {O : Layer S} {b : TraitPoint S}
    {Y : Relative O b.backdrop}

variable [ChartDimAPI R.k]

lemma plot {X : Space R.k} (hx : Charted X) : PlotPerfect R.p X := by
  obtain ⟨U,i,hi,h⟩ := hx.atlas
  have := hi.domain.qcSepScheme
  exact ⟨hx.isPerfect _,PUnit,fun _ => U,fun _ => i,
    fun _ => inferInstance,fun _ => hi.domain.charted.isPerfect _,
    fun _ => hi.etale.representable,
    FpqcJoint.of_flat_lfp (fun _ => hi.etale.smooth.flat)
      (fun _ => hi.etale.smooth.locallyFinitePresentation) (fun p => ⟨.unit,h p⟩)⟩

namespace Landing

structure Good (Z : Landing Y) : Prop where
  layer : O.Valid
  charted : Charted Z.space
  projective : ThinPatch.Projective R.p ((dial R).over O.t) Z.map
  dense : Dense (ptMap Z.map ⁻¹' O.generic)

variable [IsPerfect R.p R.line]

lemma exists_good [AmpleAPI] [AmpleDescent] [EmbeddingAPI] [ExtensionAPI]
    (api : HasSchemeRed R.k) (hb : b.Admissible) (o : O.Valid) (h : Y.Projective) :
    ∃ Z : Landing Y, Z.Good := by
  have := o.charted.fpqcSheaf
  obtain ⟨U,q,i,m,s⟩ := ThinPatch.Projective.descend api (plot o.charted)
    (hb.setup.base (pb.isPullback ..).flip) (h.polarize hb o)
  let Z : Landing Y := ⟨U,q,i,s⟩
  refine ⟨Z,o,?_,m,Z.dense hb h⟩
  have := m.perfect
  obtain ⟨_,a⟩ := m.polarized
  exact Probing.charted R.p q o.charted _ a m.uc Z.trap h.special (fun _ => Z.catcher hb m.iso)

variable {Z : Landing Y}

theorem Good.normal [ChartedNormalizationAPI R.k] [LandAPI S]
    (z : Z.Good) (hb : b.Admissible) (h : Y.Projective) (n : NormalP Y.space) :
    NormalP Z.space := by
  have op : IsOpen (locus Z.param) :=
    (Z.param.sec.isClosed_zeroSet (QC.unit_isLine _).isBundle).isOpen_compl
  have nn : NormalP (left Z.param).space := by
    change NormalP (left (((dial R).over O.t).over Z.map)).space
    have := z.projective.iso.left
    exact NormalP.of_iso (asIso (leftMap ((dial R).over O.t) Z.map))
      (z.layer.habit.normal.openImm (left_open _))
  obtain ⟨X,f,w,-,hf⟩ := z.charted.normalization
  have i := hf.isoAbove op nn
  obtain ⟨g,hg⟩ := (hf.exists_lift op nn n (g := Z.leg) (by
    rw [Z.preimage_locus]; exact h.dense)).exists
  have := w.fpqcSheaf
  have := z.charted.fpqcSheaf
  have s := hf.integral.affine.separated
  obtain ⟨d,hd,-⟩ := (Z.setup hb).desc (plot z.charted) s (𝟙 _) g
    (by simpa) (fun _ x hx => i x ((in_locus _ _).mpr hx))
  have den := z.dense
  rw [← Z.locus_eq] at den
  have : IsIso f := ⟨d,i.lift_unique s hf.normal.reduced (hf.birational.preimage den)
    (by rw [Category.assoc,hd,Category.comp_id]) (Category.id_comp _),hd⟩
  exact hf.normal.of_iso (asIso f).symm

theorem Good.desc (z : Z.Good) (hb : b.Admissible)
    {P : Layer S} (f : O.Map P) (e : f.e = 1) {U} {M : Model P U}
    (m : M.Valid) (g : Y.space ⟶ M.space) (hg : g ≫ M.map = Y.over ≫ f.map) :
    ∃ w, Z.leg ≫ w = g ∧ w ≫ M.map = Z.map ≫ f.map := by
  have := m.layer.charted.fpqcSheaf
  have := m.charted.fpqcSheaf
  suffices ∃ w, w ≫ M.map = Z.map ≫ f.map ∧ Z.leg ≫ w = g from
    this.imp (fun _ => And.symm)
  refine (Z.setup hb).desc (plot z.charted) m.proper.separated _
    g (by rw [hg,Z.cart.w_assoc]; rfl) ?_
  intro A x hx
  apply m.iso
  intro p
  rw [Layer.generic,generic_dial,Set.mem_preimage,ptMap_point]
  refine (in_locus _ _).mpr ?_ p
  change IsUnit ((dial R).val (P.t.app (f.map.app _)))
  erw [f.t,e,Ground.ram_one]
  exact hx

theorem Good.vertical (z : Z.Good) (hb : b.Admissible)
    {t : Param Y.space} (ht : t = Y.param.bare) (a : t.Away Z.param Z.leg) :
    Function.Bijective (VDiv.barePull a) := by
  have eq : t = Z.param.over Z.leg := by
    suffices ext : ∀ p q : Param Y.space, (@Parameter.val _ _ _ _ p) =
        (@Parameter.val _ _ _ _ q) → p = q by
      rw [ht]
      exact ext _ _ (by funext A x; exact (Z.at_leg x).symm)
    rintro ⟨⟩ ⟨⟩ rfl; rfl
  clear ht
  subst t
  exact (Z.setup hb).vertical ((Z.setup hb).dom (plot z.charted))

end Landing
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
