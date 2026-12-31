module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.TwoFlags

/-!
# Conclusion of the trait bridge
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed ThinPatch

variable {b : TraitPoint S} {Y : Relative O b.backdrop} {Z : Landing Y}
variable {M : Model O T} (w : Wharf Y M)

variable [IsPerfect R.p R.line] [ChartDimAPI R.k] [ChartedNormalizationAPI R.k]
    [LandAPI S] [ClimateAPI S]

lemma comparing (hb : b.Admissible) (p : Y.Projective) (z : w.landing.Good)
    (inps : Charted S.inputs) (v : M.Valid) (l : M.Loose N)
    {e} (h : Matches b.backdrop T N e) :
    ∃ c : Comparison Y M, c.Good N := by
  have s := w.thin hb p v inps
  have g := v.crisp.grip
  let c := w.comparison hb h g s l.flex
  have vert : Function.Bijective (VDiv.barePull (u := M.farm.param.bare) c.away) :=
    z.vertical hb rfl c.away
  refine ⟨c, fun u _ i => w.motion i g s u, fun f a _ _ => z.desc hb f a,vert,?_⟩
  intro n
  have good : Y.param.Good := by
    refine ⟨⟨n.reduced,?_⟩,s.reduced,s.dense⟩
    change Dense (locus ((dial R).over Y.t))
    rw [show Y.t = w.leg ≫ M.flexBase from w.landing.sq.w]
    change Dense (locus (w.landing.param.over w.leg))
    rw [locus_over,w.landing.preimage_locus]
    exact p.dense
  have supports : Broaden.Supports M :=
    ⟨v,v.charted,z.normal hb p n,z.dense_nz⟩
  obtain ⟨_,⟨u⟩⟩ := l
  exact Broaden.compare u c h (w.motion h g s u.toFlex)
    (VDiv.bare_injective good) vert supports

theorem algebraizes [AmpleAPI] [AmpleDescent] [EmbeddingAPI] [ExtensionAPI]
    (api : HasSchemeRed R.k) (aff : IsAffine S.inputs) (inps : Charted S.inputs)
    (hb : b.Admissible) (o : O.Valid) (p : Y.Projective) :
    Algebraizes Y := by
  obtain ⟨Z,z⟩ := Landing.exists_good api hb o p
  obtain ⟨d,hd⟩ := Sail.launch api aff hb z
  use d
  rintro T N deep ⟨e,h⟩
  obtain ⟨M,w,y,cyl,v,l⟩ := z.enact (hd T N deep ⟨e,h⟩)
  obtain ⟨c,hc⟩ := comparing w hb p y inps v l h
  exact ⟨M,c,cyl,l,hc,y.normal hb p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
