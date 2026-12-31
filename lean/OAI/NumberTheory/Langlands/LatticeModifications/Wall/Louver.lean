module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh

/-!
# Basic-slot detection at finite level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space GD Rain Filter

variable {R : Roster} {S : Shape R} {B : Set R.I} {a : ℕ} {q : Eon}

namespace Eon.Valid

variable [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]
  (h : q.Valid (S.arrow B) a)

lemma sign_basic (h : q.Valid S a) (P : Prism R.k) (x : S.atlas ⊤ P.R) (z : h.sign P.R)
    (e : (S.forget le_top).app x = z.1.2) (i) :
    i ∈ rainBasic P x := by
  obtain ⟨C, _, φ, _, surj, b, _, hb⟩ := S.cover_lease h.fits h.sign_safe x z e
  obtain ⟨t,_⟩ := surj P.star
  obtain ⟨Q,g,_⟩ := Prism.of_prime t
  refine ⟨Q,φ ≫ g,?_⟩
  rw [Space.map_comp,←hb]
  exact Shape.Markable.map ⟨_,b.mark i⟩ g

lemma brooch_basic (P : Prism R.k) (x : S.atlas ⊤ P.R) (z : h.brooch.Z P.R)
    (e : (S.forget le_top).app x = h.brooch.f.app z) :
    B ⊆ rainBasic P x := by
  intro i hi
  exact h.sign_basic P ((S.aim B _).app x) z.1.1
    ((congrArg (S.aim B _).app e).trans z.2.symm) ⟨i,hi⟩

lemma basic_iff (hf : h.brooch.Firm B) (P : Prism R.k) (x : S.atlas ⊤ P.R) :
    point ((S.forget le_top).app x) P.star ∈ Set.range (ptMap h.brooch.f) ↔
      B ⊆ rainBasic P x := by
  constructor
  · rintro ⟨t,et⟩
    obtain ⟨Q,z,rfl⟩ := Prism.of_point t
    rw [ptMap_point] at et
    obtain ⟨T,φ,g,e⟩ := P.common Q _ _ et.symm
    rw [←rainBasic_map P T φ]
    exact h.brooch_basic T _ (h.brooch.Z.map g z) ((S.forget le_top).naturality _ _ |>.trans
      (e.trans (h.brooch.f.naturality ..).symm))
  · intro d
    obtain ⟨Q,φ,z,e⟩ := hf.cover P x d
    refine ⟨point z Q.star, ?_⟩
    rw [ptMap_point,←e,Hom.naturality,point_map,P.star_eq (primeMap φ Q.star)]

end Eon.Valid

variable [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]

lemma Rainbows.detect (b : Rainbows S) (B : Set R.I) :
    ∀ᶠ l : ℕ in atTop, ∃ s : Set (S.atlas l).Pt, IsClosed s ∧ (S.gd l).Stable s ∧
      ∀ (P : Prism R.k) (x : S.atlas ⊤ P.R),
        point ((S.forget le_top).app x) P.star ∈ s ↔ B ⊆ rainBasic P x := by
  obtain ⟨a,hf⟩ := (b.firm B).exists
  obtain ⟨q,h⟩ := (Eon.high_valid (S.arrow B) a).exists
  filter_upwards [eventually_ge_atTop h.brooch.l] with l hl
  have e := ENat.natCast_le_natCast.mpr hl
  have uc := (hf q h).branch.finiteMap.universallyClosed
  refine ⟨ptMap (S.forget e) ⁻¹' _, uc.isClosedMap.isClosed_range.preimage (continuous_ptMap _),
    h.brooch.act.cart.range.preimage (S.equivariant_forget e).map, fun P x => ?_⟩
  rw [Set.mem_preimage, ptMap_point, S.forget_forget]
  exact h.basic_iff (hf q h) P x

structure Louver (S : Shape R) (B : Set R.I) (l : ℕ) where
  clear : Set (S.atlas l).Pt
  op : IsOpen clear
  stable : (S.gd l).Stable clear
  view (P : Prism R.k) (x : S.atlas ⊤ P.R) :
    point ((S.forget le_top).app x) P.star ∈ clear ↔ rainBasic P x ⊆ B

lemma Rainbows.louver (b : Rainbows S) (B : Set R.I) :
    ∀ᶠ l : ℕ in atTop, Nonempty (Louver S B l) := by
  filter_upwards [eventually_all.mpr fun i : ↥(Bᶜ) => b.detect {i.1}] with l hl
  choose s hc hs d using hl
  refine ⟨⟨⋂ i, (s i)ᶜ,isOpen_iInter_of_finite fun i => (hc i).isOpen_compl,
    Stable.iInter fun i => (hs i).compl, fun P x => ?_⟩⟩
  simp only [Set.mem_iInter,Set.mem_compl_iff,d,Set.singleton_subset_iff]
  exact ⟨fun f i hi => by_contra fun h => f ⟨i,h⟩ hi, fun f i hi => i.2 (f hi)⟩

open Ordnance

structure Clasp.OnKey (c : Clasp S) {A : Ordnance S} (X : A.Rig)
    (e : (X.O.level : ℕ∞) ≤ c.l) (B : Set R.I) : Prop where
  taut : c.Taut X.screen e
  op (δ) : IsOpen (c.key X e B δ)
  stable (δ) : (c.hearth X e).gd.Stable (c.key X e B δ)

namespace Eon.Valid

variable {A : Ordnance S} {X : A.Rig}
  (h : q.Valid (S.arrow B) a) (m : Louver S B q.l)

include m
lemma onKey {e : (X.O.level : ℕ∞) ≤ q.l}
    (t : h.brooch.Taut X.screen e) : h.brooch.OnKey X e B := by
  let c := h.brooch
  let v : c.markedSpace X.screen e ⟶ S.atlas q.l := pb.snd .. ≫ c.f
  have calcSet (δ) : c.key X e B δ =
      c.home X e δ ∩ ptMap (c.wall X e ≫ v) ⁻¹' m.clear := by
    ext p
    simp only [Clasp.key, Clasp.home, Set.mem_inter_iff, Set.mem_preimage, ptMap_comp]
    generalize ptMap (c.wall X e) p = z
    constructor
    · rintro ⟨P,y,i,d,s,rfl,b⟩
      refine ⟨⟨_,_,_,_,s,rfl⟩,?_⟩
      rw [ptMap_point, show v.app y = _ from s.low.symm]
      exact (m.view ..).2 b.subset
    · rintro ⟨⟨P,y,i,d,s,rfl⟩,hp⟩
      rw [ptMap_point, show v.app y = _ from s.low.symm] at hp
      exact ⟨_,_,_,_,s,rfl,Set.Subset.antisymm ((m.view ..).1 hp)
        (h.brooch_basic _ _ _ s.low)⟩
  refine ⟨t,fun δ => ?_,fun δ => ?_⟩
  · rw [calcSet]
    exact (t.isOpen_home δ).inter (m.op.preimage (continuous_ptMap _))
  · rw [calcSet]
    exact (t.stable_home δ).inter (m.stable.preimage
      ((c.hearth X e).equivariant.trans c.stage.equivariant).map)

end Eon.Valid

variable {A : Ordnance S} (X : A.Rig)

structure Clasp.Tempered (c : Clasp S) (X : A.Rig) (e : (X.O.level : ℕ∞) ≤ c.l) (B : Set R.I)
    : Prop extends c.OnKey X e B where
  firm : c.Firm B
  chart : Charted c.Z
  charted : Charted (c.hearth X e).space
  fresh : (c.hearth X e).gd.Fresh
  piece : B = Set.univ → c.Singleton X.screen e

def Ordnance.Rig.Temperate : Prop :=
  ∀ B : Set R.I, ∀ᶠ a in atTop, ∀ᶠ q in Eon.high,
    ∃ (h : q.Valid (S.arrow B) a) (e : (X.O.level : ℕ∞) ≤ q.l), h.brooch.Tempered X e B

lemma Rainbows.temperate [ChartDimAPI R.k] [CourtyardAPI R.k]
    (b : Rainbows S)
    (chart : ∀ {B a} {q : Eon} (h : q.Valid (S.arrow B) a), Charted h.sign)
    (g : A.Armed) : X.Temperate := by
  intro B
  filter_upwards [b.firm B] with a hf
  obtain ⟨l,hl⟩ := eventually_atTop.mp (b.louver B)
  filter_upwards [Eon.high_valid (S.arrow B) a,Eon.high_large X.O.level,Eon.high_large l,
    b.full (O := X.screen) X.nice.layer a] with q h high m piece
  let e := ENat.natCast_le_natCast.mpr high.2.2
  have k := h.onKey (hl _ m.2.2).some (X := X) (b.taut X.nice.layer h e)
  have c : Charted h.brooch.Z := (chart h).pb (S.atlas_pqp _).charted
    ((S.arrow B).atlas_pqp _).charted _ _
  refine ⟨h,e,k,hf q h,c, (g.policy.day X).chart.pb c (S.atlas_pqp _).charted _ _, ?_, ?_⟩
  · exact (h.brooch.hearth X e).act.fresh
  · rintro rfl
    exact piece h e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
