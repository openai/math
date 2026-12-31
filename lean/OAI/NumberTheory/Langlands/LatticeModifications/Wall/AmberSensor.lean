module

public import OAI.NumberTheory.Langlands.AG.Wrap
public import OAI.NumberTheory.Langlands.LatticeModifications.Join
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Keyed.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Win
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.District
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Tin
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Honors
import OAI.NumberTheory.Langlands.AG.ColoringTint
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil

/-!
# White badge selection

Some ingredients for choosing activations of palette cells
by plaques.

* White badge sector and naming relate the selections to
  winning plaques (`win_iff`).
* `provide`: On a white locus, if a palette map senses
  all names on a fundamental domain, it induces a map to
  the age-piece.
* The `Dab` API allows even large plaques, and implements
  refinement along ages.
* Single-coefficient, single-depth realization on
  arbitrary small plaques via a radius-zero offer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R}

namespace Badge.White

variable {b : Badge S R.home}

lemma tgt (hw : b.White) (i : R.I) :
    (b.pole.1 i).1.tgt = latSpace.std _ _ _ _ := by
  apply Within.zero.mp
  -- as for the general bound, cf Visibility.poleBound_iff
  rw [b.pole_land,Shape.Mark.land_tgt,← Lats.pt_std,ghostGauge.rat,MonoidHom.comp_apply,
    latSpace.ghost_pt,Lats.within_pt,Lats.within_ghost_iff]
  exact Gauge.bounded_zero_iff.mpr (hw i)

lemma pitch (hw : b.White) (i : R.I) : b.sector i ⊥ = 0 := by
  have h := R.indexLat_band (Within.zero.mpr (hw.tgt i))
  rw [sector,R.indexEnd_point]
  simpa [Ground.band_zero] using h

lemma name [S.RoadAPI] (hw : b.White)
    {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I) :
    ∃ z, h.Named i b z := by
  rw [h.named_exists_iff,marked.piece_mem,hw.tgt]

end Badge.White

namespace Key

open Plaques palette

variable {A : Ordnance S} {q : Eon} {h : q.Valid S 0}
    {i : R.I} {U : Set A.D.Stone}

/-- Recognition criterion for a piece-valued key.
Only its behavior on white badges over the FD matters. -/
lemma provide [WrapAPI R.k] [ReelBase R]
    (full : flood R.JBox U = Set.univ)
    (X : A.Rig)
    (p : X.O.sp ⟶ (h.reed i Unit).Y)
    (hits : ∀ (b : Badge S R.home) d, d ∈ U → b.White →
      ∃ z, h.Named i b z ∧ Picked (p.app (X.r.pick b.inspector d)) z ())
    (Y : Space R.k) (red : Reduced Y)
    (dense : DenseRange (fun x : Y R.home => point x ⊥))
    (f : Y ⟶ X.O.sp)
    (white : ∀ y : Y R.home, ∃ b : Badge S R.home, b.White ∧
      b.low X.O.level = X.O.spBase.app (f.app y)) :
    ∃ g : Y ⟶ h.piece i,
      ∀ (y : Y R.home) (b : Badge S R.home) d, d ∈ U → b.White →
        f.app y = X.r.pick b.inspector d → h.Named i b (g.app y) := by
  obtain ⟨w⟩ := WrapAPI.wrap (h.branch i)
  have lift (y : Y R.home) : ∃ z, Picked ((f ≫ p).app y) z () := by
    obtain ⟨b,hw,hb⟩ := white y
    obtain ⟨d,hd⟩ := X.r.surj b.inspector _ hb.symm
    obtain ⟨j,hj,hu⟩ : d ∈ flood R.JBox U := by simp [full]
    obtain ⟨z,-,pick⟩ := hits (j⁻¹ • b) _ hu ((hw.shift_iff _).mpr (Subgroup.inv_mem _ hj))
    rw [Badge.smul_inspector,X.r.shift, ← mul_smul, ← MulOpposite.op_mul,
      mul_inv_cancel,MulOpposite.op_one,one_smul,hd] at pick
    exact ⟨z,pick⟩
  have support : Dense (ptMap (f ≫ p) ⁻¹' Set.range (ptMap w.mark)) :=
    dense.mono (by
      rintro _ ⟨y,rfl⟩
      obtain ⟨z,hz⟩ := lift y
      exact ⟨point z ⊥,by rw [ptMap_point,ptMap_point,hz.ext (w.picked z)]⟩)
  obtain ⟨g,e⟩ := w.classifier.closedImm.exists_lift_of_dense red _ support
  refine ⟨g,fun y b d hu hw eq => ?_⟩
  obtain ⟨z,hz,hp⟩ := hits b d hu hw
  rw [← eq, ← comp_app, ← e] at hp
  have en := (hp.unique (Field.toIsField _) (w.picked (g.app y))).1
  exact en ▸ hz

end Key

namespace Eon.Valid

variable {a : ℕ} {q : Eon} (h : q.Valid S a) (i : R.I)

def tip (p : h.piece i R.home) :=
  ((h.stamp i).app p).val.tgt

def crestTip (z : R.Seal a) :=
  (z.mark.app (A:=R.home) ()).val.tgt

lemma crestTip_within (z : R.Seal a) :
    Within a (crestTip z) (latSpace.std _ _ _ _) :=
  (z.peg.app ()).property

private lemma test {x y : pt R.k ⟶ marked R.p R.k R.σ ([] : List (Step R.n R.E))}
    (eq : (x.app (A:=R.home) ()).val.tgt = (y.app ()).val.tgt) : x = y := by
  have e : x.app (A:=R.home) () = y.app () := by
    rw [(x.app (A:=R.home) ()).val.tgt_nil,(y.app (A:=R.home) ()).val.tgt_nil] at eq
    exact Subtype.ext ((x.app ()).val.eq_nil.trans
      ((congrArg _ eq).trans (y.app ()).val.eq_nil.symm))
  refine hom_ext fun A _ => ?_
  exact (x.naturality (fromBase A) ()).trans
    ((congrArg _ e).trans (y.naturality (fromBase A) ()).symm)

lemma crestTip_eq (z : R.Seal a) (j : R.J) :
    crestTip z = (latSpace.translate j).app (latSpace.std _ _ _ _) ↔ z.Seal j := by
  refine ⟨fun h => test h,fun h => ?_⟩
  unfold Postmark.Seal at h
  rw [crestTip,h]
  rfl

variable {b : Badge S R.home}

private lemma whiteTip (w : b.White) (j : R.JAll) :
    ((j • b).pole.1 i).1.tgt =
      (latSpace.translate (j i)).app (latSpace.std _ _ _ _) := by
  rw [← w.tgt i, b.pole_smul]
  rfl

lemma Named.tip {h : q.Valid S a} {i : R.I} (w : b.White)
    {j : R.JAll} {p} (r : h.Named i (j • b) p) (z : R.Seal a) :
    h.tip i p = crestTip z ↔ z.Seal (j i) := by
  rw [← crestTip_eq,← whiteTip i w j,r.pole]
  exact eq_comm

lemma name_of_seal [S.RoadAPI] (w : b.White) {z : R.Seal a} {j : R.JAll}
    (s : z.Seal (j i)) :
    ∃ p, h.Named i (j • b) p := by
  rw [h.named_exists_iff,marked.piece_mem,whiteTip i w,← (crestTip_eq z _).mpr s]
  exact crestTip_within z

lemma Named.cellar {h : q.Valid S a} {i : R.I} (w : b.White)
    {j : R.JAll} {p} (r : h.Named i (j • b) p) (δ) :
    point p ⊥ ∈ h.cellar i δ ↔ R.pitch (j i) = δ := by
  rw [Valid.cellar,Set.mem_ofPred,r.sector,Badge.sector_smul,w.pitch,zero_add]

open MulOpposite

lemma win_iff [Subsingleton R.I] [S.RoadAPI]
    (w : b.White) {D : Setting R} (δ) (c : Set D.D) (d : D.Stone)
    (P : h.piece i R.home → Prop)
    (picked : ∀ p, P p ↔ point p ⊥ ∈ h.cellar i δ ∧
      ∃ j : R.JAll, h.Named i (j • b) p ∧ op j⁻¹ • d ∈ D.plaques.extend c)
    (z : R.Seal a) :
    d ∈ D.win δ c z ↔ ∃ p, P p ∧ h.tip i p = crestTip z := by
  constructor
  · rintro ⟨j,rfl,s,t⟩
    obtain ⟨p,r⟩ := h.name_of_seal i w (j:=R.wtDiag j) s
    exact ⟨p,(picked _).mpr ⟨(r.cellar w _).mpr rfl,_,r,t⟩,(r.tip w _).mpr s⟩
  · rintro ⟨p,hp,tip⟩
    obtain ⟨sector,j,r,t⟩ := (picked _).mp hp
    obtain ⟨j,rfl⟩ := R.wtDiag_surjective i j
    exact ⟨j,(r.cellar w _).mp sector,(r.tip w _).mp tip,t⟩

end Eon.Valid

lemma Roster.framed_keystone (R : Roster) {a t} (large : 2 * a < t) :
    R.Framed a (R.keystone t) (R.border a) where
  patrol h k e := by
    rw [map_mul,map_inv]
    exact R.div_border a (fun _ => h) (fun _ => k) (fun _ => e)
  small {j} h k hk := by
    refine R.mem_JBox.mpr fun i => ?_
    change j⁻¹ * k i * j ∈ _
    rw [J.mem_unit,map_mul,map_mul,map_inv]
    exact ((J.mem_congruence.mp ((R.mem_keystone _).mp hk i)).2.conj h).bounded (by omega)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
## Plaque creators via radius-zero offers
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Plaques

variable {R : Roster}

namespace Setting

open Topology.Langlands

variable {D : Setting R}

/-- Auxiliary plaques with 'small' replaced by 'large'. Used for purely
set-theoretic choices of palette activations, not to change any trace laws. -/
def largePlaques (D : Setting R) : Plaques R.JAll D.D := { D.plaques with
  small := D.plaques.large
  ring := D.plaques.alg.isSetRing
  sub := Set.Subset.refl _
  mono := fun h _ _ => h
  trans_small := D.plaques.trans
}

lemma Coin.large {U} (h : D.Coin U) :
    D.largePlaques.Coin R.JBox R.JBox (D.plaques.diagram ⁻¹' U) := by
  refine ⟨D.plaques.diagram_preimage_mem h.clopen,?_,?_⟩
  · intro j hj
    ext x
    simp only [Set.mem_preimage, diagram_smul]
    exact h.fixed.memFD hj _
  · intro j hj; exact (hj.2 hj.1).elim

lemma Coin.win_large [Subsingleton R.I] [R.Valid] [PostmarkAPI R.p R.k R.n R.E]
    {U} (h : D.Coin U) (i : R.I) (z : R.Seal 0)
    (portrait : D.Portrait)
    {V} (co : IsCO V) (le : V ≤ R.JBox) :
    ∃ c, D.largePlaques.Coin V R.JBox c ∧ D.win 0 c z = U := by
  obtain ⟨c,hc,e⟩ := h.large.exists_child (P:=D.largePlaques) R.JBox_co le
    (portrait V co _ R.JBox_co.isCompact (fun j hj i => R.pitch_unit _ (R.mem_JBox.mp hj i)))
  exact ⟨c,hc, by rw [win_zero i,e,D.plaques.extend_preimage_diagram h.clopen]⟩

lemma Coin.small {U} (h : D.Coin U)
    (hs : D.plaques.diagram ⁻¹' U ∈ D.plaques.small) :
    D.plaques.Coin R.JBox R.JBox (D.plaques.diagram ⁻¹' U) :=
  ⟨hs,h.large.fixed,h.large.indep⟩

end Setting

open AG AG.Space Ordnance

variable {S : Shape R} {σ : Type} [Finite σ]
    [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R] [MarkProper R.p R.k R.n R.E]

namespace Brocade

/-- Radius-zero single-sector song for one creator component at one depth. -/
structure Solo (m : Brocade S) (A : Ordnance S) (d : Dial S σ)
    (c : m.Seal A.D) (n : ℕ+)
    (p : Regalia S.Panel) (u : S.Panel → σ → ℝ)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (z : Corr R.p R.k [] (S.profile i).word) (w : A.Offer σ) : Prop where
  honors : WTProgram.Honors A d i j e
    (bounded.act z (Postmark.std R.p R.k R.n R.σ 0).atom) w
  sectors : w.sectors ⊆ {0}
  level : w.U ≤ R.JBox
  patrol : w.O = R.JBox
  sing {b} : A.D.plaques.Coin w.U w.O b →
    m.Song c n u
      (A.D.win 0 b (Postmark.std R.p R.k R.n R.σ 0))
      p True 1 (Ordnance.raw (A:=A) (d:=d) (w.leaf 0 b).price)

variable {m : Brocade S} {A : Ordnance S} {d : Dial S σ}
    {c : m.Seal A.D} {n : ℕ+}
    {p : Regalia S.Panel} {u : S.Panel → σ → ℝ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {z : Corr R.p R.k [] (S.profile i).word} {w : A.Offer σ}

lemma Solo.issue [Subsingleton R.I] [R.Valid] [PostmarkAPI R.p R.k R.n R.E]
    [ProperCancel (Space R.k)]
    (h : m.Solo A d c n p u i j e z w)
    {U} (coin : A.D.Coin U) (hs : A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small) :
    m.Song c n u U p True 1 (Ordnance.raw fun μ =>
      WTProgram.run A d i j e μ
        (MarkCH.act A.D.wtRep z
          (MarkCH.std A.D.wtRep (A.D.plaques.chip hs)))) := by
  have color := h.honors.1.coloring
  rw [h.patrol] at color
  obtain ⟨b,hb,flood⟩ := (coin.small hs).exists_child R.JBox_co h.level color
  have wb : A.D.plaques.Coin w.U w.O b := by rw [h.patrol]; exact hb
  have s := h.sing wb
  rw [Setting.win_zero i,flood,A.D.plaques.extend_preimage_diagram coin.clopen] at s
  refine s.raw ?_
  intro μ t
  change (w.leaf 0 b).price μ = _
  have bill : w.pay μ b = _ :=
    (h.honors.1.sum_eq t wb h.sectors).trans (Finset.sum_singleton _ _)
  let x := bounded.act z (Postmark.std R.p R.k R.n R.σ 0).atom
  have inj y : MarkCH.inject A.D.wtRep x y =
      MarkCH.act A.D.wtRep z (MarkCH.std A.D.wtRep y) := by
    rw [← MarkCH.inject_atom_std (a:=0),MarkCH.act_inject]
  have fixed k (hk : k ∈ R.JBox) y :
      MarkCH.inject A.D.wtRep x (A.D.plaques.rep k y) =
        MarkCH.inject A.D.wtRep x y := by
    refine (inj (A.D.plaques.rep k y)).trans (Eq.trans ?_ (inj y).symm)
    have el : R.wtDiag (k i) = k := funext (fun _ => congrArg k (Subsingleton.elim ..))
    rewrite [← el]
    exact congrArg (MarkCH.act A.D.wtRep z)
      (MarkCH.std_invariant A.D.wtRep (R.mem_JBox.mp hk i) y)
  have eq := h.honors.fixed t R.JBox_co h.level fixed wb hb
  have ce : A.D.plaques.chip (flood_small R.JBox_co.isCompact hb.small) = A.D.plaques.chip hs := by
    congr 1
  unfold x at inj
  simpa only [bill, ce, inj,
    MeasureTheory.measureReal_def,R.haar_JBox,ENNReal.toReal_one,
    Complex.ofReal_one,one_mul] using eq.symm

end Brocade

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting

open Plaques

variable {R : Roster}
variable {D : Setting R} {a t s u : ℕ} {b c d : Set D.D}

/-- Dye input allowed on large activations. -/
abbrev Dab (D : Setting R) (a t : ℕ) :=
  D.largePlaques.Coin (R.keystone t) (R.border a)

lemma dab (coin : D.plaques.Coin (R.keystone t) (R.border a) b) : D.Dab a t b :=
  ⟨D.plaques.sub coin.small,coin.fixed,coin.indep⟩

lemma Dab.clear (h : D.Dab a t b) (δ) :
    (Dye.one δ b).Clear (R.keystone t) (R.border a) :=
  ⟨fun ne => (ne (Subsingleton.elim ..)).elim,fun _ => h.small,fun _ => h.fixed,
    by simpa [Dye.one,Set.iUnion_const] using h.indep⟩

lemma device_anti (le : t ≤ s) : R.keystone s ≤ R.keystone t :=
  fun _ hj i hi => J.congruence_anti le (hj i hi)

lemma device_box : R.keystone t ≤ R.JBox :=
  fun _ hj i hi => J.congruence_le_unit (hj i hi)

/-- Child dab of a parent set, at two specified levels. -/
structure Drop (D : Setting R) (a t : ℕ) (b : Set D.D) (s : ℕ) (c : Set D.D) : Prop where
  le : t ≤ s
  child : D.Dab a s c
  eq : flood (R.keystone t) c = b

lemma Drop.small (h : D.Drop a t b s c) (hs : b ∈ D.plaques.small) :
    D.plaques.Coin (R.keystone s) (R.border a) c :=
  ⟨D.plaques.mono h.child.small hs (h.eq ▸ subset_flood _ _),h.child.fixed,h.child.indep⟩

lemma Drop.reads (h : D.Drop a t b s c) (δ) :
    (Dye.one δ c).Reads 1 0 some (Dye.one δ b) (R.keystone t) := by
  constructor
  · simp [Dye.one]
  · rintro ⟨⟩
    simpa [Dye.one,Set.iUnion_const] using h.eq.symm

lemma Dab.drop [R.Valid] (h : D.Dab a t b) (p : D.Portrait) (le : t ≤ s) :
    ∃ c, D.Drop a t b s c := by
  obtain ⟨c,hc,e⟩ := h.exists_child (P:=D.largePlaques) (R.isCO_keystone _) (device_anti le)
    (p _ (R.isCO_keystone _) _ (R.isCO_keystone _).isCompact
      (fun _ hj i => (R.keystone_border a _ hj i).2))
  exact ⟨c,le,hc,e⟩

lemma Drop.trans (h : D.Drop a t b s c) (k : D.Drop a s c u d) :
    D.Drop a t b u d := by
  refine ⟨h.le.trans k.le,k.child,?_⟩
  rw [← h.eq,← k.eq]
  ext x
  constructor
  · rintro ⟨j,hj,r⟩
    exact ⟨j,hj,subset_flood _ _ r⟩
  · rintro ⟨j,hj,l,hl,r⟩
    exact ⟨j*l,Subgroup.mul_mem _ hj (device_anti h.le hl),by rwa [MulOpposite.op_mul,mul_smul]⟩

variable [R.Valid] [Subsingleton R.I] [PostmarkAPI R.p R.k R.n R.E]

lemma Drop.territory_eq (h : D.Drop a t b s c) (i : R.I) (frame : 2 * a < t) (δ)
    (z : Option (R.Seal a)) :
    D.territory δ c z = D.territory δ b z := by
  rw [← h.eq,territory_flood i (R.framed_keystone frame) (R.isCO_keystone t).isCompact]

lemma Coin.dab {U} (h : D.Coin U) (p : D.Portrait) (i : R.I) (t) (z : R.Seal 0) :
    ∃ b, D.Dab 0 t b ∧ D.win 0 b z = U := by
  obtain ⟨b,hb,e⟩ := h.win_large i z p (R.isCO_keystone t) device_box
  exact ⟨b,by rwa [Dab,R.border_zero],e⟩

omit [R.Valid] [Subsingleton R.I] [PostmarkAPI R.p R.k R.n R.E] in
lemma dab_fd {U : Set D.Stone}
    (clopen : IsClopen U) (fixed : Fixed (R.keystone t) U)
    (indep : Independent ((R.JBox : Set R.JAll) \ R.keystone t) U) :
    ∃ b, D.Dab 0 t b ∧ D.plaques.extend b = U := by
  refine ⟨D.plaques.diagram ⁻¹' U,?_,D.plaques.extend_preimage_diagram clopen⟩
  rw [Dab,R.border_zero]
  refine ⟨D.plaques.diagram_preimage_mem clopen,?_,?_⟩
  · intro j hj
    ext x
    simp only [Set.mem_preimage, diagram_smul]
    exact fixed.memFD hj _
  · intro j hj
    refine Set.disjoint_left.mpr fun x hx hx' =>
      Set.disjoint_left.mp (indep j hj) hx ?_
    rwa [Set.mem_preimage,← diagram_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
