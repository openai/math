module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shrine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Siren
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Iris
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Years
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReedFloor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LamplightAperture
import OAI.LinearAlgebra.Langlands.PointedCone.ConeOpen
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor

/-! # Descending a reading to a branch, I: no monodromy -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {a : ℕ} {q q' : Eon} {e : q ≤ q'}
    {h : q.Valid S a} {h' : q'.Valid S a} {i : R.I} {A : R.Alg}
    {O : Layer S} {D : Setting R}

lemma Cairn.no_loops (c : h.Cairn h' e i) {u v : (h'.ppAct i).gd.arr A}
    (s : (h'.ppAct i).gd.src.app u = (h'.ppAct i).gd.src.app v)
    (t : (h'.ppAct i).gd.tgt.app u = (h'.ppAct i).gd.tgt.app v) :
    (h.lowerMap h' e i).arr.app u = (h.lowerMap h' e i).arr.app v := by
  rw [← c.arr]
  refine congrArg c.r.map.arr.app (GD.Restrict.Arrow.ext
    (congrArg c.lift.app s) (congrArg c.lift.app t) ?_)
  exact congrArg (h'.assigned i).app s

variable [PerfectRing A R.p] [Subsingleton R.I]
    {b b' : Badge S A} {z : h.piece i A}

omit [Subsingleton R.I] in
private lemma auxNamed (w : h.Named i b z) :
    b.pole.2 = ((h.assigned i).app z).2 := by
  have f := b.front_slip (t:=q.t) h.fits
  rw [w.low] at f
  exact congrArg Prod.snd f

lemma Named.pole_eq {v : h.piece i A} (w : h.Named i b z) (r : h.Named i b' v)
    (a : (h.assigned i).app z = (h.assigned i).app v) :
    b.pole = b'.pole := by
  refine Prod.ext (funext fun j => ?_) (by rw [auxNamed w,auxNamed r,a])
  obtain rfl := Subsingleton.elim i j
  rw [w.pole,r.pole]
  exact congrArg (fun x => x.1.val) a

variable [S.Tidy] [S.SirenLaw]

lemma Cairn.picks (c : h.Cairn h' e i) (p : Reading D O)
    (l : (O.level : ℕ∞) ≤ q.l) (d : D.Stone)
    (u : (h'.ppAct i).gd.arr A)
    (w : h'.Named i b ((h'.ppAct i).gd.src.app u))
    (r : h'.Named i b' ((h'.ppAct i).gd.tgt.app u)) :
    O.spAct.act (Actor.lower (l.trans (l_le e)) u.val.1.actor)
      (p.pick b.inspector d) (u.val.1.fits.lower _) = p.pick b'.inspector d := by
  have a := h'.assignedMap i
  have k := w.pole_eq r ((a.src u).symm.trans (a.tgt u))
  obtain ⟨g,v,rfl⟩ := (b.pole_eq_iff _).mp k
  let u' : (h'.ppAct i).gd.arr A := ⟨⟨b.arrow g v _,_⟩,w.low⟩
  have t := c.no_loops (u:=u) (v:=u') rfl (r.unique
    ((h'.detector i).act _ _ w g v))
  rw [Badge.act_inspector,← p.reframe]
  refine O.spAct.act_congr ?_ rfl
  have a := congrArg (fun x => Actor.lower l x.val.1.actor) t
  change Actor.lower _ (Actor.lower _ _) =
    Actor.lower _ (Actor.lower _ (Actor.lower _ g)) at a
  simp only [Actor.lower_lower] at a
  exact a

lemma Cairn.pick_eq (c : h.Cairn h' e i) (p : Reading D O)
    (l : (O.level : ℕ∞) ≤ q.l) (d : D.Stone)
    {z} (w : h'.Named i b z) (r : h'.Named i b' z) :
    p.pick b.inspector d = p.pick b'.inspector d := by
  refine Eq.trans ?_ (c.picks (b:=b) p l d ((h'.ppAct i).gd.id.app z)
    (by rwa [GD.src_id]) (by rwa [GD.tgt_id]))
  exact (O.spAct.act_one _).symm.trans (O.spAct.act_congr (map_one _).symm rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

end

/-! # Descending a reading to a branch -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
    {a : ℕ} {q q' : Eon}

/-- Reading over a single-slot branch by a locally constant family
of maps, equivariant for reframings, agreeing with the full reading
on badges. -/
structure Descender (h : q.Valid S a) (i : R.I) (p : Reading D O) where
  le : (O.level : ℕ∞) ≤ q.l
  map : D.Stone → (h.piece i ⟶ O.sp)
  gdMap (d) : GD.Map (h.ppAct i).gd O.spAct.gd (map d)
  lc : IsLocallyConstant map
  base (d) : map d ≫ O.spBase = pb.snd .. ≫ S.forget le
  actor (d) {A} (u : (h.ppAct i).gd.arr A) :
    ((gdMap d).arr.app u).actor = Actor.lower le u.val.1.actor
  pick {A : R.Alg} [PerfectRing A R.p]
    (b : Badge S A) (z) : h.Named i b z → ∀ d, (map d).app z = p.pick b.inspector d

variable {h : q.Valid S a} {h' : q'.Valid S a} {e : q ≤ q'} {i : R.I}


private lemma test_name [S.SirenLaw] [Subsingleton R.I] {A : R.Alg} [PerfectRing A R.p]
    {Y : Space R.k} [FpqcSheaf Y] {x y : Y A} (z : h.piece i A)
    (n : ∀ {B : R.Alg} [PerfectRing B R.p] (φ : A ⟶ B) (b : Badge S B),
      h.Named i b ((h.piece i).map φ z) → Y.map φ x = Y.map φ y) :
    x = y := by
  obtain ⟨_,_,φ,f,b,w⟩ := h.names i z
  have t : ofPoint x = ofPoint y :=
    f.joint.hom_ext (fun _ => hom_ext fun _ ψ =>
      (Y.map_comp _ _ _).trans ((congrArg (Y.map ψ) (n φ b w)).trans (Y.map_comp ..).symm))
  simpa using congrArg (·.app (𝟙 A)) t

private lemma test_two [S.SirenLaw] [Subsingleton R.I] {X Y : Space R.k}
    [PerfectLocal R.p X] [FpqcSheaf Y]
    (s t : X ⟶ h.piece i) {f g : X ⟶ Y}
    (n : ∀ {A : R.Alg} [PerfectRing A R.p] (x : X A) (b b' : Badge S A),
      h.Named i b (s.app x) → h.Named i b' (t.app x) → f.app x = g.app x) :
    f = g := by
  refine PerfectLocal.hom_ext R.p (fun _ _ x => test_name (s.app x) ?_)
  intro _ _ φ b w
  rw [← s.naturality] at w
  rw [← f.naturality,← g.naturality]
  refine test_name (t.app (X.map φ x)) fun ψ b' w' => ?_
  rw [← t.naturality] at w'
  rw [← f.naturality,← g.naturality]
  exact n _ (b.map ψ) b' (by rw [s.naturality]; exact w.map _) w'

variable [S.Tidy] [S.SirenLaw] [Subsingleton R.I]
  [ChartedAPI R.k] [ReelBase R] [WrapAPI R.k] [CourtyardAPI R.k] [LandAPI S]

lemma Cairn.descender (c : h.Cairn h' e i) (ho : O.Valid) (p : Reading D O)
    (l : (O.level : ℕ∞) ≤ q.l) :
    Nonempty (h'.Descender i p) := by
  have := ho.habit.chart_sp.fpqcSheaf
  have := h'.piece_perfectLocal i
  have := h'.piece_arr_perfectLocal i
  obtain ⟨k,hk⟩ := h'.footing i
  have hcov : FpqcJoint (fun j : h'.Footing i => ofPoint j.z) :=
    fun _ x => (hk x).mono fun _ v => ⟨k,v⟩
  choose f hf using fun d =>
    desc_perfect R.p _ hcov (fun j => p.pick j.b.inspector d) (by
      intro j k _ _ φ ψ eq
      rw [p.map,p.map,Badge.map_inspector,Badge.map_inspector]
      exact c.pick_eq p l d (j.w.map φ) (eq.symm ▸ k.w.map ψ))
  have pick (d) {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) {z} (w : h'.Named i b z) :
      (f d).app z = p.pick b.inspector d :=
    hf d ⟨_,z,b,w⟩

  have le := l.trans (l_le e)
  let G := (h'.ppAct i).gd
  let r (d) : G.arr ⟶ O.spAct.gd.arr := {
    app u := ⟨(f d).app (G.src.app u), _, u.val.1.fits.lower le⟩
    naturality φ u := Reframe.Arrow.ext ((G.src ≫ f d).naturality φ u) (Actor.lower_map ..)
  }
  have t (d) : r d ≫ O.spAct.gd.tgt = G.tgt ≫ f d := test_two G.src G.tgt (by
    intro _ _ u b b' w v
    change O.spAct.act _ ((f d).app _) _ = (f d).app _
    rw [pick d b w,pick d b' v]
    exact c.picks p l d u w v)
  let m (d) : GD.Map G O.spAct.gd (f d) := {
    arr := r d
    src _ := rfl
    tgt u := congrArg (·.app u) (t d)
    comp _ _ _ := Reframe.Arrow.ext rfl (map_mul ..)
  }
  refine ⟨⟨le,f,m,?_,?_,fun _ _ _ => rfl,fun b _ w d => pick d b w⟩⟩
  · change FpqcSurj _ at hk
    intro s
    refine isOpen_iff_forall_mem_open.mpr fun d hd =>
      ⟨_,?_,p.lc k.b.inspector _,rfl⟩
    intro x hx
    have eq : f x = f d := hk.joint.hom_ext (by
      intro _
      rw [ofPoint_comp,ofPoint_comp,hf,hf,hx])
    change f x ∈ s
    exact eq.symm ▸ hd
  · intro d
    have := (S.atlas_affine O.level).scheme
    refine hcov.hom_ext fun j => ?_

    rw [ofPoint_comp,ofPoint_comp,comp_app,comp_app,hf,p.base]
    exact congrArg ofPoint ((j.b.forget_low le).symm.trans (congrArg _ j.w.low))

open Filter

lemma descender [S.CairnLaw] (ho : O.Valid) (p : Reading D O)
    (a l : ℕ) (i : R.I) :
    ∀ᶠ x : Years S a l in atTop, Nonempty (x.2.1.Descender i p) := by
  obtain ⟨y,_,_,r⟩ := (Years.eventually_large (S:=S) (a:=a) (l:=l) O.level).exists
  obtain ⟨n,k⟩ := Shape.CairnLaw.reach y.2.1 i
  filter_upwards [eventually_ge_atTop y,Years.eventually_large n] with x e t
  obtain ⟨c⟩ := k x.2.1 e t.1
  exact c.descender ho p (by exact_mod_cast r)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

end

/-! # Finding a line on a low level which is positive on the bright level -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open LinearAlgebra.Langlands

open _root_.CategoryTheory AG Space Shape Lab

lemma along_affine {k : Type} [Field k] [ChartedAPI k] {X Y : Space k}
    {G : GD X} {H : GD Y} [GD.TileAPI k] [AmpleAPI]
    {f : X ⟶ Y} {m : GD.Map G H f} (y : H.Floor)
    (x : Charted X) (a : Affine f) (c : m.Cart) :
    Set.MapsTo (EPicR.pull m) H.positive G.positive :=
  y.tiled.positive_of_one y.base m c x
    (GD.TileAPI.tileAmple_of_relAmple (a.quasiAffine.relAmple _) y.chart x H)

variable {R : Roster} {S : Shape R}
  [GD.TileAPI R.k] [CourtyardAPI R.k] [ScanAPI R] [LandAPI S]
  [AmpleAPI] [ChartedAPI R.k]

omit [GD.TileAPI R.k] [CourtyardAPI R.k] [ScanAPI R] [LandAPI S]
  [AmpleAPI] [ChartedAPI R.k] in
lemma agree_actor {X : Space R.k} {G : GD X} {l} {f g : X ⟶ S.atlas l}
    {a : GD.Map G (S.gd l) f} {b : GD.Map G (S.gd l) g}
    (e : f = g) (k : ∀ {A} (x : G.arr A), (a.arr.app x).actor = (b.arr.app x).actor) :
    EPicR.pull a = EPicR.pull b :=
  pull_eq_of_arr e (hom_ext fun _ x =>
    Reframe.Arrow.ext ((a.src x).trans ((congrArg (·.app (G.src.app x)) e).trans
      (b.src x).symm)) (k x))

lemma Shape.Bright.pull_pos {l : ℕ} (b : S.Bright l)
    (h : (1 : ℕ∞) ≤ l) {w} (hw : S.ValidWidth w) :
    EPicR.pull (S.forgetMap h) (S.widthPrice w) ∈ (S.gd l).positive := by
  let r : Reed S := ⟨l,S.atlas l,𝟙 _,_,Reframe.equivariant_id _⟩
  have v : r.Valid := ⟨(S.atlas_pqp l).charted,fun _ _ p => p.etale⟩
  have u := ScanAPI.layer v
  have g := b.2 u le_rfl
  have f : r.layer.spAct.gd.Floor :=
    ⟨u.habit.chart_sp,(LandAPI.fresh _).toAiry,g.tiled,LandAPI.flat _⟩
  have t := r.openDry_equivariant.reel_inverse
  have p := along_affine f v.chart (FiniteMap.of_isIso _).affine t.reed_cart (g.price hw)
  erw [Special.hrz_eq _ h, ← EPicR.pull_comp] at p
  have e : inv r.openDry ≫ r.layer.land.low h = S.forget h :=
    hom_ext fun _ x => congrArg (S.forget h).app
      ((r.dry_over _).symm.trans (congrArg (·.app x) (IsIso.inv_hom_id r.openDry)))
  have k : EPicR.pull (t.map.trans (r.layer.land.lowMap h)) = EPicR.pull (S.forgetMap h) :=
    agree_actor e (fun x => Actor.lower_lower ..)
  erw [k] at p
  exact p

omit [GD.TileAPI R.k] [CourtyardAPI R.k] [ScanAPI R] [LandAPI S]
  [AmpleAPI] [ChartedAPI R.k] in
private lemma rational (w : S.Panel → ℚ) :
    RealCoeff.Rational (S.widthPrice (qr w)) := by
  rw [S.widthPrice_signed_formula]
  change _ ∈ RealCoeff.rationalSubmodule
  refine Submodule.sum_mem _ fun j _ => ?_
  have a : S.signed (qr w) j = (S.signed w j : ℚ) := by
    rcases j with ⟨_, _|_⟩
    · rw [Shape.signed_inl, Shape.signed_inl, Rat.cast_neg]; rfl
    · rfl
  rw [a, Rat.cast_smul_eq_qsmul]
  exact (RealCoeff.rational_of _).smul _

lemma Shape.Bright.pull_pos_line {l : ℕ} (b : S.Bright l) (h : (1 : ℕ∞) ≤ l) :
    ∃ L : ELine (S.gd 1), EPicR.pull (S.forgetMap h) (EPicR.cls L) ∈ (S.gd l).positive := by
  obtain ⟨w,hw⟩ := S.hasWidth
  have o : IsOpen {v | EPicR.pull (S.forgetMap h) (S.widthPrice v) ∈ (S.gd l).positive} :=
    PointedCone.open_algInterior ((EPicR.pull (S.forgetMap h)).comp S.widthPrice)
  obtain ⟨v,hv⟩ := dense_qr.exists_mem_open o ⟨w,b.pull_pos h hw⟩
  obtain ⟨n,hn,a,e⟩ := rational v
  refine ⟨a.rep,?_⟩
  rw [EPicR.cls, EPic.cls_rep, ← e, ← Nat.cast_smul_eq_nsmul ℝ,map_smul]
  exact (S.gd l).positive.smul_mem (by exact_mod_cast hn) hv

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! # Descender temple factorization -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape Lab

variable {R : Roster} {S : Shape R}
  [GD.TileAPI R.k] [CourtyardAPI R.k] [ScanAPI R] [LandAPI S]
  [AmpleAPI] [ChartedAPI R.k]

namespace Eon.Valid.Descender

variable {O : Layer S} {D : Setting R} {p : Reading D O}
    {a : ℕ} {q q' : Eon} {h : q.Valid S a} {h' : q'.Valid S a} {e : q ≤ q'}
    {i : R.I} [ReelBase R] [WrapAPI R.k]
    (u : h.Descender i p) (d : D.Stone)
    (b : S.Bright q.l) (l : (1 : ℕ∞) ≤ O.level)

include b l
lemma has_pos :
    ∃ L : ELine O.spAct.gd, EPicR.cls (L.pull (u.gdMap d)) ∈ (h.ppAct i).gd.positive := by
  obtain ⟨L,kL⟩ := b.pull_pos_line (l.trans u.le)
  refine ⟨L.pull (O.land.lowMap l),?_⟩
  have v := along_affine b.floor (h.piece_charted i) (ReelBase.branch h i).finiteMap.affine
    (h.ppAct i).cart kL

  have e : u.map d ≫ O.land.low l =
      pb.snd .. ≫ S.forget (l.trans u.le) :=
    hom_ext fun _ z =>
      (congrArg (S.forget l).app (congrArg (fun x => Hom.app x z) (u.base d))).trans
        (S.forget_forget ..)
  have k : EPicR.pull ((u.gdMap d).trans (O.land.lowMap l)) =
      EPicR.pull ((h.ppAct i).map.trans (S.forgetMap (l.trans u.le))) := by
    refine agree_actor e fun x => ?_
    · change Actor.lower l _ = _
      rw [u.actor,Actor.lower_lower]
      rfl
  erw [← EPicR.pull_cls,← EPicR.pull_cls,← EPicR.pull_comp,k,EPicR.pull_comp]
  exact v

lemma temple [S.Hearth] [GD.TempleAPI R.k] (c : h.Cairn h' e i) :
    ((h.lowerMap h' e i).trans (u.gdMap d)).Temple := by
  obtain ⟨L,v⟩ := has_pos u d b l
  exact (c.temple _ _ _ _).post _ _ v

end Eon.Valid.Descender
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! # A covering family of clear probes subordinate to a finite partition -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Plaques Set Filter _root_.Topology

variable {R : Roster} {S : Shape R} {D : Setting R} {a l : ℕ}

private lemma cover_hit {ι : Type*} [Finite ι] (b : ι → Set D.D)
    (all : ⋃ i, b i = univ) (x : D.Stone) :
    ∃ i, x ∈ D.plaques.extend (b i) := by
  apply Set.mem_iUnion.mp
  rw [← D.plaques.extend_iUnion,all]
  simp [Plaques.extend,D.plaques.denseRange_diagram.closure_range]

variable [R.Valid] [Subsingleton R.I]

private lemma fixed_late (i : R.I) {U : Set D.D} (h : U ∈ D.plaques.large) :
    ∀ᶠ x : Years S a l in atTop, Fixed (R.keystone x.val.t) U := by
  have t : Tendsto (fun y : R.J => fun _ : R.I => y) (𝓝 1) (𝓝 1) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_id
  obtain ⟨n,_,hn⟩ := (J.hasBasis_congruence ..).mem_iff.mp
    (t.eventually (D.plaques.smooth h))
  filter_upwards [Years.eventually_large n] with x nx j hj
  rw [show j = fun _ => j i by exact funext fun k => congrArg j (Subsingleton.elim k i)]
  exact hn (J.congruence_anti nx.1 (hj i trivial))

variable {Z : Type*}


lemma prism (i : R.I) (p : D.Portrait) {f : D.Stone → Z} (lc : IsLocallyConstant f) :
    ∀ᶠ x : Years S a l in atTop,
      ∃ M : Set (D.Dye Unit × D.Stone), M.Finite ∧
        (∀ y ∈ M, x.2.1.Clear y.1 ∧ ∀ d ∈ y.1.hit (), f d = f y.2) ∧
        (∀ δ ∈ R.band a, ∀ d, ∃ y ∈ M, y.1.mass = δ ∧ d ∈ y.1.hit ()) := by
  have : Finite (range f) := lc.range_finite
  let fiber (z : range f) : Set D.Stone := {d | f d = z.val}
  let b (z : range f) := D.plaques.diagram ⁻¹' fiber z
  have hb z : b z ∈ D.plaques.large :=
    D.plaques.diagram_preimage_mem (lc.isClopen_fiber _)
  have : ∀ᶠ x : Years S a l in atTop, ∀ z, Fixed (R.keystone x.val.t) (b z) :=
    eventually_all.mpr fun z => fixed_late i (hb z)
  filter_upwards [this] with x fix
  obtain ⟨n,s,h,_,all⟩ := p _ (R.isCO_keystone x.val.t) _ (R.compact_border a)
    (fun _ hj k => (hj k).2)
  let y (δ : ℤ) (v : Fin n × range f) : D.Dye Unit × D.Stone :=
    (⟨δ, fun _ => s v.1 ∩ b v.2⟩,v.2.property.choose)

  refine ⟨range (fun w : (R.band a) × Fin n × range f => y w.1 w.2),finite_range _,?_,?_⟩
  · rintro _ ⟨⟨δ,j,z⟩,rfl⟩
    constructor
    · exact {
        disjoint := fun e => (e rfl).elim
        large := fun _ => D.plaques.alg.inter_mem (h j).1 (hb z)
        fixed := fun _ k t => by
          change _ ⁻¹' (s j ∩ b z) = s j ∩ b z
          rw [preimage_inter,(h j).2.1 k t,fix z k t]
        indep := fun k t => Disjoint.mono
          (iUnion_subset (fun _ => inter_subset_left))
          (preimage_mono (iUnion_subset (fun _ => inter_subset_left)))
          ((h j).2.2 k t)
      }
    · intro d m
      have e : D.plaques.extend (b z) = fiber z :=
        D.plaques.extend_preimage_diagram (lc.isClopen_fiber _)
      exact (show d ∈ fiber z from e ▸ D.plaques.extend_subset inter_subset_right m).trans
        z.property.choose_spec.symm
  · intro δ m d
    obtain ⟨v,hv⟩ := cover_hit (fun v => (y δ v).1.cut ()) (by
      rw [eq_univ_iff_forall]
      intro x
      obtain ⟨j,h⟩ := mem_iUnion.mp ((eq_univ_iff_forall.mp all) x)
      exact mem_iUnion.mpr ⟨⟨j,⟨_,D.plaques.diagram x,rfl⟩⟩,h,rfl⟩) d
    exact ⟨_,⟨⟨⟨δ,m⟩,v⟩,rfl⟩,rfl,hv⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! # Finding the temple probes -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape Filter

variable {R : Roster} (S : Shape R)
    [S.Tidy] [S.SirenLaw] [Subsingleton R.I] [R.Valid]
    [ChartedAPI R.k] [ReelBase R] [WrapAPI R.k] [CourtyardAPI R.k] [LandAPI S]
    [GD.TileAPI R.k] [ScanAPI R] [AmpleAPI] [CrownAPI S]
    [S.Hearth] [S.CairnLaw] [GD.TempleAPI R.k]

lemma irisAPI : S.IrisAPI where
  prism ho hl hp p i a l := by
    obtain ⟨r,hr⟩ := S.eventually_bright.exists
    obtain ⟨x,⟨u⟩,_,_,high⟩ := ((Eon.Valid.descender ho p a l i).and
      (Years.eventually_large r)).exists
    obtain ⟨n,k⟩ := Shape.CairnLaw.reach x.2.1 i
    obtain ⟨x',⟨M,fin,h,cov⟩,⟨t,_⟩,e⟩ := ((prism i hp u.lc).and
      ((Years.eventually_large n).and (eventually_ge_atTop x))).exists
    obtain ⟨c⟩ := k x'.2.1 e t
    refine ⟨x',⟨{
      J := M
      finite := fin
      le := u.le.trans (Eon.l_le e)
      y := fun j => j.val.1
      clear := fun j => (h _ j.property).1
      cover := fun δ m d => by
        obtain ⟨y,a,t⟩ := cov δ m d
        exact ⟨⟨y,a⟩,t⟩
      f := fun j => x.2.1.lower x'.2.1 e i ≫ u.map j.val.2
      map := fun j => (x.2.1.lowerMap x'.2.1 e i).trans (u.gdMap j.val.2)
      temple := fun _ => u.temple _ (hr.mono high) (by exact_mod_cast hl) c
      actor := ?_
      pick := ?_
    }⟩⟩
    · intro j _ v
      exact (u.actor _ _).trans (Actor.lower_lower ..)
    · intro j _ _ b z w d hd
      rw [comp_app,← (h _ j.property).2 d hd]
      exact u.pick _ _ (w.lower _ _) d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
