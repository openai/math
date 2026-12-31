module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Model
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Gauge
public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Burn
public import OAI.NumberTheory.Langlands.AG.Binary
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.PerfectionLocalization
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.Dense
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion

/-! # Action over graph-space on perfect tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} {G : GD X} {s : GhostSystem p G n}
    {F : Action s D} {L : s.Lat} {σ : Sig b n}
    {A B : CommAlgCat.{0} k}

namespace Model
variable (m : F.Model L σ) [PerfectRing A p] [PerfectRing B p]

lemma transport (a : G.arr A) (y : m.Y A) (h : G.src.app a = m.f.app y) :
    ∃ z : m.Y A, m.f.app z = G.tgt.app a ∧ ∀ i j,
      (m.graph z).C i j = Lat.gauge (s.mat a) ((m.graph y).C i j) := by
  have e := F.pair_act L a
  rw [h] at e
  exact m.lift _ (e.moveGraph (m.graph y))

def act (a : G.arr A) (y : m.Y A) (h : G.src.app a = m.f.app y) :=
  (m.transport a y h).choose

lemma f_act (a : G.arr A) (y : m.Y A) (h) : m.f.app (m.act a y h) = G.tgt.app a :=
  (m.transport a y h).choose_spec.1

lemma C_act (a : G.arr A) (y : m.Y A) (h) (i j) :
    (m.graph (m.act a y h)).C i j = Lat.gauge (s.mat a) ((m.graph y).C i j) :=
  (m.transport a y h).choose_spec.2 i j

lemma act_map (φ : A ⟶ B) (a : G.arr A) (y : m.Y A) (h) :
    m.act (G.arr.map φ a) (m.Y.map φ y) (by simp [h]) = m.Y.map φ (m.act a y h) :=
  m.uniq (by simp [m.f_act]) fun _ _ => by
    rw [m.C_act,s.map,← m.map,← Lat.map_gauge,← m.C_act a y h,m.map]

lemma act_id (x : X A) (y : m.Y A) (h) : m.act (G.id.app x) y h = y :=
  m.uniq (by rw [m.f_act, G.tgt_id]; rwa [G.src_id] at h) fun _ _ => by
    rw [m.C_act,s.mat_id,Lat.gauge_one]

lemma act_comp (a b : G.arr A) (y : m.Y A) (h) (h' : G.src.app a = m.f.app y) :
    m.act (G.comp a b h) y (by simp [h']) = m.act b (m.act a y h') (by rw [m.f_act,h]) :=
  m.uniq (by simp [m.f_act]) fun _ _ => by rw [m.C_act,m.C_act,m.C_act,s.comp,Lat.gauge_mul]

def coreGD (p) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] (G : GD X) :
    GD (X.onCore p) where
  arr := G.arr.onCore p
  src := G.src.onCore p
  tgt := G.tgt.onCore p
  id := G.id.onCore p
  inv := G.inv.onCore p
  comp := G.comp
  map_comp _ := G.map_comp _
  src_id := G.src_id
  tgt_id := G.tgt_id
  src_inv := G.src_inv
  tgt_inv := G.tgt_inv
  src_comp := G.src_comp
  tgt_comp := G.tgt_comp
  id_comp := G.id_comp
  comp_id := G.comp_id
  comp_inv := G.comp_inv
  inv_comp := G.inv_comp
  assoc := G.assoc

def action : (coreGD p G).Action (m.f.onCore p) where
  act := m.act
  app_act := m.f_act
  act_map φ := m.act_map (core.map p φ)
  act_id := m.act_id
  act_comp := m.act_comp

instance : PerfectLocal p m.action.gd.arr :=
  letI : PerfectLocal p (coreGD p G).arr :=
    inferInstanceAs (PerfectLocal p (G.arr.onCore p))
  inferInstanceAs (PerfectLocal p (pb (coreGD p G).src (m.f.onCore p)))

def π : m.Y.onCore p ⟶ X := m.Y.coreProj p ≫ m.f

set_option backward.isDefEq.respectTransparency.types false in
def u : m.action.gd.Map G m.π where
  arr := m.action.map.arr ≫ G.arr.coreProj p
  src {A} v := by
    obtain ⟨⟨a,y⟩,h⟩ := v
    change G.src.app a = m.f.app y at h
    change G.src.app (G.arr.map (core.proj p A) a) = m.f.app (m.Y.map _ y)
    simp [h]
  tgt {A} v := by
    obtain ⟨⟨a,y⟩,h⟩ := v
    change G.tgt.app (G.arr.map (core.proj p A) a) = m.f.app (m.Y.map _ (m.act a y h))
    simp [m.f_act]
  comp a b h :=
    G.map_comp (core.proj p _) _ _ (m.action.link a b h)

lemma u_act (v : m.action.gd.arr A) {h} :
    m.act (m.u.arr.app v) ((m.Y.coreProj p).app (m.action.gd.src.app v)) h =
    (m.Y.coreProj p).app (m.action.gd.tgt.app v) :=
  m.act_map (core.proj p A) v.val.1 v.val.2 v.property

def display : (F.pull m.u).Display (L.pull m.u) σ where
  graph y := m.graph ((m.Y.coreProj p).app y)
  map _ _ _ _ := (m.map ..).trans (congrArg (fun y => (m.graph y).C _ _) ((m.Y.coreProj p).naturality _ _).symm)
  act v i j := (m.C_act _ _ (m.u.src v) i j).symm.trans
    (congrArg (fun y => (m.graph y).C i j) (m.u_act v))

lemma arrow (a : G.arr A) (y : m.Y.onCore p A) (h : G.src.app a = m.π.app y) :
    ∃ v : m.action.gd.arr A, m.u.arr.app v = a ∧ m.action.gd.src.app v = y := by
  refine ⟨⟨⟨G.arr.map (inv (core.proj p A)) a, y⟩, ?_⟩, ?_, rfl⟩
  · change G.src.app (G.arr.map _ a) = m.f.app y
    rw [G.src.naturality,h]
    change X.map _ (m.f.app (m.Y.map (core.proj p A) y)) = _
    erw [m.f.naturality,← X.map_comp,IsIso.hom_inv_id,X.map_id]
  · change G.arr.map _ (G.arr.map _ _) = _
    rw [← G.arr.map_comp,IsIso.inv_hom_id,G.arr.map_id]

end Model

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action

end

/-! # Descending powers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} {G : GD X} {s : GhostSystem p G n}
    {F : Action s D} {L : s.Lat} {σ : Sig b n}
    {A B : CommAlgCat.{0} k}
open GhostSystem.Lat
open scoped TensorProduct

private lemma ext_sec (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [PerfectLocal p X] {M : QC X} (hm : M.IsBundle) (s t : M.Sec)
    (h : ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (x : X (CommAlgCat.of k K)), s.eval x = t.eval x) :
    s = t := by
  refine sub_eq_zero.mp ((s-t).zero_of_dense_zero hm
    (PerfectLocal.perfectPresentation p X).reduced fun x => subset_closure ?_)
  obtain ⟨_,_,_,_,_,x,rfl⟩ := pointPerfect p x
  rw [QC.Sec.zeroSet_field,QC.Sec.eval_sub,h,sub_self]

private lemma overlap (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {Y : Space k} [PerfectLocal p X] [PerfectLocal p Y]
    {f : Y ⟶ X} {M : QC X} (hm : M.IsBundle) (s : ((QC.pull f).obj M).Sec)
    (h : ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (y z : Y (CommAlgCat.of k K)) (e : f.app y = f.app z),
      M.move e (s.eval y) = s.eval z)
    (y z : Y A) (e : f.app y = f.app z) :
    M.move e (s.eval y) = s.eval z := by
  let t : ((QC.pull (pb.snd f f ≫ f)).obj M).Sec := {
    eval a := M.move a.2 (s.eval a.val.1)
    naturality := by
      rintro _ _ a _ φ rfl
      change M.map _ _ _ = _
      erw [M.map_move]
      exact ((congrArg (M.move (((pb f f).map φ a).2)) (s.naturality φ (x := a.val.1) rfl).symm).trans
        (M.move_map φ (f.naturality φ a.val.1).symm _ _)).symm
  }
  have := ext_sec p (hm.pull _) t (s.pull (pb.snd f f)) fun a => h _ _ a.2
  exact congrArg (fun t : ((QC.pull (pb.snd f f ≫ f)).obj M).Sec => t.eval ⟨⟨y,z⟩,e⟩) this

namespace Model
variable [FlagAPI] (m : F.Model L σ) (h : F.Margin L b)
  {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]

omit [FlagAPI] in
private lemma pe : PerfectEquiv p (m.Y.coreProj p) := by
  intro A _
  change Function.Bijective (m.Y.map (core.proj p A))
  exact Function.bijective_iff_has_inverse.mpr
    ⟨m.Y.map (inv (core.proj p A)),
    fun _ => by rw [← m.Y.map_comp, IsIso.hom_inv_id, m.Y.map_id],
    fun _ => by rw [← m.Y.map_comp, IsIso.inv_hom_id, m.Y.map_id]⟩

omit [FlagAPI] in
lemma ucπ : UniversallyClosed m.π :=
  UniversallyClosed.comp
    (by intro _ _ _ _ _ sq; exact (m.pe.base sq).isHomeomorph.isClosedMap) m.uc

include h

lemma field {x : X (CommAlgCat.of k K)} (hx : point x ⊥ ∈ F.locus L σ) :
    ∃ y, m.f.app y = x := by
  obtain ⟨z,-⟩ := (h.locus_field x).mp hx
  obtain ⟨y,rfl,-⟩ := m.lift x z
  exact ⟨y,rfl⟩

lemma fieldπ {x : X (CommAlgCat.of k K)} (hx : point x ⊥ ∈ F.locus L σ) :
    ∃ y, m.π.app y = x := by
  obtain ⟨y,rfl⟩ := m.field h hx
  obtain ⟨y,rfl⟩ := (m.pe _).surjective y
  exact ⟨y,rfl⟩

lemma fieldπ_eq (y z : m.Y.onCore p (CommAlgCat.of k K)) (e : m.π.app y = m.π.app z)
    (hx : point (m.π.app y) ⊥ ∈ F.locus L σ) : y = z := by
  apply (m.pe _).injective
  refine m.uniq e (fun i j => ?_)
  have hs := flags.unique (h.point (m.π.app y)) ((h.locus_field _).mp hx)

  suffices ∀ (x : X (CommAlgCat.of k K)), m.π.app y = x →
       ∀ z : (F.pair L x).Graph σ, (m.graph ((m.Y.coreProj p).app y)).C i j = z.C i j from
    this _ e _
  rintro _ rfl z
  exact congrArg (fun t : (F.pair L (m.π.app y)).Graph σ => t.C i j) (hs.elim _ _)

lemma valπ [PerfectRing A p] [IsDomain A] [ValuationRing A] (x : X A)
    (hx : point x ⊥ ∈ F.locus L σ) :
    ∃ y, m.π.app y = x := by
  have e : primeMap (toFrac A) ⊥ = ⊥ :=
    PrimeSpectrum.ext_iff.mpr
      ((Ideal.comap_bot_of_injective _ (IsFractionRing.injective A (FractionRing A))))
  rw [← e,← point_map] at hx
  have : PerfectRing (FractionRing A) p :=
    inferInstanceAs (PerfectRing (Localization (nonZeroDivisors A)) p)
  obtain ⟨z,hz⟩ := m.field h hx
  obtain ⟨y,-,rfl⟩ := m.uc.valuativeExistence m.rep z x hz
  obtain ⟨y,rfl⟩ := (m.pe _).surjective y
  exact ⟨y,rfl⟩

variable [PerfectLocal p X]

lemma glue [ProperDescent k]
    (hred : UniversallyClosed (X.red (F.locus L σ)ᶜ).ι)
    (P : QC.Line X) (s : ((QC.pull m.π).obj P.sheaf).Sec)
    (hs : s.nonvanishing = ptMap m.π ⁻¹' F.locus L σ) :
    ∃ t : P.sheaf.Sec, t.pull m.π = s ∧ t.nonvanishing = F.locus L σ := by
  have cover : F.locus L σ ⊆ Set.range (ptMap m.π) := by
    intro a ha
    obtain ⟨_,_,_,_,_,x,rfl⟩ := pointPerfect p a
    obtain ⟨y,rfl⟩ := m.fieldπ h ha
    exact ⟨point y ⊥,ptMap_point ..⟩
  have hb := P.isLine.isBundle
  obtain ⟨t,ht,hz⟩ := Binary.extend_zero
    (PerfectLocal.perfectPresentation p X)
    m.ucπ (PerfectLocal.perfectPresentation p _).reduced
    hred (reduced_red _)
    (fun a => by rw [range_red]; exact (em (a ∈ F.locus L σ)).imp_left (fun ha => cover ha))
    hb s
    (fun _ _ => overlap p hb s (by
      intro K _ _ _ _ y z e
      by_cases hy : point (m.π.app y) ⊥ ∈ F.locus L σ
      · obtain rfl := m.fieldπ_eq h _ _ e hy
        rfl
      have zero (y : m.Y.onCore p (CommAlgCat.of k K))
          (hy : point (m.π.app y) ⊥ ∉ F.locus L σ) : s.eval y = 0 := by

        rw [← not_ne_iff, ← s.nonvanishing_field,hs]
        exact hy
      change P.sheaf.move e (s.eval y) = s.eval z
      exact (congrArg (P.sheaf.move e) (zero y hy)).trans ((P.sheaf.move_zero _).trans
        (zero z (e ▸ hy)).symm)))
    (by rw [range_red,compl_compl,hs]; exact fun _ ha => ha)
  refine ⟨t,ht,?_⟩
  ext a
  constructor
  · intro ha
    by_contra hn
    have : a ∈ (F.locus L σ)ᶜ := hn
    rw [← range_red (F.locus L σ)ᶜ] at this
    obtain ⟨b,rfl⟩ := this
    rw [← Set.mem_preimage,← t.nonvanishing_pull hb,hz,QC.Sec.nonvanishing_zero] at ha
    exact ha
  · intro ha
    obtain ⟨b,rfl⟩ := cover ha
    rw [← Set.mem_preimage,← t.nonvanishing_pull hb,ht,hs]
    exact ha

variable [PerfectLocal p G.arr]

omit [PerfectLocal p X] in
lemma inv (P : ELine G) (t : P.val.sheaf.Sec) (ht : t.nonvanishing = F.locus L σ)
    (hi : (P.pull m.u).sheaf.InvariantSec (t.pull m.π)) :
    P.sheaf.InvariantSec t := by
  refine (P.sheaf.inv_iff t).mpr (ext_sec p (P.isLine.isBundle.pull _) _ _ ?_)
  intro K _ _ _ _ a
  by_cases ha : point (G.src.app a) ⊥ ∈ F.locus L σ
  · obtain ⟨y,e⟩ := m.fieldπ h ha
    obtain ⟨v,rfl,-⟩ := m.arrow a y e.symm
    have e : m.action.gd.Edge v _ _ := ⟨rfl,rfl⟩

    suffices ∀ (b : G.arr (CommAlgCat.of k K)) {x y} (hb : G.Edge b x y),
        P.sheaf.act hb (t.eval x) = t.eval y →
        (P.sheaf.moveSec t).eval b = (t.pull G.tgt).eval b from
      this _ (e.push m.u) (hi e)
    rintro b _ _ ⟨rfl,rfl⟩ he; exact he
  · have htgt := mt (h.stable_locus σ (point a ⊥)).mpr ha
    rw [ptMap_point] at htgt
    rw [← ht,t.nonvanishing_field,not_ne_iff] at ha htgt
    have e : G.Edge a _ _ := ⟨rfl,rfl⟩
    exact (congrArg (P.sheaf.act e) ha).trans ((map_zero _).trans htgt.symm)

lemma powers [RelPicAPI p k] [ProperDescent k] (hq : 2*b < p^D)
    (hσ : ∀ τ : Sig b n, σ < τ → F.locus L τ = ∅)
    (hu : ∀ S, IsClosed S → UniversallyClosed (X.red S).ι)
    (P : ELine G) (c : ℚ) (hc : 0 < c)
    (hr : (1 : ℚ) ⊗ₜ[ℤ] P.cls = c • F.root L)
    (m : F.Model L σ) :
    Nonempty (F.Seal L σ P c) := by
  have hc' : IsClosed (F.locus L σ)ᶜ := by
    let S := {τ | ¬ σ ≤ τ}
    have e : (F.locus L σ)ᶜ = h.stratum ⁻¹' S := by
      ext x
      rw [Set.mem_compl_iff,h.mem_locus]
      change _ ↔ ¬ σ ≤ _
      refine not_congr ⟨fun e => e.ge, fun he => ?_⟩
      by_contra ne
      have := h.mem_locus.mpr (rfl : h.stratum x = _)
      rw [hσ _ (lt_of_le_of_ne' he ne)] at this
      exact this
    rw [e]
    exact h.isClosed_stratum (fun _ _ e ha he => ha (he.trans e))
  have r := congrArg (EPic.pullQ m.u) hr
  rw [EPic.pullQ_tmul,EPic.pull_cls,map_smul,root_pull m.u h] at r
  obtain ⟨z⟩ := m.display.exists_seal (h.pull m.u) hq (P.pull m.u) c hc r
  obtain ⟨t,ht,hl⟩ := m.glue h (hu _ hc') (P.pow z.m).val z.sec
    (z.locus.trans (h.locus_pull m.u))
  refine ⟨⟨z.m,z.pos,t,m.inv h _ _ hl ?_,hl,?_⟩⟩
  · exact (congrArg (fun s => ((P.pow z.m).pull m.u).sheaf.InvariantSec s) ht).mpr z.inv
  · intro hq A _ _ _ x hx v hv
    obtain ⟨y,rfl⟩ := m.valπ h x hx
    obtain ⟨r,hr⟩ := z.price hq y (by rw [h.locus_pull]; exact hx) v hv
    have he : t.eval (m.π.app y) = z.sec.eval y := congrArg (fun s => QC.Sec.eval s y) ht
    exact ⟨r, fun e => (congrArg (fun m => v (e.coeff m)) he).trans (hr ⟨e.coeffL⟩)⟩

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
