module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Words
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
public import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!
# Endpoint branch space

A dot is an ordinary point of the universal cover of the complex line
minus `0` and a rational auxiliary pole, based at `1`. We retain an
explicit path-class representative as its second coordinate (used to
write comparison matrices and arithmetic transports). Topology from
`PathAction.sheafEquiv`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

open Filter Set Topology

structure Pole where
  a : ℚ
  ne_zero : a ≠ 0
  ne_one : a ≠ 1

/-- Safe endpoint. -/
def Safe (p : Pole) {K : Type*} [Field K] (z : K) : Prop :=
  z ≠ 0 ∧ z ≠ p.a

namespace Pole

variable (p : Pole)

def emb : Bool ↪ ℚ where
  toFun := fun b => if b then p.a else 0
  inj' := by intro x y; cases x <;> cases y <;> simp [p.ne_zero, p.ne_zero.symm]

@[simp] lemma emb_false : p.emb false = 0 := rfl
@[simp] lemma emb_true : p.emb true = p.a := rfl

abbrev line : Line ℚ := poleLine p.emb
abbrev C := Sol (algebraMap ℚ ℂ) p.line.R
def z (x : p.C) : ℂ := x p.line.t

abbrev punct := poleMap p.emb (algebraMap ℚ ℂ)

lemma safe_iff (w : ℂ) : Safe p w ↔ w ∈ poleDomain p.punct := by
  simp [punct, Safe, mem_poleDomain]

abbrev equiv : p.C ≃ₜ poleDomain p.punct :=
  poleEquiv p.emb (algebraMap ℚ ℂ)

lemma open_z : IsOpenEmbedding p.z :=
  (poleDomain_open p.punct).isOpenEmbedding_subtypeVal.comp p.equiv.isOpenEmbedding

lemma inj_z : Function.Injective p.z := p.open_z.injective

lemma safe_z (x : p.C) : Safe p (p.z x) :=
  (p.safe_iff _).mpr (p.equiv x).property

lemma safe_one : Safe p (1:ℂ) := by
  exact ⟨one_ne_zero, by exact_mod_cast p.ne_one.symm⟩

def oneQ : Sol (RingHom.id ℚ) p.line.R :=
  polePt p.emb (RingHom.id ℚ) 1 (by simp [sub_ne_zero, p.ne_one.symm])

def one : p.C := p.oneQ.map (algebraMap ℚ ℂ)

@[simp] lemma oneQ_t : p.oneQ p.line.t = 1 :=
  polePt_t ..

@[simp] lemma z_one : p.z p.one = 1 := by
  change algebraMap ℚ ℂ (p.oneQ p.line.t) = _
  simp

open Classical in
def point (w : ℂ) : p.C :=
  if h : Safe p w then p.equiv.symm ⟨w,(p.safe_iff _).mp h⟩ else p.one

lemma z_point {w} (h : Safe p w) : p.z (p.point w) = w := by
  rw [point, dite_eq_left h]
  exact congrArg Subtype.val (p.equiv.apply_symm_apply _)

@[simp] lemma point_z (x : p.C) : p.point (p.z x) = x :=
  p.inj_z (p.z_point (p.safe_z x))

lemma safe_open : IsOpen {w : ℂ | Safe p w} := by
  simp_rw [p.safe_iff]
  exact poleDomain_open _

lemma point_cont {w} (h : Safe p w) : ContinuousAt p.point w := by
  rw [p.open_z.isInducing.continuousAt_iff]
  exact continuousAt_id.congr <| (p.safe_open.eventually_mem h).mono
    (fun _ hx => (p.z_point hx).symm)

instance : StronglyLocallyContractibleSpace p.C := by
  have := Analytic.CManifold.slc ℂ
  exact p.open_z.stronglyLocallyContractibleSpace

instance : PathConnectedSpace p.C := pathConnected_poleLine ..

open Path.Homotopic.Quotient

def action : PathAction (πpath p.one) where
  act q := ⟨(·.trans q), (·.trans q.symm), fun _ => by simp, fun _ => by simp⟩
  act_trans _ _ _ := (trans_assoc ..).symm

def sheets := PathAction.sheafEquiv p.action

end Pole

abbrev Loop (p : Pole) := FundamentalGroup p.C p.one

/-- A lifted endpoint, marked by path class. -/
abbrev Dot (p : Pole) : Type := p.sheets.val.Total

open Path.Homotopic.Quotient

namespace Dot

variable {p : Pole}

noncomputable abbrev pt (d : Dot p) : p.C := Sheets.Total.base d
noncomputable abbrev path (d : Dot p) : πpath p.one d.pt := Sheets.Total.fiber d
def z (d : Dot p) : ℂ := p.z d.pt

instance : One (Dot p) := ⟨⟨p.one,.refl _⟩⟩

lemma covering : IsCoveringMap (pt (p := p)) := p.sheets.property.covering

lemma monodromy (d : Dot p) {x} (γ : πpath d.pt x) :
    (covering.monodromy γ ⟨d,rfl⟩).val = ⟨x, d.path.trans γ⟩ := by
  have h := congrArg Subtype.val (p.sheets.property.tr_eq γ d.path)
  have ha : PathAction.ofSheaf p.sheets.property = p.action :=
    PathAction.sheafEquiv.symm_apply_apply _
  rw [← PathAction.act_ofSheaf, ha] at h
  exact h.symm

/-- The appended path class between two dots. -/
def link (d e : Dot p) : πpath d.pt e.pt := d.path.symm.trans e.path

noncomputable def projection : C(Dot p,p.C) := ⟨pt, covering.continuous⟩

lemma proj_path {d e : Dot p} (γ : πpath d e) :
    γ.map projection = d.link e := by
  have h : covering.monodromy (γ.map projection) ⟨d,rfl⟩ = ⟨e,rfl⟩ :=
    (Covering.monodromy_eq_iff ..).mpr ⟨γ,(by simp [projection])⟩
  have hm := (congrArg Subtype.val h.symm).trans (monodromy d (γ.map projection))
  have : e.path = d.path.trans (γ.map projection) := by
    cases e
    exact eq_of_heq (Sheets.Total.mk.inj hm).2
  let q : πpath d.pt e.pt := γ.map projection
  change q = _
  change e.path = d.path.trans q at this
  simp [link, this]

instance : SimplyConnectedSpace (Dot p) := by
  refine simply_connected_iff_paths_homotopic.mpr
    ⟨⟨⟨1⟩, ?_⟩, fun b c => ⟨fun q r => covering.injective_path_homotopic_map b c
      ((proj_path q).trans (proj_path r).symm)⟩⟩
  intro b c
  have h : covering.monodromy (b.link c) ⟨b,rfl⟩ = ⟨c,rfl⟩ := by
    apply Subtype.ext
    rw [monodromy]
    simp [link]
  obtain ⟨q,-⟩ := (Covering.monodromy_eq_iff ..).mp h
  exact ⟨Quotient.out q⟩

instance : LocallyPathConnectedSpace (Dot p) := Covering.locallyPath covering
instance : T2Space (Dot p) := Covering.t2Space covering

lemma lh : IsLocalHomeomorph (z (p := p)) :=
  p.open_z.isLocalHomeomorph.comp covering.isLocalHomeomorph

@[fun_prop] lemma continuous_pt : Continuous (pt (p := p)) := covering.continuous
@[fun_prop] lemma continuous_z : Continuous (z (p := p)) := lh.continuous

lemma safe (d : Dot p) : Safe p d.z := p.safe_z _

lemma pt_one : (1 : Dot p).pt = p.one := rfl
lemma path_one : (1 : Dot p).path = .refl _ := rfl
@[simp] lemma z_one : (1 : Dot p).z = 1 := p.z_one

lemma eq_of_path {d e : Dot p} (h : e.pt = d.pt)
    (k : d.path.cast rfl h = e.path) : d = e := by
  cases d; cases e
  cases h
  simp at k
  cases k
  rfl

/-- Right deck action. -/
abbrev twist (d : Dot p) (g : Loop p) : Dot p := ⟨d.pt, Path.Homotopic.Quotient.trans g d.path⟩

variable (d e : Dot p) (g h : Loop p)

lemma pt_twist : (d.twist g).pt = d.pt := rfl
lemma path_twist : (d.twist g).path = Path.Homotopic.Quotient.trans g d.path := rfl
@[simp] lemma z_twist : (d.twist g).z = d.z := rfl

@[simp] lemma twist_one : d.twist 1 = d := by
  refine eq_of_path rfl ?_
  rw [path_twist, FundamentalGroup.one_def]
  simp

lemma twist_mul : d.twist (g*h) = (d.twist g).twist h := by
  refine eq_of_path rfl ?_
  rw [path_twist, path_twist, path_twist, FundamentalGroup.mul_def]
  simp

def deck (k : d.z = e.z) : Loop p :=
  (e.path.cast rfl (p.inj_z k)).trans d.path.symm

@[simp] lemma twist_deck (k : d.z = e.z) :
    d.twist (d.deck e k) = e := by
  refine (eq_of_path (e := d.twist _) (show d.pt = e.pt from p.inj_z k) ?_).symm
  rw [path_twist, deck]
  simp

@[simp] lemma deck_twist : d.deck (d.twist g) rfl = g := by
  unfold deck
  rw [path_twist]
  simp

lemma eq_deck (k : d.twist g = e) :
    g = d.deck e (by rw [← k]; rfl) := by
  subst e
  simp

@[fun_prop] lemma continuous_twist : Continuous (fun d => twist d g) := by
  apply (Sheets.map_iff_continuous (a := p.sheets.val) (b := p.sheets.val)
    (f := fun _ => Path.Homotopic.Quotient.trans g)).mp
  apply (PathAction.map_ofSheaf_iff p.sheets.property p.sheets.property).mp
  rw [show PathAction.ofSheaf p.sheets.property = p.action from
    PathAction.sheafEquiv.symm_apply_apply _]
  intro _ _ _ _
  exact (trans_assoc ..)

/-! ## Straight endpoint movement -/

/-- Whole segment to indicated point avoids the punctures. -/
def Sees (w : ℂ) : Prop := segment ℝ d.z w ⊆ {v | Safe p v}
@[simp] lemma sees_self : d.Sees d.z := by simpa [Sees] using d.safe

lemma sees_open : IsOpen {a : Dot p × ℂ | a.1.Sees a.2} :=
  (isOpen_segment_subset p.safe_open).preimage
    ((continuous_z.comp continuous_fst).prodMk continuous_snd)

section
open scoped unitInterval

/-- Joint continuous lift of visible straight segments. -/
lemma exists_fly :
    ∃ f : Dot p → ℂ → I → Dot p,
     ∀ d w, d.Sees w →
       f d w 0 = d ∧
       ∀ t, (f d w t).z = Path.segment d.z w t ∧
         ContinuousAt (fun a : I × Dot p × ℂ => f a.2.1 a.2.2 a.1) (t,d,w) := by
  classical
  let S := {a : Dot p × ℂ | a.1.Sees a.2}
  let seg (x : I × S) : ℂ := Path.segment x.2.val.1.z x.2.val.2 x.1
  have safe_seg (x : I × S) : Safe p (seg x) := x.2.property (by
    rw [← Path.range_segment]
    exact mem_range_self _)
  have cs : Continuous seg := by
    unfold seg
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    fun_prop
  let H : C(I × S,p.C) := ⟨fun x => p.point (seg x),
    continuous_iff_continuousAt.mpr fun x => (p.point_cont (safe_seg _)).comp cs.continuousAt⟩
  let G : C(S,Dot p) := ⟨fun y => y.val.1, by fun_prop⟩

  have h0 : ∀ y, H (0,y) = (G y).pt := by
    intro y
    exact (congrArg p.point (Path.segment ..).source).trans (p.point_z _)
  let L := covering.liftHomotopy H G h0
  refine ⟨fun d w t => if h : d.Sees w then L (t,⟨(d,w),h⟩) else d, ?_⟩
  intro d w h
  dsimp only
  simp only [dite_eq_left h]
  refine ⟨covering.liftHomotopy_zero .., fun t => ⟨?_,?_⟩⟩
  · exact (congrArg p.z (congrFun (covering.liftHomotopy_lifts H G h0)
      (t,⟨(d,w),h⟩))).trans (p.z_point (safe_seg _))
  · apply ContinuousOn.continuousAt (s := Prod.snd ⁻¹' S)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (L.continuous.comp
        ((continuous_subtype_val.fst).prodMk
          (continuous_subtype_val.snd.subtype_mk (p := S) (fun x => x.property)))).congr ?_
      intro x
      simp only [Function.comp_apply, Set.domRestrict_apply]
      rw [dite_eq_left (show x.val.2.1.Sees x.val.2.2 from x.property)]
    · exact ((sees_open.preimage continuous_snd).mem_nhds h)

def fly := (exists_fly (p := p)).choose

/-- The terminal dot after straight segment lift. Only used if `d.Sees w`. -/
def go (w : ℂ) := d.fly w 1

variable {d} {w : ℂ}

lemma fly_zero (h : d.Sees w) : d.fly w 0 = d :=
  (exists_fly.choose_spec d w h).1

lemma z_fly (h : d.Sees w) (t) :
    (d.fly w t).z = Path.segment d.z w t :=
  ((exists_fly.choose_spec d w h).2 t).1

lemma continuousAt_fly (h : d.Sees w) (t) :
    ContinuousAt (fun a : I × Dot p × ℂ => a.2.1.fly a.2.2 a.1) (t,d,w) :=
  ((exists_fly.choose_spec d w h).2 t).2

lemma continuous_fly (h : d.Sees w) : Continuous (d.fly w) :=
  continuous_iff_continuousAt.mpr fun t =>
    (continuousAt_fly h t).comp (f := fun x => (x,d,w)) (continuousAt_id.prodMk continuousAt_const)

lemma continuousAt_go (h : d.Sees w) :
    ContinuousAt (fun a : Dot p × ℂ => a.1.go a.2) (d,w) :=
  (continuousAt_fly h 1).comp (continuousAt_const.prodMk continuousAt_id)

def flight (h : d.Sees w) : Path d (d.go w) :=
  ⟨⟨_, continuous_fly h⟩, fly_zero h, rfl⟩

lemma z_go (h : d.Sees w) : (d.go w).z = w :=
  (z_fly h 1).trans (Path.segment ..).target

lemma eq_of_z_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → Dot p} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, (f a).z = (g a).z) {a} (h0 : f a = g a) :
    f = g :=
  covering.eq_of_comp_eq hf hg (funext fun x => p.inj_z (h x)) a h0

@[simp] lemma go_self (d : Dot p) : d.go d.z = d := by
  have h : d.fly d.z = fun _ => d := by
    refine eq_of_z_eq (continuous_fly d.sees_self) continuous_const
      (fun t => ?_) (fly_zero d.sees_self)
    rw [z_fly d.sees_self, Path.segment_same]
    rfl
  exact congrFun h 1

lemma go_twist (h : d.Sees w) :
    (d.twist g).go w = (d.go w).twist g := by
  have h' : (d.twist g).Sees w := h
  have hs : (d.twist g).fly w = fun t => (d.fly w t).twist g := by
    refine eq_of_z_eq (continuous_fly h') ((continuous_twist _).comp (continuous_fly h))
      (fun t => ?_) (a := 0) ?_
    · rw [z_twist, z_fly h', z_fly h,z_twist]
    rw [fly_zero h', fly_zero h]
  exact congrFun hs 1

end

lemma eventually_sees : ∀ᶠ w in 𝓝 d.z, d.Sees w :=
  eventually_segment_subset p.safe_open d.sees_self

lemma go_go {s : Set ℂ} (hs : Convex ℝ s) (hs' : s ⊆ {v | Safe p v})
    (hd : d.z ∈ s) {u v} (hu : u ∈ s) (hv : v ∈ s) :
    (d.go u).go v = d.go v := by
  have sees (e : Dot p) (he : e.z ∈ s) (w : s) : e.Sees w :=
    (hs.segment_subset he w.prop).trans hs'
  have cont (e : Dot p) (he : e.z ∈ s) : Continuous (fun w : s => e.go w) :=
    continuous_iff_continuousAt.mpr fun w =>
      (continuousAt_go (sees e he w)).comp (f := fun w : s => (e,(w : ℂ)))
        (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
  have := isPreconnected_iff_preconnectedSpace.mp hs.isPreconnected
  have zu : (d.go u).z = u := z_go (sees d hd ⟨u,hu⟩)
  have he : (d.go u).z ∈ s := zu.symm ▸ hu
  refine congrFun (eq_of_z_eq (cont _ he) (cont _ hd) (fun w => ?_)
    (a := ⟨u,hu⟩) ?_) ⟨v,hv⟩
  · exact (z_go (sees _ he w)).trans (z_go (sees _ hd w)).symm
  · simpa only [zu] using go_self (d.go u)

end Dot

/-- All endpoints of an `ι`-product. -/
abbrev Site (p : Pole) (ι : Type) := Coord ι → Dot p
abbrev LoopFamily (p : Pole) (ι : Type) := Coord ι → Loop p

namespace Site

variable {p : Pole} {ι : Type}
variable (d e : Site p ι) (g h : LoopFamily p ι)

def z : Coord ι → ℂ := fun i => (d i).z

lemma safe (i) : Safe p (d.z i) := (d i).safe

@[fun_prop] lemma continuous_z : Continuous (z (p := p) (ι := ι)) :=
  continuous_pi fun i => Dot.continuous_z.comp (continuous_apply i)

@[simp] lemma z_one : z (1 : Site p ι) = 1 := funext fun _ => Dot.z_one

def twist : Site p ι := fun i => (d i).twist (g i)

@[simp] lemma z_twist : (d.twist g).z = d.z := rfl

@[simp] lemma twist_one : d.twist 1 = d := funext fun i => (d i).twist_one

lemma twist_mul : d.twist (g*h) = (d.twist g).twist h :=
  funext fun i => (d i).twist_mul _ _

@[fun_prop] lemma continuous_twist : Continuous (fun d => twist d g) :=
  continuous_pi fun i => (Dot.continuous_twist _).comp (continuous_apply i)

def deck (k : d.z = e.z) : LoopFamily p ι := fun i => (d i).deck (e i) (congrFun k i)

@[simp] lemma twist_deck (k : d.z = e.z) : d.twist (d.deck e k) = e :=
  funext fun i => (d i).twist_deck _ _

@[simp] lemma deck_twist : d.deck (d.twist g) rfl = g :=
  funext fun i => (d i).deck_twist _

def Sees (w : Coord ι → ℂ) : Prop := ∀ i, (d i).Sees (w i)
def go (w : Coord ι → ℂ) : Site p ι := fun i => (d i).go (w i)

@[simp] lemma sees_self : d.Sees d.z := fun i => (d i).sees_self

lemma eventually_sees [Finite ι] : ∀ᶠ w in 𝓝 d.z, d.Sees w :=
  eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
    ((d i).eventually_sees)

@[simp] lemma go_self : d.go d.z = d :=
  funext fun i => (d i).go_self

variable {d} {w : Coord ι → ℂ}

lemma z_go (hw : d.Sees w) : (d.go w).z = w :=
  funext fun i => Dot.z_go (hw i)

lemma go_twist (hw : d.Sees w) : (d.twist g).go w = (d.go w).twist g :=
  funext fun i => Dot.go_twist _ (hw i)

lemma continuousAt_go (hw : d.Sees w) :
    ContinuousAt (fun x : Site p ι × (Coord ι → ℂ) => x.1.go x.2) (d,w) :=
  continuousAt_pi.mpr fun i =>
    (Dot.continuousAt_go (hw i)).comp (f := fun x : Site p ι × (Coord ι → ℂ) =>
      (x.1 i,x.2 i)) (x := (d,w))
      (((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd)).continuousAt

end Site

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
