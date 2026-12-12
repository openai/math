module

import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

public import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic
public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.UrysohnsLemma

/-!
# A support cutoff argument for derived relative comparison

If the comparison defect has acyclic total cohomology and, over an open,
is supported on a countable subset, then it vanishes on that open.

Intuition: given a germ of cycle, choose a small closed neighbourhood
with frontier disjoint from that countable set. We can subtract a coboundary
to arrange that the cycle vanishes along the frontier, and so cut it off to
a global cycle — which of course has to be exact.

We will apply this to a comparison over a compactified curve base, where
away from infinity we already know comparison over the complement of a
countable set.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open Set Filter Topology CxSh Sheets

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

variable {A : CxSh (TopSite X)}

/-- Correct a cochain to be zero along a closed set. -/
lemma clearBoundary
    (hs : A.Soft) (hb : A.BoundedBelow)
    {F : Set X} (hf : IsClosed F)
    (hv : ∀ x ∈ F, (A.stalk x).Acyclic)
    {i : ℤ} (s : A.globalCx.E i)
    (hc : ∀ x ∈ F, (A.stalk x).Cycle ((A.gEval x).f i s)) :
    ∃ t, A.globalCx.Bdry (s - t) ∧
      ∀ x ∈ F, (A.gEval x).f i t = 0 := by
  have := isCompact_iff_compactSpace.mp hf.isCompact
  let R := (TopSite.subtype F).pullCx A
  have hr : R.Soft := fun j => Sheets.Soft.pull _ (hs j) hf.isClosedEmbedding_subtypeVal
  have h0 := hr.patchable.global_acyclic .closed (hb.pullCx _) (fun x => hv _ x.property)
  let r := ((TopSite.subtype F).pullCxArrow A).global.f i s
  obtain ⟨p, hp⟩ := (Cx.exact_iff.mp (h0 i) r
    (section_ext fun x _ => hc x x.property)).exists_d_eq (sub_add_cancel i 1)
  obtain ⟨z,hz,hz'⟩ := hs _ hf (global_gEval p)
  let d := A.globalCx.d (sub_add_cancel i 1) (mkGlobal _ z hz)
  refine ⟨s - d, by rw [sub_sub_cancel]; exact Cx.bdry_d _ _, ?_⟩
  intro x hx
  rw [map_sub, sub_eq_zero]
  change _ = (A.stalk x).d (sub_add_cancel i 1) (z x)
  have h := hz' ⟨x,hx⟩
  simp only at h
  rw [h]
  exact congrArg ((R.gEval ⟨x,hx⟩).f i) hp.symm

lemma softCutoff
    (hs : A.Soft) (hb : A.BoundedBelow)
    (hg : A.globalCx.Acyclic)
    {x : X} {U E : Set X} (hu : U ∈ 𝓝 x) (he : E.Countable)
    (hv : ∀ y ∈ U, y ∉ E → (A.stalk y).Acyclic) :
    (A.stalk x).Acyclic := by
  intro i; apply Cx.exact_iff.mpr
  intro v hvx
  obtain ⟨s,rfl⟩ := hs.gEval_surjective x i v
  have hsx : ∀ᶠ y in 𝓝 x, (A.stalk y).Cycle ((A.gEval y).f i s) :=
    ((global_gEval (A.globalCx.d rfl s)).regAt x).eventuallyEq
      ((global_zero _).regAt x) hvx
  obtain ⟨V,hV,hV',hx⟩ := mem_nhds_iff.mp (inter_mem hu hsx)
  obtain ⟨f,h0,h1,-⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton hV'.isClosed_compl (disjoint_singleton_left.mpr (not_not.mpr hx))
  obtain ⟨r,⟨hr,hr'⟩,hrE⟩ := ((he.image f).dense_compl ℝ).inter_open_nonempty _
    isOpen_Ioo (nonempty_Ioo.mpr (show (0 : ℝ) < 1 by norm_num))
  have hx' : f x ≤ r := le_trans (h0 rfl).le hr.le
  have hsub (y : X) (hy : f y ≤ r) : y ∈ V := by
    by_contra h
    exact hr'.not_ge ((h1 h).symm.le.trans hy)
  obtain ⟨t,hd,ht⟩ := clearBoundary hs hb
    (isClosed_eq f.continuous (continuous_const (y := r)))
    (fun y e => hv y (hV (hsub y (le_of_eq e))).1 (fun h => hrE ⟨y,h,e⟩))
    s (fun y e => (hV (hsub y (le_of_eq e))).2)
  let z (y : X) := if f y ≤ r then (A.gEval y).f i t else 0
  have hz : (A.sheets i).Global z := by
    rw [global_iff_continuous]
    exact (Continuous.if_le
      (global_iff_continuous.mp (global_gEval t))
      (global_iff_continuous.mp (global_zero _))
      f.continuous continuous_const (fun y e => by rw [ht y e]; rfl)).congr
        (fun y => by dsimp [z]; split <;> rfl)
  have hc : A.globalCx.Cycle (mkGlobal _ z hz) := by
    refine section_ext fun y _ => ?_
    change (A.stalk y).Cycle (z y)
    dsimp [z]
    split
    · rename_i h
      have hh := (hd.map (A.gEval y)).cycle
      rw [map_sub] at hh
      rw [← sub_sub_cancel ((A.gEval y).f i s) ((A.gEval y).f i t)]
      exact Cx.Cycle.sub (hV (hsub y h)).2 hh
    · exact Cx.cycle_zero
  have hz0 : (A.stalk x).Bdry (z x) := (Cx.exact_iff.mp (hg i) _ hc).map (A.gEval x)
  simpa only [map_sub,z,ite_eq_left hx',sub_add_cancel] using (hd.map (A.gEval x)).add hz0

lemma qisoCutoff {B : CxSh (TopSite X)}
    (ha : A.BoundedBelow) (hb : B.BoundedBelow)
    (u : A.Hom B) (hg : u.rg.Qiso)
    {x : X} {U E : Set X} (hu : U ∈ 𝓝 x) (he : E.Countable)
    (hv : ∀ y ∈ U, y ∉ E → (u.app y).Qiso) :
    (u.app x).Qiso := by
  have h (y : X) : ((fiber u.god).stalk y).Acyclic ↔ (u.app y).Qiso :=
    Cx.fiber.acyclic_iff.trans (Cx.Hom.qiso_iff_across
      (congrArg (fun v => v.app y) u.augment)
      (A.augment_qiso ha y) (B.augment_qiso hb y)).symm
  exact (h x).mp (softCutoff
    ((A.patchable_god .closed).fiber (B.patchable_god .closed) _)
    (ha.god.fiber hb.god)
    (fiber.acyclic_section_iff.mpr hg) hu he
    (fun y hy hn => (h y).mpr (hv y hy hn)))

end

/-! ### Diagram chase

Specialize to constant coefficients. Use `_` morphisms with equalities to
avoid transporting proofs along analytification identities.
-/

abbrev Coeff (m : ℕ) (X : Site) := CxSh.const X (Cx.single 0 (ZMod m))

lemma bounded (m : ℕ) (X : Site) : (Coeff m X).BoundedBelow :=
  ⟨0,fun _ => Cx.single.isGE⟩

variable {X : Site} {Y : Site} {X' : Site} {Y' : Site}
variable {j : Geom X' X} {g : Geom X' Y'} {f : Geom X Y} {i : Geom Y' Y}

abbrev restrict (m : ℕ) (j : Geom X' X) : (Coeff m X).Arrow (Coeff m X') :=
  .const j (.id _)

abbrev bc (m : ℕ) (h : i.comp g = f.comp j) :
    (f.Rpush (Coeff m X)).Arrow (g.Rpush (Coeff m X')) :=
  (restrict m j).Rpush _ _ _ h

def Sound (m : ℕ) (h : i.comp g = f.comp j) (p : Y'.pt) : Prop :=
  ((bc m h).app p).Qiso

lemma sound_iff (m : ℕ) (h : i.comp g = f.comp j) :
    (∀ p, Sound m h p) ↔ Geom.BaseChange h (Coeff m X) :=
  (Geom.BaseChange.iff_arrow h (restrict m j) rfl (fun _ _ => Function.bijective_id)).symm

namespace Sound

variable {m : ℕ}

lemma vertical
    {g' : Geom X' Y'} {f' : Geom X Y}
    {h : i.comp g = f.comp j} {h' : i.comp g' = f'.comp j} {p : Y'.pt}
    (eg : g = g') (ef : f = f') :
    Sound m h p ↔ Sound m h' p := by subst_vars; rfl

lemma horizontal
    {j' : Geom X' X} {i' : Geom Y' Y}
    {h : i.comp g = f.comp j} {h' : i'.comp g = f.comp j'} {p : Y'.pt}
    (ej : j = j') (ei : i = i') :
    Sound m h p ↔ Sound m h' p := by subst_vars; rfl

section horiz

open Geom.BaseChange

variable {X'' : Site} {Y'' : Site}
variable {f'' : Geom X'' Y''} {k : Geom X'' X'} {l : Geom Y'' Y'}

lemma paste_iff (h : i.comp g = f.comp j) (h' : l.comp f'' = g.comp k) (p : Y''.pt) :
    Sound m (paste_horiz h h') p ↔ (((bc m h').comp (bc m h)).app p).Qiso := by
  unfold Sound bc
  rw [Arrow.Rpush_comp]
  rw [← Arrow.Rpush_congr
    (show restrict m (j.comp k) = (restrict m k).comp (restrict m j) from rfl)
    rfl (paste_horiz h h') _]

variable {h : i.comp g = f.comp j} {h' : l.comp f'' = g.comp k} {p : Y''.pt}

lemma cancelRight (H : Sound m h (l p)) :
    Sound m (paste_horiz h h') p ↔ Sound m h' p := by
  rw [paste_iff h h']
  exact ⟨Cx.Hom.Qiso.cancel_right H,fun u => Cx.Hom.Qiso.comp u H⟩

lemma cancelLeft (H' : Sound m h' p) :
    Sound m (paste_horiz h h') p ↔ Sound m h (l p) := by
  rw [paste_iff h h']
  exact ⟨Cx.Hom.Qiso.cancel_left H',Cx.Hom.Qiso.comp H'⟩

end horiz

lemma rg_aux
    {A : CxSh Y} {B : CxSh Y'} (v : A.Arrow B)
    {Z : Site} {Z' : Site} {l : Geom Z' Z} {a : Geom Y Z} {b : Geom Y' Z'}
    (k : l.comp b = a.comp v.base)
    (hp : (v.Rpush _ _ _ k).Qiso)
    (lower : Geom.BaseChange k A) {z : Z'.pt} (hz : Z'.IsCenter z) :
    v.hom.rg.Qiso := by
  rw [← Arrow.Rpush_hom] at hp
  have hq := Arrow.Qiso.cancel_right lower hp
  exact (Cx.Hom.qiso_iff_across (v.hom.toStalk b z).symm
    (b.toStalk_qiso _ hz) (b.toStalk_qiso _ hz)).mpr (hq z)

/-- In
```
  X'   ->   X
  |         |
  Y'   ->   Y
  |         |
  Z'   ->   Z
```
suppose the outer and lower squares are good. If `Z'` has a center,
the upper square is good after total cohomology on `Y'`. -/
lemma rg
    {Z : Site} {Z' : Site} {l : Geom Z' Z} {a : Geom Y Z} {b : Geom Y' Z'}
    (h : i.comp g = f.comp j) (k : l.comp b = a.comp i)
    (outer : ∀ p, Sound m (Geom.BaseChange.paste_vert h k) p)
    (lower : Geom.BaseChange k (f.Rpush (Coeff m X)))
    {z : Z'.pt} (hz : Z'.IsCenter z) :
    (bc m h).hom.rg.Qiso := by
  have hp : ((bc m h).Rpush _ _ _ k).Qiso :=
    (Arrow.qiso_iff_across ((restrict m j).composeR h k)
      (f.composeR_qiso a (bounded ..)) (g.composeR_qiso b (bounded ..))).mp outer
  exact rg_aux (bc m h) k hp lower hz

lemma cutoff
    {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {u : Geom (TopSite P) Y} {v : Geom X' (TopSite P)}
    (h : u.comp v = f.comp j)
    (hg : (bc m h).hom.rg.Qiso)
    {x : P} {U E : Set P} (hu : U ∈ 𝓝 x) (he : E.Countable)
    (hv : ∀ y ∈ U, y ∉ E → Sound m h y) :
    Sound m h x :=
  qisoCutoff (((bounded ..).Rpush _).pullCx _)
    ((bounded ..).Rpush _) _ hg hu he hv

end Sound

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
