module
public import OAI.NumberTheory.ShaFiniteness.Initial.Venue

/-!
# Center projection from zone partition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open Obj NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {k : Sig G} {H : HX G k}
  {a b : k.Wire} {I : Type}

/-- Boolean coloring of zones, functorial on wire images. -/
structure Palette (H : HX G k) (I : Type) where
  pick (s : Set I) {a : k.Wire} : H.Zone a → H.Zone a
  union (s t) {a : k.Wire} (U : H.Zone a) : pick (s ∪ t) U = pick s U ⊔ pick t U
  univ {a : k.Wire} (U : H.Zone a) : pick Set.univ U = U
  disjoint (s) {a : k.Wire} (U : H.Zone a) : pick s U ⊓ pick sᶜ U = ⊥
  mono (s) {a : k.Wire} {U V : H.Zone a} : U ≤ V → pick s U ≤ pick s V
  sends (s) {a b : k.Wire} (U : H.Zone a) (f : k.Arr a b) :
    (pick s U).image f ≤ pick s (U.image f)

namespace Palette
variable (p : Palette H I) (s : Set I) {X Y : H.Obj} {o : Obs G}

lemma split (U : H.Zone a) : p.pick s U ⊔ p.pick sᶜ U = U := by
  rw [← p.union, Set.union_compl_self, p.univ]

lemma pick_le (U : H.Zone a) : p.pick s U ≤ U :=
  le_sup_left.trans (p.split s U).le

lemma dim (U : H.Zone a) : (p.pick s U).dim + (p.pick sᶜ U).dim = U.dim := by
  rw [← Zone.dim_inf_add_sup, p.disjoint, p.split, Zone.dim_bot, zero_add]

lemma small (U : H.Zone a) {s t} (h : s ⊆ t) : p.pick s U ≤ p.pick t U := by
  have e := p.union s t U
  rw [Set.union_eq_right.mpr h] at e
  exact le_sup_left.trans e.ge

lemma pick_inf {U V : H.Zone a} (h : V ≤ U) : p.pick s U ⊓ V = p.pick s V := by
  have e : p.pick sᶜ V ⊓ p.pick s U = ⊥ :=
    bot_unique <| (inf_le_inf_right _ (p.mono _ h)).trans (by rw [inf_comm, p.disjoint])
  nth_rw 1 [← p.split s V]
  rw [inf_comm, sup_inf_assoc_of_le _ (p.mono _ h), e, sup_bot_eq]

def part (U : X.Sub) : X.Sub where
  zone := p.pick s U.zone ⊔ X.den
  lo := le_sup_right
  hi := sup_le ((p.pick_le s _).trans U.hi) X.le

@[simp] lemma part_zone (U : X.Sub) :
    (p.part s U).zone = p.pick s U.zone ⊔ X.den := rfl

lemma part_le (U : X.Sub) : p.part s U ≤ U :=
  Sub.zone_le.mp (sup_le (p.pick_le s _) U.lo)

lemma part_mono {U V : X.Sub} (h : U ≤ V) : p.part s U ≤ p.part s V :=
  Sub.zone_le.mp (sup_le_sup (p.mono s (Sub.zone_le.mpr h)) le_rfl)

lemma part_univ (U : X.Sub) : p.part Set.univ U = U := by
  apply Sub.zone_injective; rw [part_zone, p.univ, sup_eq_left.mpr U.lo]

lemma part_union (t) (U : X.Sub) : p.part (s ∪ t) U = p.part s U ⊔ p.part t U := by
  apply Sub.zone_injective
  rw [Sub.zone_sup,part_zone, p.union, part_zone, part_zone]
  conv_lhs => enter [2]; rw [← sup_idem X.den]
  ac_rfl

lemma part_split (U : X.Sub) : p.part s U ⊔ p.part sᶜ U = U := by
  rw [← part_union, Set.union_compl_self, part_univ]

lemma part_dim (U : X.Sub) :
    (p.part s U).dim = (p.pick s U.zone).dim - (p.pick s X.den).dim := by
  rw [Sub.dim, part_zone]
  have h := Zone.dim_inf_add_sup (p.pick s U.zone) X.den
  rw [p.pick_inf s U.lo] at h
  linarith

lemma part_disjoint (U : X.Sub) : p.part s U ⊓ p.part sᶜ U = ⊥ := by
  have h := Sub.dim_inf_add_sup (p.part s U) (p.part sᶜ U)
  rw [part_split, part_dim, part_dim, show U.dim = U.zone.dim - X.den.dim from rfl] at h
  apply Sub.dim_eq_zero.mp
  linarith [p.dim s U.zone, p.dim s X.den]

def projGraph (X : H.Obj) : (X ×ₕ X).Sub :=
  (Hom.snd ..).preimage (p.part s ⊤) ⊓ (Hom.fst .. - Hom.snd ..).preimage (p.part sᶜ ⊤)

lemma pair_mem {x y : X.El o} : x.pair y ∈ₕ p.projGraph s X ↔
    y ∈ₕ p.part s ⊤ ∧ (x-y) ∈ₕ p.part sᶜ ⊤ := by simp [projGraph, hx_mem]

def proj (X : H.Obj) : X ⟶ₕ X where
  graph := p.projGraph s X
  isGraph := by
    constructor
    · intro x
      obtain ⟨y,hy,z,hz,rfl⟩ := Sub.mem_sup.mp <|
        (p.part_split s ⊤).symm.le (Sub.mem_top (x:=x))
      exact ⟨y, (p.pair_mem s).mpr ⟨hy, by simpa using hz⟩⟩
    · intro x y z hy hz
      rw [p.pair_mem] at hy hz
      rw [← sub_eq_zero, ← Sub.mem_bot, ← p.part_disjoint s ⊤]
      exact Sub.mem_inf.mpr ⟨Sub.sub_mem _ hy.1 hz.1, by simpa using Sub.sub_mem _ hz.2 hy.2⟩

lemma proj_eq {x y : X.El o} : p.proj s X x = y ↔
    y ∈ₕ p.part s ⊤ ∧ (x-y) ∈ₕ p.part sᶜ ⊤ :=
  Hom.pair_mem_graph.symm.trans (p.pair_mem s)

lemma proj_mem (x : X.El o) : p.proj s X x ∈ₕ p.part s ⊤ := ((p.proj_eq s).mp rfl).1

lemma sub_mem (x : X.El o) : (x - p.proj s X x) ∈ₕ p.part sᶜ ⊤ := ((p.proj_eq s).mp rfl).2

lemma proj_of {x : X.El o} (hx : x ∈ₕ p.part s ⊤) : p.proj s X x = x :=
  (p.proj_eq s).mpr ⟨hx,by simp⟩

lemma proj_off {x : X.El o} (hx : x ∈ₕ p.part sᶜ ⊤) : p.proj s X x = 0 :=
  (p.proj_eq s).mpr (by simp [hx])

lemma image_proj (U : X.Sub) : (p.proj s X).image U = p.part s U := by
  apply le_antisymm
  · intro o x hx
    obtain ⟨x,h,rfl⟩ := Hom.mem_image.mp hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Sub.mem_sup.mp ((p.part_split s U).ge h)
    rw [Hom.apply_add, p.proj_of s (p.part_mono s le_top hy), p.proj_off s (p.part_mono _ le_top hz),
      add_zero]
    exact hy
  · intro o x hx
    exact Hom.mem_image.mpr ⟨x,p.part_le s U hx,p.proj_of s (p.part_mono s le_top hx)⟩

lemma desc {f : k.Arr X.wire Y.wire} (h : Descends X Y f) {x : X.El o}
    (hx : x ∈ₕ p.part s ⊤) : h.hom x ∈ₕ p.part s ⊤ := by
  induction x using El.ind with | view i hi => ?_
  rw [Sub.view_mem] at hx
  rw [Descends.hom_view, Sub.view_mem]
  obtain ⟨j,hj,l,hl,rfl⟩ := Zone.mem_sup.mp hx
  rw [HX.act_add]
  have le : X.num.image f ≤ Y.num := by
    intro o x hx
    obtain ⟨a,ha,rfl⟩ := Zone.mem_image.mp hx
    exact h.num ha
  exact Zone.mem_sup.mpr ⟨_,p.mono _ le (p.sends s _ _ (Zone.mem_image.mpr ⟨_,hj,rfl⟩)),
    _,h.den hl,rfl⟩

lemma desc_proj {f : k.Arr X.wire Y.wire} (h : Descends X Y f) (x : X.El o) :
    p.proj s Y (h.hom x) = h.hom (p.proj s X x) := by
  rw [proj_eq, ← Hom.apply_sub]
  exact ⟨p.desc s h (p.proj_mem ..), p.desc _ h (p.sub_mem ..)⟩

lemma natural_apply (f : X ⟶ₕ Y) (x : X.El o) :
    p.proj s Y (f x) = f (p.proj s X x) := by
  have le := p.part_le s f.graph
  rw [← image_proj] at le
  have e := Hom.mem_graph.mp (le (Hom.mem_image.mpr ⟨x.pair (f x),by simp,rfl⟩))
  have l : p.proj s X ((Hom.fst X Y) (x.pair (f x))) = _ :=
    p.desc_proj s (Descends.fst ..) _
  have r : p.proj s Y ((Hom.snd X Y) (x.pair (f x))) = _ :=
    p.desc_proj s (Descends.snd ..) _
  change _ = Hom.fst X Y _ at l
  change _ = Hom.snd X Y _ at r
  simp only [Hom.fst_apply, Hom.snd_apply, El.fst_pair, El.snd_pair] at l r
  rw [l, r]; exact e.symm

lemma part_sub (U : X.Sub) {s t} (h : s ⊆ t) : p.part s U ≤ p.part t U :=
  Sub.zone_le.mp (sup_le_sup (p.small _ h) le_rfl)

lemma proj_univ : p.proj Set.univ X = .id X := by
  ext x; rw [Hom.id_apply]; exact p.proj_of _ (by simp [part_univ])

lemma proj_empty : p.proj ∅ X = 0 := by
  ext x; rw [Hom.zero_apply]; exact p.proj_off _ (by simp [part_univ])

lemma proj_union {s t} (h : Disjoint s t) :
    p.proj (s ∪ t) X = p.proj s X + p.proj t X := by
  ext x
  obtain ⟨y, hy,z,hz,rfl⟩ := Sub.mem_sup.mp ((p.part_split (s ∪ t) ⊤).ge (Sub.mem_top (x:=x)))
  rw [Hom.apply_add, p.proj_of _ hy, p.proj_off _ hz, add_zero, Hom.add_apply, Hom.apply_add,
    Hom.apply_add, p.proj_off s (p.part_sub _ (Set.compl_subset_compl.mpr Set.subset_union_left) hz),
    p.proj_off t (p.part_sub _ (Set.compl_subset_compl.mpr Set.subset_union_right) hz),
    add_zero, add_zero]
  rw [part_union] at hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Sub.mem_sup.mp hy
  rw [Hom.apply_add, Hom.apply_add, p.proj_of _ ha, p.proj_of _ hb,
    p.proj_off t (p.part_sub _ h.subset_compl_right ha),
    p.proj_off s (p.part_sub _ h.subset_compl_left hb),
    add_zero, zero_add]

lemma proj_fin (F : Finset I) : p.proj F X = ∑ i ∈ F, p.proj {i} X := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [proj_empty]
  | insert i F h ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, p.proj_union (by simpa using h),
      Finset.sum_insert h, ih]

abbrev panels : OAI.NumberTheory.ShaFiniteness.Panels H I where
  proj i := p.proj {i}
  natural _ _ _ _ := Hom.ext (fun x => by simp [natural_apply])
  idem i X := Hom.ext (fun x => by rw [Hom.comp_apply]; exact p.proj_of _ (p.proj_mem _ _))
  orthog h X := Hom.ext (fun x => by
    rw [Hom.comp_apply, Hom.zero_apply]
    exact p.proj_off _ (p.part_sub _ (by simpa using h) (p.proj_mem _ _)))
  total X := by rw [← proj_fin, Finset.coe_univ, proj_univ]

end Palette
end OAI.NumberTheory.RankCircuits.HX
