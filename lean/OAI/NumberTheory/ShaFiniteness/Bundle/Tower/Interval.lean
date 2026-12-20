module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Idx

/-!
# Tower maps on subobjects, quotients and intervals

These are tower analogues of `Bundle.Stage.Sub`. Tower intervals require
the denominator is a subobject of the numerator.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Tower

open Stage Obj Filter

variable {H : Stage} {M : H.Motion} {T S R : Tower M}

namespace Hom

/-- Factor through a subobject. -/
def restrict (f : T ⟶ₜ S) (V : S.Sub) (h : ∀ x, f x ∈ V) : T ⟶ₜ V.sub where
  toAdd := f.toAdd.codRestrict V.sg h
  rolls s x := Subtype.ext (f.map_roll s x)
  safe := by
    intro a
    filter_upwards [f.safe a] with c hc d
    filter_upwards [hc d] with b hb
    obtain ⟨g,hg⟩ := hb
    have hr : g.range ≤ V.piece c d := by
      intro y hy
      obtain ⟨x,rfl⟩ := Obj.Hom.mem_range.mp hy
      obtain ⟨x,rfl⟩ := T.surj a b x
      obtain ⟨_,he⟩ := hg x
      exact Sub.mem_piece.mpr ⟨_,h x,he.symm⟩
    refine ⟨g.restrict _ hr, fun x => ?_⟩
    obtain ⟨hx,he⟩ := hg x
    exact ⟨hx, Subtype.ext he⟩

@[simp] theorem incl_restrict (f : T ⟶ₜ S) (V : S.Sub) (h : ∀ x, f x ∈ V) (x) :
    V.incl (f.restrict V h x) = f x := rfl


/-- Factor through a quotient. -/
def descend (f : T ⟶ₜ S) (U : T.Sub) (h : ∀ x ∈ U, f x = 0) : U.quot ⟶ₜ S where
  toAdd := QuotientAddGroup.lift U.sg f.toAdd (fun _ hx => h _ hx)
  rolls s x := by
    obtain ⟨x,rfl⟩ := U.proj_surjective x
    exact f.map_roll s x
  safe := by
    intro a
    filter_upwards [f.safe a] with c hc d
    filter_upwards [hc d] with b hb
    obtain ⟨g,hg⟩ := hb
    have hk : U.piece a b ≤ g.ker := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Sub.mem_piece.mp hy
      obtain ⟨_,he⟩ := hg x
      rw [Obj.Hom.mem_ker, he, S.see_eq_zero]
      change f x ∈ _
      rw [h _ hx]
      exact (S.suf d).zero_mem
    refine ⟨g.descend _ hk, fun x => ?_⟩
    obtain ⟨x,rfl⟩ := U.qmap_surj x
    obtain ⟨hx,he⟩ := hg x
    refine ⟨hx, ?_⟩
    change g.descend _ hk (U.qsee a b (U.qmap a x)) = _
    rw [U.qsee_qmap, Obj.Hom.descend_proj]
    exact he

@[simp] theorem descend_proj (f : T ⟶ₜ S) (U : T.Sub) (h : ∀ x ∈ U, f x = 0) (x) :
    f.descend U h (U.proj x) = f x := rfl


variable (f : T ⟶ₜ S) (U : T.Sub) (V : S.Sub) (h : f.Carries U V)
include h

def subMap : U.sub ⟶ₜ V.sub :=
  (f.comp U.incl).restrict V fun x => h x.property

@[simp] theorem incl_subMap (x) : V.incl (f.subMap U V h x) = f (U.incl x) := rfl

def quotMap : U.quot ⟶ₜ V.quot :=
  (V.proj.comp f).descend U fun _ hx => (V.proj_eq_zero _).mpr (h hx)

@[simp] theorem quotMap_proj (x) : f.quotMap U V h (U.proj x) = V.proj (f x) := rfl

variable {f U V}

theorem Sends.subMap {L K} (hs : f.Sends L K) :
    (f.subMap U V h).Sends (U.subLat L) (V.subLat K) := fun _ hx => hs hx

theorem Sends.quotMap {L K} (hs : f.Sends L K) :
    (f.quotMap U V h).Sends (U.quotLat L) (V.quotLat K) := by
  intro x hx
  obtain ⟨x,hx',rfl⟩ := U.mem_quotLat.mp hx
  exact V.mem_quotLat.mpr ⟨_,hs hx',rfl⟩

theorem Carries.subMap {U' V'} (hs : f.Carries U' V') (u : U' ≤ U) (v : V' ≤ V) :
    (f.subMap U V h).Carries (U.subSub U' u) (V.subSub V' v) :=
  fun _ hx => hs hx


theorem Carries.quotMap {U' V'} (hs : f.Carries U' V') (u : U ≤ U') (v : V ≤ V') :
    (f.quotMap U V h).Carries (U.quotSub U' u) (V.quotSub V' v) := by
  intro x hx
  obtain ⟨x,rfl⟩ := U.proj_surjective x
  rw [quotMap_proj, Sub.proj_mem_quotSub]
  exact hs (U.proj_mem_quotSub.mp hx)

end Hom

namespace Sub

theorem quotSub_mono (U : T.Sub) {V W} (v : U ≤ V) (w : U ≤ W) (h : V ≤ W) :
    U.quotSub V v ≤ U.quotSub W w :=
  AddSubgroup.map_mono h

variable (D N : T.Sub) (h : D ≤ N)

abbrev interval : Tower M := (D.quotSub N h).sub

def intervalLat (L : T.Lat) : (D.interval N h).Lat :=
  (D.quotSub N h).subLat (D.quotLat L)

def intervalSub (U : T.Sub) (hd : D ≤ U) (hn : U ≤ N) : (D.interval N h).Sub :=
  (D.quotSub N h).subSub (D.quotSub U hd) (D.quotSub_mono _ _ hn)

theorem intervalLat_mono : Monotone (D.intervalLat N h) :=
  (D.quotSub N h).subLat_mono.comp D.quotLat_mono

theorem intervalLat_down (L : T.Lat) (s) :
    D.intervalLat N h (L.down s) = (D.intervalLat N h L).down s := by
  rw [intervalLat, quotLat_down, subLat_down]; rfl

def cls : N.sub ⟶ₜ D.interval N h :=
  D.proj.subMap N (D.quotSub N h) (fun _ hx => D.proj_mem_quotSub.mpr hx)


@[simp] theorem incl_cls (x) :
    (D.quotSub N h).incl (D.cls N h x) = D.proj (N.incl x) := rfl

@[simp] theorem cls_eq_zero (x) : D.cls N h x = 0 ↔ N.incl x ∈ D := by
  rw [Subtype.ext_iff]; exact D.proj_eq_zero _

theorem cls_surjective : Function.Surjective (D.cls N h) := by
  intro y
  obtain ⟨x,hx⟩ := D.proj_surjective y.val
  have hxN : x ∈ N := (D.proj_mem_quotSub (h := h)).mp (hx.symm ▸ y.property)
  exact ⟨⟨x,hxN⟩,Subtype.ext hx⟩

theorem mem_intervalLat (L) (y) : y ∈ D.intervalLat N h L ↔
    ∃ x ∈ N.subLat L, D.cls N h x = y := by
  rw [intervalLat, mem_subLat, mem_quotLat]
  constructor
  · rintro ⟨x,hx,e⟩
    have hxN : x ∈ N := (D.proj_mem_quotSub (h := h)).mp
      (by rw [e]; exact y.property)
    exact ⟨⟨x,hxN⟩,hx,Subtype.ext e⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨N.incl x,hx,rfl⟩

@[simp] theorem cls_mem_intervalSub {U hd hn} (x) :
    D.cls N h x ∈ D.intervalSub N h U hd hn ↔ N.incl x ∈ U :=
  D.proj_mem_quotSub (h := hd)

theorem rank_interval : (D.interval N h).rank = N.rank - D.rank :=
  D.rank_quotSub h


theorem idx_intervalLat (L K) :
    (D.intervalLat N h L).idx (D.intervalLat N h K) = N.idx L K - D.idx L K := by
  rw [intervalLat, intervalLat, idx_subLat, idx_quotSub]

variable (U : T.Sub) (hd : D ≤ U) (hn : U ≤ N)

theorem rank_intervalSub :
    (D.intervalSub N h U hd hn).rank = U.rank - D.rank := by
  rw [intervalSub, rank_subSub, rank_quotSub]

theorem idx_intervalSub (L K) :
    (D.intervalSub N h U hd hn).idx (D.intervalLat N h L) (D.intervalLat N h K) =
    U.idx L K - D.idx L K := by
  rw [intervalSub, intervalLat, intervalLat, idx_subSub, idx_quotSub]

end Sub

namespace Hom
variable (f : T ⟶ₜ S) (D N : T.Sub) (h : D ≤ N) (E P : S.Sub) (k : E ≤ P)
  (hd : f.Carries D E) (hn : f.Carries N P)

def intervalMap : D.interval N h ⟶ₜ E.interval P k :=
  (f.quotMap _ _ hd).subMap _ _ (hd.quotMap hn h k)

@[simp] theorem intervalMap_cls (x) :
    f.intervalMap D N h E P k hd hn (D.cls N h x) = E.cls P k (f.subMap N P hn x) := rfl

variable {f D N E P}

theorem Sends.intervalMap {L K} (hs : f.Sends L K) :
    (f.intervalMap D N h E P k hd hn).Sends (D.intervalLat N h L) (E.intervalLat P k K) :=
  (hs.quotMap hd).subMap _


theorem Carries.intervalMap {U V} (hs : f.Carries U V) {hu : D ≤ U} {hu' : U ≤ N}
    {hv : E ≤ V} {hv' : V ≤ P} :
    (f.intervalMap D N h E P k hd hn).Carries (D.intervalSub N h U hu hu')
      (E.intervalSub P k V hv hv') :=
  (hd.quotMap hn h k).subMap (hd.quotMap hs hu hv) _ _

end Hom
end OAI.NumberTheory.ShaFiniteness.Tower
