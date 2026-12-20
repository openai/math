module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Prod

/-! Links on subobjects, quotients and intervals. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal.Link
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z : ObFam C} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

section
variable (U : X.Cuts) (u : x.Cut)

theorem exists_sub (hu : l.cut U = u) :
    ∃ k : P.Link (fun i => (U i).sub) u.sub, k.map l (fun i => (U i).incl) = u.incl := by
  have hb : s.Fits (fun i => (U i).sub) :=
    (l.reads_len U).bound.congr fun i => (U i).vol_sub.symm
  obtain ⟨z, ⟨k⟩⟩ := P.has hb
  let f := k.map l (fun i => (U i).incl)
  have hr : f.range = u := by simpa [f, ← cut_range] using hu
  let e : z ≅ₒ u.sub := {
    hom := f.restrict u hr.le
    bijective := by
      constructor
      · intro a b h
        exact k.injective l (fun i => (U i).incl_injective) (congrArg u.incl h)
      · intro a
        obtain ⟨b,hb⟩ := Hom.mem_range.mp (hr.ge (u.incl_mem a))
        exact ⟨b, u.incl_injective hb⟩
  }
  refine ⟨k.relink e, ?_⟩
  ext a
  obtain ⟨b,rfl⟩ := e.surjective a
  exact k.map_from_relink_apply ..

def sub (hu : l.cut U = u) : P.Link (fun i => (U i).sub) u.sub :=
  (l.exists_sub U u hu).choose

@[simp] theorem map_incl (hu) :
    (l.sub U u hu).map l (fun i => (U i).incl) = u.incl :=
  (l.exists_sub U u hu).choose_spec

theorem exists_quot (hu : l.cut U = u) :
    ∃ k : P.Link (fun i => (U i).quot) u.quot, l.map k (fun i => (U i).proj) = u.proj := by
  have hb : s.Fits (fun i => (U i).quot) :=
    (l.bound.sub (l.reads_len U).bound).congr fun i => (U i).vol_quot.symm
  obtain ⟨z, ⟨k⟩⟩ := P.has hb
  let f := l.map k (fun i => (U i).proj)
  have hk : f.ker = u := by simpa [f, ← cut_ker] using hu
  let e : u.quot ≅ₒ z := {
    hom := f.descend u hk.ge
    bijective := by
      constructor
      · intro a b h
        obtain ⟨a,rfl⟩ := u.proj_surjective a
        obtain ⟨b,rfl⟩ := u.proj_surjective b
        apply (u.proj_eq_proj _ _).mpr
        rw [← hk, Hom.mem_ker, _root_.map_sub, sub_eq_zero]
        exact h
      · intro a
        obtain ⟨b,hb⟩ := l.surjective k (fun i => (U i).proj_surjective) a
        exact ⟨u.proj b, hb⟩
  }
  refine ⟨k.relink e.symm, ?_⟩
  rw [relink_map]
  ext a
  exact e.symm_apply_apply (u.proj a)

def quot (hu : l.cut U = u) : P.Link (fun i => (U i).quot) u.quot :=
  (l.exists_quot U u hu).choose

@[simp] theorem map_proj (hu) :
    l.map (l.quot U u hu) (fun i => (U i).proj) = u.proj :=
  (l.exists_quot U u hu).choose_spec

end

theorem sends (f : X.Arrow Y) {U : X.Cuts} {V : Y.Cuts} {u v}
    (hu : l.cut U = u) (hv : m.cut V = v) (h : ∀ i, (f i).map (U i) ≤ V i) :
    (l.map m f).map u ≤ v := by
  rw [← hu, ← hv, ← cut_map]; exact m.cut_mono h

section

variable (f : X.Arrow Y) (U : X.Cuts) (V : Y.Cuts) (u : x.Cut) (v : y.Cut)

theorem map_subMap (hu hv) (h : ∀ i, (f i).map (U i) ≤ V i) :
    (l.sub U u hu).map (m.sub V v hv) (fun i => (f i).subMap _ _ (h i)) =
      (l.map m f).subMap u v (l.sends m f hu hv h) := by
  ext a
  apply v.incl_injective
  rw [Hom.incl_subMap, ← m.map_incl _ _ hv, ← l.map_incl _ _ hu, ← map_comp_apply,
      ← map_comp_apply]; rfl

theorem map_quotMap (hu hv) (h : ∀ i, (f i).map (U i) ≤ V i) :
    (l.quot U u hu).map (m.quot V v hv) (fun i => (f i).quotMap _ _ (h i)) =
      (l.map m f).quotMap u v (l.sends m f hu hv h) := by
  ext a
  obtain ⟨a,rfl⟩ := u.proj_surjective a
  rw [Hom.quotMap_proj, ← m.map_proj _ _ hv, ← l.map_proj _ _ hu, ← map_comp_apply,
      ← map_comp_apply]; rfl

end

section

variable (A N : X.Cuts) (a n : x.Cut)

theorem cut_proj_map (ha) (hn : l.cut N = n) :
    (l.quot A a ha).cut (fun i => (A i).proj.map (N i)) = a.proj.map n := by
  rw [l.cut_map, map_proj, hn]

abbrev interval (ha : l.cut A = a) (hn : l.cut N = n) :
    P.Link (fun i => (A i).interval (N i)) (a.interval n) :=
  (l.quot A a ha).sub _ _ (l.cut_proj_map A N a n ha hn)

theorem map_cls (ha hn) :
    (l.sub N n hn).map (l.interval A N a n ha hn) (fun i => (A i).cls (N i)) = a.cls n := by
  unfold interval Cut.cls
  rw [map_subMap]
  simp only [map_proj]

end

theorem map_intervalMap (f : X.Arrow Y) (A N : X.Cuts) (B M : Y.Cuts)
    (a n : x.Cut) (b m' : y.Cut) (ha hn hb hm)
    (h : ∀ i, (f i).map (A i) ≤ B i) (k : ∀ i, (f i).map (N i) ≤ M i) :
    (l.interval A N a n ha hn).map (m.interval B M b m' hb hm)
        (fun i => (f i).intervalMap _ _ _ _ (h i) (k i)) =
      (l.map m f).intervalMap a n b m' (l.sends m f ha hb h) (l.sends m f hn hm k) := by
  ext u
  obtain ⟨u,rfl⟩ := a.cls_surjective n u
  rw [Hom.intervalMap_cls, ← l.map_subMap m f N M n m' hn hm k, ← l.map_cls _ _ _ _ ha hn,
      ← m.map_cls _ _ _ _ hb hm, ← map_comp_apply, ← map_comp_apply]; rfl

end OAI.NumberTheory.ShaFiniteness.StagePortal.Link
