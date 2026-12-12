module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement

/-!
# Exactness of association

The stalk of the associated sheaf of complexes is the filtered colimit
over neighborhoods. Cohomology commutes with this colimit.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Site

open CategoryTheory Opposite Cx

variable (S : Site) (P : S.Objᵒᵖ ⥤ Cx)
  {U V : S.Obj} {p : S.pt}

lemma cxGerm_eq_zero (x : S.ptOver U p) (i) (s : (P.obj (op U)).E i) :
    (S.cxGerm P x).f i s = 0 ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (g : V ⟶ U), S.map g p y = x ∧
        (P.map g.op).f i s = 0 := by simpa using S.cxGerm_eq P x i s 0

lemma cxGerm_cycle_surj (i) (t : ((S.assocCx P).stalk p).E i)
    (h : ((S.assocCx P).stalk p).Cycle t) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : (P.obj (op U)).E i),
      (P.obj (op U)).Cycle s ∧ (S.cxGerm P x).f i s = t := by
  obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P i t
  rw [Cx.Cycle,Hom.comm,S.cxGerm_eq_zero] at h
  obtain ⟨V,y,g,rfl,w⟩ := h
  exact ⟨V,y,(P.map g.op).f i s,by rw [Cx.Cycle,Hom.comm,w],S.cxGerm_map ..⟩

lemma cxGerm_bdry (x : S.ptOver U p) (i) (s : (P.obj (op U)).E i) :
    ((S.assocCx P).stalk p).Bdry ((S.cxGerm P x).f i s) ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (g : V ⟶ U), S.map g p y = x ∧
        (P.obj (op V)).Bdry ((P.map g.op).f i s) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨U',x',t,rfl⟩ := S.cxGerm_surj P _ t
    obtain ⟨V,y,g,g',rfl,rfl⟩ := S.refine_pair x x'
    rw [← cxGerm_map, Hom.comm, ← S.cxGerm_map P g,S.cxGerm_eq] at h
    obtain ⟨W,z,k,rfl,w⟩ := h
    refine ⟨W,z,k ≫ g,S.map_comp ..,(P.map k.op).f _ ((P.map g'.op).f _ t), ?_⟩
    rw [Hom.comm,w,op_comp,P.map_comp]
    rfl
  · rintro ⟨V,y,g,rfl,h⟩
    rw [← cxGerm_map]
    exact h.map _

lemma cxGerm_H_map (g : V ⟶ U) (y : S.ptOver V p) (i s) :
    (S.cxGerm P y).H i ((P.map g.op).H i s) =
      (S.cxGerm P (S.map g p y)).H i s := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H]
  rw [Hom.ext (f := (S.cxGerm P y).comp (P.map g.op)) (S.cxGerm_map P g y)]

lemma cxGerm_H_surj (i) (t : ((S.assocCx P).stalk p).H i) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : (P.obj (op U)).H i),
      (S.cxGerm P x).H i s = t := by
  obtain ⟨t,ht,rfl⟩ := cl_surj t
  obtain ⟨U,x,s,hs,rfl⟩ := S.cxGerm_cycle_surj P i t ht
  exact ⟨U,x,(P.obj (op U)).cl s,(S.cxGerm P x).H_cl hs⟩

lemma cxGerm_H_eq_zero (x : S.ptOver U p) (i) (s : (P.obj (op U)).H i) :
    (S.cxGerm P x).H i s = 0 ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (g : V ⟶ U), S.map g p y = x ∧
        (P.map g.op).H i s = 0 := by
  obtain ⟨s,hs,rfl⟩ := cl_surj s
  simp only [Hom.H_cl _ hs, cl_eq_zero (hs.map _), cxGerm_bdry]

lemma cxGerm_H_eq (x : S.ptOver U p) (i) (s t : (P.obj (op U)).H i) :
    (S.cxGerm P x).H i s = (S.cxGerm P x).H i t ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (g : V ⟶ U), S.map g p y = x ∧
        (P.map g.op).H i s = (P.map g.op).H i t := by
  simpa only [map_sub, sub_eq_zero] using S.cxGerm_H_eq_zero P x i (s-t)

lemma assocCx_isGE {b : ℤ} (h : ∀ U, (P.obj U).IsGE b) :
    (S.assocCx P).IsGE b := by
  intro p i hi
  refine subsingleton_of_forall_eq 0 fun s => ?_
  obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P i s
  have := h (op U) i hi
  rw [Subsingleton.elim s 0,map_zero]

variable {P} {Q : S.Objᵒᵖ ⥤ Cx} {f : NatX P Q} {i : ℤ}

lemma assocMap_injective (h : ∀ U, Function.Injective ((f.app U).f i)) (p) :
    Function.Injective (((S.assocMap P f).app p).f i) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P i s
  rw [assocMap_germ,S.cxGerm_eq_zero] at hs
  obtain ⟨V,y,g,rfl,hs⟩ := hs
  rw [S.cxGerm_eq_zero]
  refine ⟨V,y,g,rfl,h _ ?_⟩
  rw [map_zero, ← f.naturality_apply, hs]

lemma assocMap_surjective (h : ∀ U, Function.Surjective ((f.app U).f i)) (p) :
    Function.Surjective (((S.assocMap P f).app p).f i) := by
  intro s
  obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj Q i s
  obtain ⟨t,rfl⟩ := h _ s
  exact ⟨(S.cxGerm P x).f i t, rfl⟩

lemma assocMap_bijective (h : ∀ U, Function.Bijective ((f.app U).f i)) (p) :
    Function.Bijective (((S.assocMap P f).app p).f i) :=
  ⟨S.assocMap_injective (fun U => (h U).1) p, S.assocMap_surjective (fun U => (h U).2) p⟩

variable {R : S.Objᵒᵖ ⥤ Cx} {g : NatX Q R}

lemma assocMap_exact (h : ∀ U, Function.Exact ((f.app U).f i) ((g.app U).f i)) (p) :
    Function.Exact (((S.assocMap P f).app p).f i) (((S.assocMap Q g).app p).f i) := by
  intro s
  constructor
  · obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj Q i s
    rw [assocMap_germ,cxGerm_eq_zero]
    rintro ⟨V,y,v,rfl,e⟩
    rw [g.naturality_apply] at e
    obtain ⟨t,he⟩ := (h _ _).mp e
    refine ⟨(S.cxGerm P y).f i t, ?_⟩
    rw [assocMap_germ,he,cxGerm_map]
  · rintro ⟨t,rfl⟩
    obtain ⟨U,x,t,rfl⟩ := S.cxGerm_surj P i t
    rw [assocMap_germ,assocMap_germ,(h _).apply_apply_eq_zero,map_zero]

lemma assocMap_shortExact (h : ∀ U, ShortExact (f.app U) (g.app U)) :
    CxSh.ShortExact (S.assocMap P f) (S.assocMap Q g) :=
  fun p => ⟨fun _ => S.assocMap_injective (fun U => (h U).inj _) p,
    fun _ => S.assocMap_exact (fun U => (h U).exact _) p,
    fun _ => S.assocMap_surjective (fun U => (h U).surj _) p⟩

lemma assocMap_H_germ (f : NatX P Q) (x : S.ptOver U p) (i s) :
    ((S.assocMap P f).app p).H i ((S.cxGerm P x).H i s) =
      (S.cxGerm Q x).H i ((f.app (op U)).H i s) := by
  simp only [← AddMonoidHom.comp_apply, ← Hom.comp_H]
  rfl

private lemma nat_H (f : NatX P Q) (g : V ⟶ U) (i s) :
    (Q.map g.op).H i ((f.app (op U)).H i s) =
      (f.app (op V)).H i ((P.map g.op).H i s) := by
  simp only [← AddMonoidHom.comp_apply, ← Hom.comp_H, f.naturality]

lemma assocMap_H_injective (h : ∀ U, Function.Injective ((f.app U).H i)) (p) :
    Function.Injective (((S.assocMap P f).app p).H i) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨U,x,s,rfl⟩ := S.cxGerm_H_surj P i s
  rw [assocMap_H_germ,S.cxGerm_H_eq_zero] at hs
  obtain ⟨V,y,g,rfl,hs⟩ := hs
  rw [S.cxGerm_H_eq_zero]
  refine ⟨V,y,g,rfl,h _ ?_⟩
  rw [map_zero, ← nat_H, hs]

lemma assocMap_H_surjective (h : ∀ U, Function.Surjective ((f.app U).H i)) (p) :
    Function.Surjective (((S.assocMap P f).app p).H i) := by
  intro s
  obtain ⟨U,x,s,rfl⟩ := S.cxGerm_H_surj Q i s
  obtain ⟨t,rfl⟩ := h _ s
  exact ⟨(S.cxGerm P x).H i t,assocMap_H_germ ..⟩

lemma assocMap_qiso (h : f.Qiso) : (S.assocMap P f).Qiso :=
  fun p i => ⟨S.assocMap_H_injective (fun U => (h U i).1) p,
    S.assocMap_H_surjective (fun U => (h U i).2) p⟩

lemma local_H_kernel (h : Function.Injective (((S.assocMap P f).app p).H i))
    (x : S.ptOver U p) (s) (hs : (f.app (op U)).H i s = 0) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (g : V ⟶ U), S.map g p y = x ∧
      (P.map g.op).H i s = 0 := by
  rw [← S.cxGerm_H_eq_zero]
  apply h
  rw [assocMap_H_germ,hs,map_zero,map_zero]

lemma local_H_image (h : Function.Surjective (((S.assocMap P f).app p).H i))
    (x : S.ptOver U p) (s : (Q.obj (op U)).H i) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (g : V ⟶ U), S.map g p y = x ∧
      ∃ t, (f.app (op V)).H i t = (Q.map g.op).H i s := by
  obtain ⟨t,e⟩ := h ((S.cxGerm Q x).H i s)
  obtain ⟨U',x',t,rfl⟩ := S.cxGerm_H_surj P i t
  obtain ⟨V,y,a,b,rfl,rfl⟩ := S.refine_pair x x'
  rw [← cxGerm_H_map,assocMap_H_germ,← S.cxGerm_H_map Q a,cxGerm_H_eq] at e
  obtain ⟨W,z,k,rfl,w⟩ := e
  rw [nat_H] at w
  exact ⟨W,z,k ≫ a,S.map_comp ..,_,by simpa using w⟩

end OAI.NumberTheory.Transcendence.Site
