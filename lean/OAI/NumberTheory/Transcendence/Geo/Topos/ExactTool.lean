module

public import OAI.NumberTheory.Transcendence.Geo.Topos.PushCx
public import OAI.NumberTheory.Transcendence.Geo.Cx.Exact
public import OAI.NumberTheory.Transcendence.Geo.Cx.Ops

/-!
# Tools for transferring exactness

* `Site.IsAddGerm`, `Site.IsCxGerm`: concrete filtered colimit
  condition for a stalk.
* `ExactTest` is a small convenience to treat various flavors of
  exactness uniformly. Transfer across products, equivs, stalks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

inductive ExactTest
  | inj | surj | bij | trivial | exact

namespace ExactTest

variable {A : Type*} {B : Type*} {C : Type*}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Except in the `exact` case, the second argument `g` can be a dummy (e.g. identity). -/
abbrev Holds (t : ExactTest) (f : A →+ B) (g : B →+ C) : Prop :=
  match t with
  | .inj => Function.Injective f
  | .surj => Function.Surjective f
  | .bij => Function.Bijective f
  | .trivial => Subsingleton A
  | .exact => Function.Exact f g

lemma across (t : ExactTest) {A' : Type*} {B' : Type*} {C' : Type*}
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f : A →+ B} {g : B →+ C} {f' : A' →+ B'} {g' : B' →+ C'}
    (a : A →+ A') (b : B →+ B') (c : C →+ C')
    (ha : Function.Bijective a) (hb : Function.Bijective b) (hc : Function.Bijective c)
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ x, c (g x) = g' (b x)) :
    t.Holds f g ↔ t.Holds f' g' := by
  have e : b ∘ f = f' ∘ a := funext hf
  cases t <;> unfold Holds
  · rw [← hb.1.of_comp_iff, e, Function.Injective.of_comp_iff' _ ha]
  · rw [← Function.Surjective.of_comp_iff' hb, e, Function.Surjective.of_comp_iff _ ha.2]
  · rw [← hb.of_comp_iff', e, Function.Bijective.of_comp_iff _ ha]
  · exact ⟨fun _ => ha.2.subsingleton, fun _ => ha.1.subsingleton⟩
  · exact AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _ a b c
      (AddMonoidHom.ext hf).symm (AddMonoidHom.ext hg).symm ha.2 hb hc.1

lemma of_pi (t : ExactTest) {ι : Type*} {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
    (a : ∀ i, A →+ X i) (b : ∀ i, B →+ Y i) (c : ∀ i, C →+ Z i)
    (ha : Function.Bijective (fun x i => a i x))
    (hb : Function.Bijective (fun y i => b i y))
    (hc : Function.Bijective (fun z i => c i z))
    {f : A →+ B} {g : B →+ C}
    (u : ∀ i, X i →+ Y i) (v : ∀ i, Y i →+ Z i)
    (hu : ∀ i x, b i (f x) = u i (a i x)) (hv : ∀ i y, c i (g y) = v i (b i y))
    (h : ∀ i, t.Holds (u i) (v i)) :
    t.Holds f g := by
  have pre (y : B) (hy : ∀ i, ∃ x, u i x = b i y) : ∃ x, f x = y := by
    choose x hx using hy
    obtain ⟨w,rfl⟩ := ha.2 x
    exact ⟨w, hb.1 (funext fun i => (hu i w).trans (hx i))⟩
  have inject (w : ∀ i, Function.Injective (u i)) : Function.Injective f :=
    fun _ _ e => ha.1 (funext fun i => w i (by rw [← hu, ← hu, e]))
  have surject (w : ∀ i, Function.Surjective (u i)) : Function.Surjective f :=
    fun y => pre y fun i => w i _
  cases t
  · exact inject h
  · exact surject h
  · exact ⟨inject fun i => (h i).1, surject fun i => (h i).2⟩
  · have : ∀ i, Subsingleton (X i) := h
    exact ha.1.subsingleton
  · intro y
    constructor
    · exact fun w => pre y fun i => (h i _).mp (by rw [← hv, w, map_zero])
    · rintro ⟨x,rfl⟩
      refine hc.1 (funext fun i => ?_)
      beta_reduce
      rw [hv, hu, map_zero]
      exact (h i _).mpr ⟨_,rfl⟩

end ExactTest

namespace Cx

lemma pi_bijective_H {ι : Type*} {X : ι → Cx} {A : Cx} (a : ∀ i, A ⟶ₖ X i)
    (ha : ∀ j, Function.Bijective (fun x i => (a i).f j x)) (j : ℤ) :
    Function.Bijective (fun x i => (a i).H j x) := by
  convert (pi.HEquiv X j).bijective.comp ((pi.lift a).qiso_of_bijective ha j) using 1
  ext x i
  simp

end Cx

namespace Site

variable {S : Site} {p : S.pt}

def OftenChart (p : S.pt) (D : S.Obj → Prop) : Prop :=
  ∀ U (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ D V

lemma oftenChart_of_forall (p : S.pt) {D} (h : ∀ U, D U) : OftenChart p D :=
  fun U x => ⟨U,x,𝟙 U,S.map_id ..,h U⟩

lemma OftenChart.mono {D D'} (h : OftenChart p D) (k : ∀ U, D U → D' U) :
    OftenChart p D' := by
  intro U x
  obtain ⟨V,y,i,w,d⟩ := h U x
  exact ⟨V,y,i,w,k V d⟩

section Add

variable {X : S.Obj → Type*} [∀ U, AddCommGroup (X U)]
variable {A : Type*} [AddCommGroup A]

structure IsAddGerm (res : ∀ ⦃U V⦄, (V ⟶ U) → (X U →+ X V))
    (ev : ∀ U, S.ptOver U p → (X U →+ A)) : Prop where
  comm {U V} (i : V ⟶ U) (y : S.ptOver V p) (s) : ev V y (res i s) = ev U (S.map i p y) s
  surj (a : A) : ∃ U x s, ev U x s = a
  zero {U x s} : ev U x s = 0 → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ res i s = 0

namespace IsAddGerm

variable {res : ∀ ⦃U V⦄, (V ⟶ U) → (X U →+ X V)}
variable {ev : ∀ U, S.ptOver U p → (X U →+ A)}

lemma eq_iff (h : IsAddGerm res ev) {U} (x : S.ptOver U p) (s t) :
    ev U x s = ev U x t ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ res i s = res i t := by
  constructor
  · rw [← sub_eq_zero, ← map_sub]
    intro e
    obtain ⟨V,y,i,w,e'⟩ := h.zero e
    exact ⟨V,y,i,w, by simpa only [map_sub, sub_eq_zero] using e'⟩
  · rintro ⟨V,y,i,rfl,e⟩
    rw [← h.comm, ← h.comm, e]

lemma surj_often (h : IsAddGerm res ev) {D} (hD : OftenChart p D) (a : A) :
    ∃ U x s, ev U x s = a ∧ D U := by
  obtain ⟨U,x,s,rfl⟩ := h.surj a
  obtain ⟨V,y,i,rfl,d⟩ := hD U x
  exact ⟨V,y,_,h.comm i y s,d⟩

lemma surj_over (h : IsAddGerm res ev) (a : A) {U} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s, ev V y s = a := by
  obtain ⟨W,z,s,rfl⟩ := h.surj a
  obtain ⟨V,y,i,j,hx,rfl⟩ := S.refine_pair x z
  exact ⟨V,y,i,hx,_,h.comm j y s⟩

variable {Y : S.Obj → Type*} [∀ U, AddCommGroup (Y U)]
variable {B : Type*} [AddCommGroup B]
variable {r : ∀ ⦃U V⦄, (V ⟶ U) → (Y U →+ Y V)}
variable {e : ∀ U, S.ptOver U p → (Y U →+ B)}

structure Maps (_ : IsAddGerm res ev) (_ : IsAddGerm r e)
    (u : ∀ U, X U →+ Y U) (f : A →+ B) : Prop where
  naturality {U V} (i : V ⟶ U) (s) : r i (u U s) = u V (res i s)
  eval (U) (x : S.ptOver U p) (s) : f (ev U x s) = e U x (u U s)

namespace Maps

variable {h : IsAddGerm res ev} {k : IsAddGerm r e}
variable {u : ∀ U, X U →+ Y U} {f : A →+ B}

lemma ker (hf : h.Maps k u f) {D} (hD : OftenChart p D) {a} (ha : f a = 0) :
    ∃ U x s, ev U x s = a ∧ u U s = 0 ∧ D U := by
  obtain ⟨U,x,s,rfl⟩ := h.surj a
  rw [hf.eval] at ha
  obtain ⟨V,y,i,rfl,w⟩ := k.zero ha
  obtain ⟨W,z,j,rfl,d⟩ := hD V y
  refine ⟨W,z,res j (res i s), ?_, ?_, d⟩
  · rw [h.comm, h.comm]
  · rw [← hf.naturality, ← hf.naturality, w, map_zero]

lemma injective (hf : h.Maps k u f) (hu : OftenChart p fun U => Function.Injective (u U)) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U,x,s,rfl,w,d⟩ := hf.ker hu ha
  rw [d (w.trans (map_zero _).symm), map_zero]

lemma surjective (hf : h.Maps k u f) (hu : OftenChart p fun U => Function.Surjective (u U)) :
    Function.Surjective f := by
  intro b
  obtain ⟨U,x,t,rfl,d⟩ := k.surj_often hu b
  obtain ⟨s,rfl⟩ := d t
  exact ⟨ev U x s, hf.eval ..⟩

lemma test {Z : S.Obj → Type*} [∀ U, AddCommGroup (Z U)]
    {C : Type*} [AddCommGroup C]
    {r' : ∀ ⦃U V⦄, (V ⟶ U) → (Z U →+ Z V)}
    {e' : ∀ U, S.ptOver U p → (Z U →+ C)}
    {k' : IsAddGerm r' e'}
    {v : ∀ U, Y U →+ Z U} {g : B →+ C}
    (hf : h.Maps k u f) (hg : k.Maps k' v g)
    (t : ExactTest) (w : OftenChart p fun U => t.Holds (u U) (v U)) :
    t.Holds f g := by
  cases t
  · exact hf.injective w
  · exact hf.surjective w
  · exact ⟨hf.injective (w.mono fun _ d => d.1), hf.surjective (w.mono fun _ d => d.2)⟩
  · refine ⟨fun a b => sub_eq_zero.mp ?_⟩
    obtain ⟨U,x,s,w,d⟩ := h.surj_often w (a-b)
    have : Subsingleton (X U) := d
    rw [← w, Subsingleton.elim s 0, map_zero]
  · intro b
    constructor
    · intro hb
      obtain ⟨U,x,t,rfl,wt,d⟩ := hg.ker w hb
      obtain ⟨s,rfl⟩ := (d t).mp wt
      exact ⟨ev U x s, hf.eval ..⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨U,x,s,rfl,d⟩ := h.surj_often w a
      rw [hf.eval, hg.eval, (d _).mpr ⟨_,rfl⟩, map_zero]

end Maps
end IsAddGerm
end Add

variable {A : Cx} {B : Cx}

def IsCxGerm (P : S.Objᵒᵖ ⥤ Cx)
    (ev : ∀ U, S.ptOver U p → (P.obj (op U) ⟶ₖ A)) : Prop :=
  ∀ i, IsAddGerm (fun _ _ j => (P.map j.op).f i) (fun U x => (ev U x).f i)

namespace IsCxGerm

variable {P : S.Objᵒᵖ ⥤ Cx} {ev : ∀ U, S.ptOver U p → (P.obj (op U) ⟶ₖ A)}
variable {Q : S.Objᵒᵖ ⥤ Cx} {e : ∀ U, S.ptOver U p → (Q.obj (op U) ⟶ₖ B)}

lemma comm (h : IsCxGerm P ev) {U V} (i : V ⟶ U) (y : S.ptOver V p) :
    (ev V y).comp (P.map i.op) = ev U (S.map i p y) :=
  Cx.Hom.ext fun j => (h j).comm i y

lemma surj_cycle (h : IsCxGerm P ev) {i} {a : A.E i} (ha : A.Cycle a) :
    ∃ U x s, (P.obj (op U)).Cycle s ∧ (ev U x).f i s = a := by
  obtain ⟨U,x,s,rfl⟩ := (h i).surj a
  rw [Cx.Cycle, Cx.Hom.comm] at ha
  obtain ⟨V,y,j,rfl,w⟩ := (h _).zero ha
  exact ⟨V,y,_,by rw [Cx.Cycle, Cx.Hom.comm]; exact w, (h i).comm j y s⟩

lemma bdry (h : IsCxGerm P ev) {U} (x : S.ptOver U p) {i s}
    (ha : A.Bdry ((ev U x).f i s)) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (j : V ⟶ U), S.map j p y = x ∧
      (P.obj (op V)).Bdry ((P.map j.op).f i s) := by
  obtain ⟨b,w⟩ := ha
  obtain ⟨V,y,j,rfl,t,rfl⟩ := (h _).surj_over b x
  rw [Cx.Hom.comm] at w
  obtain ⟨W,z,k,rfl,e⟩ := ((h i).eq_iff y _ _).mp (w.trans ((h i).comm j y s).symm)
  refine ⟨W,z,k ≫ j,S.map_comp ..,(P.map k.op).f _ t, ?_⟩
  rw [Cx.Hom.comm, op_comp, P.map_comp]
  exact e

lemma H (h : IsCxGerm P ev) (i) :
    IsAddGerm (fun _ _ j => (P.map j.op).H i) (fun U x => (ev U x).H i) where
  comm j y s := by
    rw [← h.comm, Cx.Hom.comp_H]
    rfl
  surj a := by
    obtain ⟨a,ha,rfl⟩ := Cx.cl_surj a
    obtain ⟨U,x,s,hs,rfl⟩ := h.surj_cycle ha
    exact ⟨U,x,_,(ev U x).H_cl hs⟩
  zero {U x s} w := by
    obtain ⟨s,hs,rfl⟩ := Cx.cl_surj s
    rw [Cx.Hom.H_cl _ hs, Cx.cl_eq_zero (hs.map _)] at w
    obtain ⟨V,y,j,hy,d⟩ := h.bdry x w
    exact ⟨V,y,j,hy, by rwa [Cx.Hom.H_cl _ hs, Cx.cl_eq_zero (hs.map _)]⟩

def Maps (_ : IsCxGerm P ev) (_ : IsCxGerm Q e) (u : Cx.NatX P Q) (f : A ⟶ₖ B) : Prop :=
  ∀ U x, f.comp (ev U x) = (e U x).comp (u.app (op U))

variable {h : IsCxGerm P ev} {k : IsCxGerm Q e} {u : Cx.NatX P Q} {f : A ⟶ₖ B}

lemma Maps.term (w : h.Maps k u f) (i) :
    (h i).Maps (k i) (fun U => (u.app (op U)).f i) (f.f i) where
  naturality j s := u.naturality_apply j.op s
  eval U x s := congrArg (fun a => a.f i s) (w U x)

lemma Maps.H (w : h.Maps k u f) (i) :
    (h.H i).Maps (k.H i) (fun U => (u.app (op U)).H i) (f.H i) where
  naturality j s := by simpa using congrArg (fun a => a.H i s) (u.naturality j.op)
  eval U x s := by simpa using congrArg (fun a => a.H i s) (w U x)

end IsCxGerm

lemma assocCx_germ (S : Site) (P : S.Objᵒᵖ ⥤ Cx) (p : S.pt) :
    IsCxGerm P (fun U (x : S.ptOver U p) => S.cxGerm P x) := fun i => {
  comm := fun j y s => S.cxGerm_map P j y i s
  surj := S.cxGerm_surj P i
  zero := by
    intro U x s w
    simpa only [map_zero] using (S.cxGerm_eq P x i s 0).mp (w.trans (map_zero _).symm) }

lemma assocMap_germ_maps (S : Site) (P : S.Objᵒᵖ ⥤ Cx) {Q : S.Objᵒᵖ ⥤ Cx}
    (u : Cx.NatX P Q) (p : S.pt) :
    (S.assocCx_germ P p).Maps (S.assocCx_germ Q p) u ((S.assocMap P u).app p) :=
  fun _ _ => rfl

end Site

namespace CxSh

variable {S : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S}

lemma chartGerm (A : CxSh S) (p : S.pt) :
    Site.IsCxGerm A.presheaf (fun U (x : S.ptOver U p) => A.chartEval x) := fun i => {
  comm := fun _ _ _ => rfl
  surj := A.chartEval_surj i
  zero := by
    intro U x s w
    obtain ⟨V,y,j,hy,d⟩ := (A.chartEval_eq x i s 0).mp (w.trans (map_zero _).symm)
    exact ⟨V,y,j,hy,d.trans (map_zero _)⟩ }

lemma chartEval_H_surj (A : CxSh S) {p : S.pt} (i) (a : (A.stalk p).H i) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : (A.chartCx U).H i), (A.chartEval x).H i s = a :=
  ((A.chartGerm p).H i).surj a

lemma chartEval_H_eq (A : CxSh S) {p : S.pt} {U} (x : S.ptOver U p) (i s t) :
    (A.chartEval x).H i s = (A.chartEval x).H i t ↔
    ∃ (V : S.Obj) (y : S.ptOver V p) (j : V ⟶ U), S.map j p y = x ∧
      (A.chartRes j).H i s = (A.chartRes j).H i t :=
  ((A.chartGerm p).H i).eq_iff x s t

lemma chartEval_res_H (A : CxSh S) {p : S.pt} {U V} (j : V ⟶ U) (y : S.ptOver V p) (i s) :
    (A.chartEval y).H i ((A.chartRes j).H i s) = (A.chartEval (S.map j p y)).H i s :=
  ((A.chartGerm p).H i).comm j y s

namespace Hom

lemma chartGerm_maps (f : A.Hom B) (p : S.pt) :
    (A.chartGerm p).Maps (B.chartGerm p) f.presheaf (f.app p) :=
  fun _ _ => rfl

lemma test_of_often (f : A.Hom B) (g : B.Hom C) (t : ExactTest) (p : S.pt) (i)
    (h : Site.OftenChart p fun U =>
      t.Holds ((f.onSection (S.yon U)).f i) ((g.onSection (S.yon U)).f i)) :
    t.Holds ((f.app p).f i) ((g.app p).f i) :=
  ((f.chartGerm_maps p).term i).test ((g.chartGerm_maps p).term i) t h

lemma test_of_chart (f : A.Hom B) (g : B.Hom C) (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((f.onSection (S.yon U)).f i) ((g.onSection (S.yon U)).f i))
    (p : S.pt) :
    t.Holds ((f.app p).f i) ((g.app p).f i) :=
  f.test_of_often g t p i (Site.oftenChart_of_forall p h)

lemma bijective_of_chart (f : A.Hom B) (i)
    (h : ∀ U, Function.Bijective ((f.onSection (S.yon U)).f i)) (p : S.pt) :
    Function.Bijective ((f.app p).f i) :=
  f.test_of_chart (.id B) .bij i h p

lemma test_H_of_often (f : A.Hom B) (g : B.Hom C) (t : ExactTest) (p : S.pt) (i)
    (h : Site.OftenChart p fun U =>
      t.Holds ((f.onSection (S.yon U)).H i) ((g.onSection (S.yon U)).H i)) :
    t.Holds ((f.app p).H i) ((g.app p).H i) :=
  ((f.chartGerm_maps p).H i).test ((g.chartGerm_maps p).H i) t h

lemma test_H_of_chart (f : A.Hom B) (g : B.Hom C) (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((f.onSection (S.yon U)).H i) ((g.onSection (S.yon U)).H i))
    (p : S.pt) :
    t.Holds ((f.app p).H i) ((g.app p).H i) :=
  f.test_H_of_often g t p i (Site.oftenChart_of_forall p h)

lemma bijective_H_of_chart (f : A.Hom B) (i)
    (h : ∀ U, Function.Bijective ((f.onSection (S.yon U)).H i)) (p : S.pt) :
    Function.Bijective ((f.app p).H i) :=
  f.test_H_of_chart (.id B) .bij i h p

lemma qiso_of_chart (f : A.Hom B) (h : ∀ U, (f.onSection (S.yon U)).Qiso) : f.Qiso :=
  fun p i => f.bijective_H_of_chart i (fun U => h U i) p

end Hom
end CxSh
end OAI.NumberTheory.Transcendence
