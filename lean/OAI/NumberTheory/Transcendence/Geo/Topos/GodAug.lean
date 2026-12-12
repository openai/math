module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodData
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact
import OAI.NumberTheory.Transcendence.Geo.Topos.Fiber

/-!
# Godement augmentation

* The augmentation is a quasi-isomorphism for bounded below complexes.
* On any domain, in the lowest degree it gives isomorphism
  from sections cohomology to hypercohomology (and injective in next degree).
* Also: tower stalk comparison whenever finite diagonal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site}

namespace CxSh

namespace Tower

open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {X : ℕ → CxSh S} (T : Tower X)

lemma proj_injective_local (p : S.pt) (i : ℤ)
    (h : Site.OftenChart p fun U =>
      ∃ N : ℕ, ∀ n ≥ N, ∀ q, S.ptOver U q → Subsingleton (((X n).stalk q).E (vdeg i n))) :
    Function.Injective ((T.proj p).f i) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U,x,s,rfl,N,hN⟩ := (T.tot.chartGerm p i).surj_often h a
  let z := fun q (y : S.ptOver U q) => (T.tot.chartEval y).f i s
  have hz : (T.tot.sheets i).Good z := (T.tot.map_sectionEval s).good
  let P := fun n q y => (T.component i n).app q (z q y) = 0
  have hh (n : Fin N) : Site.Near x (P n) := by
    refine ((X n).sheets _).local_eq ((T.component i n).map hz) (Sheets.good_zero _ U) x ?_
    change Cx.Tower.eval n.val ((T.proj p).f i ((T.tot.chartEval x).f i s)) = 0
    rw [ha, map_zero]
  obtain ⟨V,y,j,w,d⟩ := Site.Near.all hh
  change z p x = 0
  rw [← w]
  refine T.good_ext_proj (hz.res j) (Sheets.good_zero _ V)
    (fun q v => ?_) p y
  rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  refine Cx.Tower.tot_ext fun n => ?_
  rw [map_zero]
  rcases lt_or_ge n N with e|e
  · exact d q v ⟨n,e⟩
  · exact (hN n e q (S.map j q v)).elim ..

lemma lift_finite (p : S.pt) (i : ℤ) (a : (T.stalk p).tot.E i)
    (N : ℕ) (ha : ∀ n ≥ N, Cx.Tower.eval n a = 0) :
    ∃ b, (T.proj p).f i b = a := by
  choose U x s hs using (fun n : Fin N => (X n).chartEval_surj _ (Cx.Tower.eval n a))
  obtain ⟨V,y,j,w⟩ := S.refine_family x
  have lift (n : ℕ) :
      ∃ t, ((X n).chartEval y).f _ t = Cx.Tower.eval n a := by
    rcases lt_or_ge n N with h|h
    · let k : Fin N := ⟨n,h⟩
      change ∃ t, ((X k).chartEval y).f _ t = Cx.Tower.eval k.val a
      exact ⟨((X k).chartRes (j k)).f _ (s k), by rw [chartEval_res, w, hs]⟩
    · exact ⟨0, by rw [map_zero, ha n h]⟩
  choose t ht using lift
  exact ⟨(T.germ y).f i ((T.sec _).pack t), Cx.Tower.tot_ext ht⟩

lemma proj_bijective_local (p : S.pt) (i : ℤ)
    (h : Site.OftenChart p fun U =>
      ∃ N : ℕ, ∀ n ≥ N, ∀ q, S.ptOver U q → Subsingleton (((X n).stalk q).E (vdeg i n))) :
    Function.Bijective ((T.proj p).f i) := by
  refine ⟨T.proj_injective_local p i h, fun a => ?_⟩
  obtain ⟨U,⟨x⟩⟩ := S.inhabited p
  obtain ⟨V,y,_,_,N,hN⟩ := h U x
  exact T.lift_finite p i a N (fun n hn => (hN n hn p y).elim ..)

lemma proj_bijective_on (U : Sh S) {b}
    (h : ∀ n q, U q → ((X n).stalk q).IsGE b)
    {p} (x : U p) (i) :
    Function.Bijective ((T.proj p).f i) :=
  T.proj_bijective_local p i <| (U.often_hom x).mono fun _ ⟨k⟩ =>
    ⟨(i-b+1).toNat, fun n _ q y => h n q (k q y) _ (by vomega)⟩

lemma proj_bijective {b} (h : ∀ n, (X n).IsGE b) (p i) :
    Function.Bijective ((T.proj p).f i) :=
  T.proj_bijective_on (Sh.const S Unit) (fun n q _ => h n q) (p := p) () i

end Tower

variable (A : CxSh S)

/-- Extra codegeneracy on the semicosimplicial stalk complex. -/
def godExtra (p : S.pt) :
    (A.cosimp.stalk p).Extra (A.coact.app p) where
  r := extract A.stalk p
  s n := A.extractNext n p
  retract := extract_coact p
  s_zero n := by
    change (A.extractNext n p).comp ((A.coface 0).app p) = _
    rw [A.coface_zero]
    exact extract_coact (A := A.step n) p
  s_one := A.coact.extract_sky p
  s_succ i := (A.coface i).extract_sky p

lemma qiso_proj_augment (p : S.pt) :
    ((A.godProj p).comp (A.augment.app p)).Qiso := by
  rw [godProj_augment]
  exact (A.godExtra p).qiso_aug _

lemma augment_injective (p i) :
    Function.Injective ((A.augment.app p).f i) :=
  Function.LeftInverse.injective (g := (A.stalkRetraction p).f i)
    (Cx.Hom.congr_f (A.stalkRetraction_augment p))

lemma augment_injective_H (p i) :
    Function.Injective ((A.augment.app p).H i) :=
  Function.LeftInverse.injective (g := (A.stalkRetraction p).H i)
    (fun x => by simpa using Cx.Hom.congr_H (A.stalkRetraction_augment p) x)

lemma godProj_bijective_on (U : Sh S) {b}
    (h : ∀ q, U q → (A.stalk q).IsGE b) {p} (x : U p) (i) :
    Function.Bijective ((A.godProj p).f i) :=
  A.cosimp.tower.proj_bijective_on U (b := b)
    (fun n q y j hj =>
      test_stageMap_app (Hom.id A).app (Hom.id A).app U .trivial j
        (fun z w => h z w j hj) n q y) x i

lemma godProj_bijective (h : A.BoundedBelow) (p i) :
    Function.Bijective ((A.godProj p).f i) := by
  obtain ⟨b,h⟩ := h
  exact A.cosimp.tower.proj_bijective h.step p i

lemma augment_qiso_on (U : Sh S) {b}
    (h : ∀ q, U q → (A.stalk q).IsGE b) {p} (x : U p) :
    (A.augment.app p).Qiso :=
  ((A.godProj p).qiso_of_bijective (A.godProj_bijective_on U h x)).cancel_left
    (A.qiso_proj_augment p)

/-- The Godement complex is a resolution (bounded below). -/
lemma augment_qiso (h : A.BoundedBelow) : A.augment.Qiso :=
  fun p => ((A.godProj p).qiso_of_bijective (A.godProj_bijective h p)).cancel_left
    (A.qiso_proj_augment p)

lemma stalkRetraction_qiso (h : A.BoundedBelow) (p : S.pt) :
    (A.stalkRetraction p).Qiso :=
  (A.augment_qiso h p).cancel_right (by rw [stalkRetraction_augment]; exact Cx.Hom.qiso_id)

variable {A}

lemma Arrow.stalkRetraction_god {T : Site} {B : CxSh T} (u : A.Arrow B) (q : T.pt) :
    (B.stalkRetraction q).comp (u.god.app q) = (u.app q).comp (A.stalkRetraction (u.base q)) := by
  ext i x
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply, ← dataHead_extract, u.dataExtract_god,
    u.dataHead_map]

lemma Hom.stalkRetraction_god {B : CxSh S} (u : A.Hom B) (p : S.pt) :
    (B.stalkRetraction p).comp (u.god.app p) = (u.app p).comp (A.stalkRetraction p) := by
  ext i x
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply, ← dataHead_extract, u.dataExtract_god,
    u.dataHead_map]

end CxSh

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}

lemma Map.reflect_here {f : ∀ p, A p → B p} (hf : a.Map b f)
    {U} (hi : ∀ p, S.ptOver U p → Function.Injective (f p))
    {s : S.Fam A U} (hs : b.Good (fun p x => f p (s p x))) : a.Good s := by
  apply a.locality
  intro p x
  obtain ⟨V,y,i,rfl,t,ht,w⟩ := a.exists_good_over x (s p x)
  obtain ⟨W,z,j,rfl,e⟩ := b.local_eq (hf ht) (hs.res i) y (congrArg (f p) w)
  exact ⟨W,z,j ≫ i,S.map_comp .., (ht.res j).congr fun q w =>
    hi q (S.map (j ≫ i) q w) (by simpa using e q w)⟩

lemma Map.reflect_map {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hi : ∀ p, C p → Function.Injective (f p))
    {s : ∀ p, C p → A p} (hs : c.Map b (fun p x => f p (s p x))) : c.Map a s :=
  fun _ z hz => hf.reflect_here (fun p x => hi p (z p x)) (hs hz)

lemma Map.exists_map {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hi : ∀ p, C p → Function.Injective (f p))
    {s : ∀ p, C p → B p} (hs : c.Map b s)
    (h : ∀ p x, ∃ y, f p y = s p x) :
    ∃ t : c.Hom a, ∀ p x, f p (t p x) = s p x := by
  choose t w using h
  exact ⟨⟨t,hf.reflect_map hi (fun _ _ hz => (hs hz).congr fun _ _ => (w ..).symm)⟩,w⟩

end Sheets

namespace CxSh

variable {A : CxSh S} {B : CxSh S}
variable {i j b : ℤ}

lemma Hom.onSection_injective (u : A.Hom B) (U : Sh S) (i)
    (h : ∀ p, U p → Function.Injective ((u.app p).f i)) :
    Function.Injective ((u.onSection U).f i) :=
  fun _ _ e => section_ext fun p x => h p x (congrArg ((B.sectionEval U p x).f i) e)

lemma Hom.onSection_lift (u : A.Hom B) (U : Sh S) (i)
    (h : ∀ p, U p → Function.Injective ((u.app p).f i))
    (s : (B.sectionCx U).E i)
    (hs : ∀ p x, ∃ y, (u.app p).f i y = (B.sectionEval U p x).f i s) :
    ∃ t, (u.onSection U).f i t = s := by
  obtain ⟨t,w⟩ := (u.map i).exists_map h (B.map_sectionEval s) hs
  exact ⟨t, section_ext w⟩

lemma Hom.onSection_bijective (u : A.Hom B) (U : Sh S) (i)
    (h : ∀ p, U p → Function.Bijective ((u.app p).f i)) :
    Function.Bijective ((u.onSection U).f i) :=
  have hi p x := (h p x).1
  ⟨u.onSection_injective U i hi, fun s => u.onSection_lift U i hi s fun p x => (h p x).2 _⟩

lemma section_H_zero_of_low (A : CxSh S) (U : Sh S) (i : ℤ)
    (h : ∀ p, U p → (A.stalk p).IsGE (i-1))
    (he : ∀ p, U p → (A.stalk p).Acyclic) :
    Subsingleton ((A.sectionCx U).H i) := by
  apply Cx.exact_iff.mpr
  intro s hs
  have hi (p) (x : U p) : Function.Injective ((A.stalk p).d (sub_add_cancel i 1)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨y,hy⟩ := Cx.exact_iff.mp (he p x _) a ((Cx.cycle_iff _ _).mpr ha)
    rw [← hy, (h p x _ (by omega)).elim y 0, map_zero]
  obtain ⟨t,w⟩ := (A.d_map _).exists_map hi (A.map_sectionEval s)
    (fun p x => Cx.exact_iff.mp (he p x i) _ (hs.map (A.sectionEval U p x)))
  exact ⟨t, section_ext w⟩

lemma Hom.onSection_H_low (u : A.Hom B) (U : Sh S) (b : ℤ)
    (ha : ∀ p, U p → (A.stalk p).IsGE b)
    (hb : ∀ p, U p → (B.stalk p).IsGE b)
    (h : ∀ p, U p → (u.app p).Qiso)
    (w : i+1=j) (hi : i ≤ b) :
    Function.Surjective ((u.onSection U).H i) ∧ Function.Injective ((u.onSection U).H j) := by
  rw [← Cx.fiber.H_zero_iff w]
  have := (fiber u).section_H_zero_of_low U j
    (fun p x k _ => Cx.fiber.isGE (ha p x) (hb p x) k (by omega))
    (fun p x => Cx.fiber.acyclic_iff.mpr (h p x))
  exact (fiber.qiso_pack u U j).1.subsingleton

lemma isGE_god_on (A : CxSh S) (U : Sh S) (h : ∀ p, U p → (A.stalk p).IsGE b)
    (p) (x : U p) : (A.god.stalk p).IsGE b := by
  intro i hi
  refine (Hom.id A).god.test_of_often (.id _) .trivial p i ((U.often_hom x).mono fun V ⟨k⟩ => ?_)
  exact (Hom.id A).test_onCochains (.id _) (S.yon V) .trivial i
    (fun q y j hj => h q (k q y) j (lt_of_le_of_lt hj hi))

variable (A)

lemma intoCochains_H_low (U : Sh S) (b : ℤ)
    (h : ∀ p, U p → (A.stalk p).IsGE b) (w : i+1=j) (hi : i ≤ b) :
    Function.Surjective ((A.intoCochains U).H i) ∧
      Function.Injective ((A.intoCochains U).H j) :=
  A.augment.onSection_H_low U b h (A.isGE_god_on U h)
    (fun _ => A.augment_qiso_on U h) w hi

lemma intoCochains_qisoLE (h : A.IsGE b) (U : Sh S) :
    (A.intoCochains U).QisoLE b :=
  fun i hi =>
    ⟨(A.intoCochains_H_low U b (fun p _ => h p) (sub_add_cancel i 1) (by omega)).2,
     (A.intoCochains_H_low U b (fun p _ => h p) rfl hi).1⟩

end CxSh
end OAI.NumberTheory.Transcendence
