module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbStep
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact

/-!
# Godement-acyclic sheaves

Sky-split = admits a splitting of the coaction, i.e. a retract of
a product of skyscrapers. These are acyclic on every object.
Also Leray quasi-isomorphism, idempotence on cohomology,
compatibility with composition and adjunction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site}

namespace AbSh

/-- Acyclic for sections over U, tested on the explicit
Godement resolution. -/
def ExactOn (A : AbSh S) (U : Sh S) : Prop :=
  ∀ n, Function.Exact (A.δ U n) (A.δ U (n+1))

def SkySplit (A : AbSh S) : Prop :=
  ∃ r : A.sky.Hom A, r.comp A.coact = .id _

namespace SkySplit

variable {A : AbSh S}

section

variable (r : A.sky.Hom A) (h : r.comp A.coact = .id _)

/-- Extra degeneracy (at the right). -/
def degen (n : ℕ) : (A.step (n+1)).Hom (A.step n) :=
  Nat.rec (motive := fun n => (A.step (n+1)).Hom (A.step n))
    r.sky (fun _ s => s.sky) n

include h in
lemma degen_last (n : ℕ) :
    (degen r n).comp (A.coface (Fin.last _)) = .id _ := by
  induction n with
  | zero =>
    change r.sky.comp A.coact.sky = _
    rw [← Hom.sky_comp, h, Hom.sky_id]
    rfl
  | succ n ih =>
    change (degen r n).sky.comp (A.coface (Fin.last _)).sky = _
    rw [← Hom.sky_comp, ih, Hom.sky_id]
    rfl

lemma degen_castSucc {n : ℕ} (i : Fin (n+2)) :
    (degen r (n+1)).comp (A.coface i.castSucc) = (A.coface i).comp (degen r n) := by
  have h0 (m : ℕ) : (degen r (m+1)).comp (A.coface 0) = (A.coface 0).comp (degen r m) := by
    rw [coface_zero, coface_zero]
    exact (degen r m).coact.symm
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact h0 _
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim ..
    change r.sky.sky.comp A.sky.coact.sky = A.coact.sky.comp r.sky
    rw [← Hom.sky_comp, ← Hom.sky_comp, r.coact]
  | succ n ih =>
    cases i using Fin.cases
    · exact h0 _
    rename_i i
    change (degen r (n+1)).sky.comp (A.coface i.castSucc).sky =
      (A.coface i).sky.comp (degen r n).sky
    rw [← Hom.sky_comp, ← Hom.sky_comp, ih]

include h

lemma degen_δ (U : Sh S) (n : ℕ) (x : A.Cell U (n+1)) :
    (degen r (n+1)).onSection U (A.δ U (n+1) x) =
      A.δ U n ((degen r n).onSection U x) + Cx.sign ((n+2 : ℕ) : ℤ) • x := by
  have w (i : Fin (n+2)) :
      (degen r (n+1)).onSection U ((A.coface i.castSucc).onSection U x) =
        (A.coface i).onSection U ((degen r n).onSection U x) :=
    congrArg (fun f => f.onSection U x) (degen_castSucc r i)
  have e :
      (degen r (n+1)).onSection U ((A.coface (Fin.last _)).onSection U x) = x :=
    congrArg (fun f => f.onSection U x) (degen_last r h (n+1))
  rw [δ_apply, Cx.Semi.map_alt, Cx.Semi.alt_last, e, δ_apply]
  simp only [w]

end

lemma exactOn (ha : A.SkySplit) (U : Sh S) : A.ExactOn U := by
  obtain ⟨r,h⟩ := ha
  intro n x
  constructor
  · intro hx
    have e := degen_δ r h U n x
    rw [hx, map_zero, eq_comm, ← eq_neg_iff_add_eq_zero] at e
    exact ⟨-(Cx.sign ((n+2 : ℕ) : ℤ) • (degen r n).onSection U x),
      by rw [map_neg, map_zsmul, e]; simp⟩
  · rintro ⟨y,rfl⟩
    exact δ_δ ..

end SkySplit
end AbSh

namespace Geom

variable {A : AbSh S} {B : AbSh T}
variable (f : Geom S T)

lemma pushAb_ext {u v : B.Hom (f.pushAb A)}
    (h : ∀ p x, (f.counitAb A).app p (u.app (f p) x) = (f.counitAb A).app p (v.app (f p) x)) :
    u = v := by
  let g (m : B.Hom (f.pushAb A)) : B.sheets.Hom (f.pushSheets A.sheets) := ⟨_,m.map⟩
  have e : g u = g v := f.push_ext h
  exact AbSh.Hom.ext (funext fun q => AddMonoidHom.ext fun x => congrArg (fun w => w q x) e)

def transposeAb (u : (f.pullAb B).Hom A) : B.Hom (f.pushAb A) :=
  (f.adjoint (AbSh.Arrow.ofHom f u).flatCx rfl).term 0

lemma counit_transposeAb (u : (f.pullAb B).Hom A) (p x) :
    (f.counitAb A).app p ((f.transposeAb u).app (f p) x) = u.app p x :=
  congrArg (fun w => w.f 0 x)
    (eq_of_heq (CxSh.Arrow.congr_heq_app
      (f.counit_adjoint (AbSh.Arrow.ofHom f u).flatCx rfl) p))

end Geom

namespace AbSh

variable {A : AbSh S}

lemma SkySplit.push (ha : A.SkySplit) (f : Geom S T) : (f.pushAb A).SkySplit := by
  obtain ⟨r,h⟩ := ha
  let v := Arrow.ofHom f (f.counitAb A)
  let u := r.comp v.sky.hom
  refine ⟨f.transposeAb u, f.pushAb_ext fun p x => ?_⟩
  change (f.counitAb A).app p
    ((f.transposeAb u).app (f p) ((f.pushAb A).coact.app (f p) x)) = _
  rw [f.counit_transposeAb]
  exact (congrArg (r.app p) (v.coact_app p x).symm).trans
    (congrArg (fun w => w.app p (v.app p x)) h)

lemma SkySplit.of_retract {B : AbSh S} (hb : B.SkySplit) (i : A.Hom B) (p : B.Hom A)
    (w : p.comp i = .id _) : A.SkySplit := by
  obtain ⟨r,h⟩ := hb
  refine ⟨(p.comp r).comp i.sky, ?_⟩
  change (p.comp r).comp (i.sky.comp A.coact) = _
  rw [← i.coact]
  change p.comp ((r.comp B.coact).comp i) = _
  rw [h]
  exact w

open Site (G) in
lemma skySplit_sky (A : AbSh S) : A.sky.SkySplit := by
  let X := fun p => (A.stalk p : Type _)
  refine ⟨⟨fun _ => G.mapAddHom (fun _ => G.extractAddHom), G.sheets_map _⟩, ?_⟩
  refine Hom.ext (funext fun p => AddMonoidHom.ext fun x => ?_)
  change G.map (fun _ => G.extract) ((G.sheets X).coact p x) = x
  rw [G.coact_sheets]
  exact G.map_extract_dup x

lemma skySplit_step (A : AbSh S) (n : ℕ) : (A.step n).SkySplit := by
  cases n with
  | zero => exact A.skySplit_sky
  | succ n => exact (A.step n).skySplit_sky

end AbSh

namespace CxSh

namespace Tower

open Cx.Tower (vdeg)

variable {X : ℕ → CxSh S} (T : Tower X) {B : AbSh S}

lemma term_ext (i) {f g : B.Hom (T.tot.term i)}
    (h : ∀ n, (T.component i n).comp f = (T.component i n).comp g) : f = g := by
  have e : (⟨_,f.map⟩ : B.sheets.Hom (T.tot.sheets i)) = ⟨_,g.map⟩ :=
    T.sheets_ext_proj fun p x =>
      Cx.Tower.tot_ext fun n => congrArg (fun w => w.app p x) (h n)
  exact AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x =>
    congrArg (fun w => w p x) e)

lemma exists_lift_term (i)
    (f : ∀ n, B.Hom ((X n).term (vdeg i n))) :
    ∃ g : B.Hom (T.tot.term i), ∀ n, (T.component i n).comp g = f n := by
  let z : ∀ p, B.stalk p →+ (T.stalk p).tot.E i :=
    fun p => (T.stalk p).packAdd (fun n => (f n).app p)
  let r := T.liftSheets B.sheets (fun p => z p) (fun n => (f n).map)
  have e (p x) : (T.proj p).f i (r p x) = z p x := T.proj_liftSheets ..
  have rz (p) : r p 0 = 0 := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    refine T.good_ext_proj (r.map (B.sheets.good_zero U)) (Sheets.good_zero _ U) ?_ p x
    intro q y
    change (T.proj q).f i (r q 0) = (T.proj q).f i 0
    rw [e, map_zero, map_zero]
  have ra (p) (x y) : r p (x+y) = r p x + r p y := by
    obtain ⟨W,w,s,t,rfl,rfl⟩ := B.flatCx.chartEval_surj₂ B.flatCx 0 0 x y
    have gs := (B.flatCx.map_sectionEval s).good
    have gt := (B.flatCx.map_sectionEval t).good
    refine T.good_ext_proj (r.map (gs.add gt))
      ((r.map gs).add (r.map gt)) ?_ p w
    intro q v
    simp only [Pi.add_apply, e, map_add]
    exact (map_add (z q) _ _)
  exact ⟨⟨fun p => ⟨⟨r p,rz p⟩,ra p⟩, r.map⟩, fun n =>
    AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x =>
      congrArg (Cx.Tower.eval n) (e p x))⟩

lemma skySplit_term (i)
    (h : ∀ n, ((X n).term (vdeg i n)).SkySplit) :
    (T.tot.term i).SkySplit := by
  choose r hr using h
  obtain ⟨g,w⟩ := T.exists_lift_term i (fun n => (r n).comp (T.component i n).sky)
  refine ⟨g,T.term_ext i (fun n => ?_)⟩
  rw [← AbSh.Hom.comp_assoc, w, AbSh.Hom.comp_assoc, ← AbSh.Hom.coact,
    ← AbSh.Hom.comp_assoc, hr]
  rfl

end Tower

lemma skySplit_god (A : CxSh S) (i) : (A.god.term i).SkySplit :=
  A.cosimp.tower.skySplit_term i fun n => (A.term _).skySplit_step n

lemma skySplit_Rpush (A : CxSh S) (f : Geom S T) (i) :
    ((f.Rpush A).term i).SkySplit :=
  (A.skySplit_god i).push f

lemma intoCochains_qiso_local (A : CxSh S) (U : Sh S)
    {b} (hb : ∀ p, U p → (A.stalk p).IsGE b)
    (h : ∀ i, (A.term i).ExactOn U) :
    (A.intoCochains U).Qiso := by
  apply (A.cochainUnpack_qiso U).cancel_left
  rw [cochainUnpack_into]
  refine Cx.Tower.qiso_aug _ _ (b := b) ?_ (fun i => (A.term i).aug_injective U) ?_ ?_
  · exact fun n i hi => (Hom.id A).test_step_onSection (.id _) U .trivial i
      (fun p x => hb p x i hi) n
  · intro i
    rw [tower_d_f]
    exact (A.term i).exact_aug U
  · intro n i
    rw [tower_d_f, tower_d_f]
    exact h i n

lemma intoCochains_qiso (A : CxSh S) (hb : A.BoundedBelow) (U : Sh S)
    (h : ∀ i, (A.term i).ExactOn U) :
    (A.intoCochains U).Qiso := by
  obtain ⟨_,hb⟩ := hb
  exact A.intoCochains_qiso_local U (fun p _ => hb p) h

lemma intoRsections_qiso (A : CxSh S) (hb : A.BoundedBelow)
    (h : ∀ i, (A.term i).ExactOn (Sh.const S Unit)) :
    A.intoRsections.Qiso :=
  A.intoCochains_qiso hb _ h

lemma god_intoCochains_qiso (A : CxSh S) (h : A.BoundedBelow) (U : Sh S) :
    (A.god.intoCochains U).Qiso :=
  A.god.intoCochains_qiso h.god U fun i => (A.skySplit_god i).exactOn U

lemma god_intoRsections_qiso (A : CxSh S) (h : A.BoundedBelow) :
    A.god.intoRsections.Qiso :=
  A.god_intoCochains_qiso h _

end CxSh

namespace Geom

variable (f : Geom S T) {A : CxSh S}

lemma pushToR_qiso_of_often
    (h : ∀ q, Site.OftenChart q fun U => (A.intoCochains (f.overSh U)).Qiso) :
    (f.pushToR A).Qiso :=
  fun q i => A.augment.test_H_push_of_often (.id _) f .bij q i ((h q).mono fun _ d => d i)

lemma pushToR_qiso (h : ∀ U, (A.intoCochains (f.overSh U)).Qiso) :
    (f.pushToR A).Qiso :=
  A.augment.qiso_push f h

lemma pushToR_qiso_of_exactOn (hb : A.BoundedBelow)
    (h : ∀ U i, (A.term i).ExactOn (f.overSh U)) :
    (f.pushToR A).Qiso :=
  f.pushToR_qiso fun U => A.intoCochains_qiso hb _ (h U)

lemma Rpush_intoCochains_qiso (h : A.BoundedBelow) (U : Sh T) :
    ((f.Rpush A).intoCochains U).Qiso :=
  (f.Rpush A).intoCochains_qiso (h.Rpush f) U fun i => (A.skySplit_Rpush f i).exactOn U

lemma lerayOn_qiso (h : A.BoundedBelow) (U : Sh T) :
    (f.lerayOn A U).Qiso :=
  (f.Rpush_intoCochains_qiso h U).comp (f.sectionsPush_qiso A.god U)

lemma leray_qiso (h : A.BoundedBelow) : (f.leray A).Qiso :=
  (f.Rpush_intoCochains_qiso h _).comp (f.globalToPush_qiso A.god)

lemma Rcounit_rg_qiso (h : A.BoundedBelow) : (f.Rcounit A).rg.Qiso :=
  (f.leray_qiso h).cancel_right (by rw [rg_Rcounit_leray]; exact A.god_intoRsections_qiso h)

variable {R : Site} (g : Geom T R)

lemma composePush_bijective (A : CxSh S) (p i) :
    Function.Bijective (((f.composePush g A).app p).f i) :=
  Function.bijective_iff_has_inverse.mpr ⟨((f.composePushInv g A).app p).f i,
    fun x => congrArg (fun u => (u.app p).f i x) (f.composePushInv_comp g A),
    fun x => congrArg (fun u => (u.app p).f i x) (f.composePush_comp_inv g A)⟩

lemma composePush_qiso (A : CxSh S) : (f.composePush g A).Qiso :=
  fun p => Cx.Hom.qiso_of_bijective _ (f.composePush_bijective g A p)

lemma composeR_qiso (h : A.BoundedBelow) : (f.composeR g A).Qiso :=
  (g.pushToR_qiso (fun _ => f.Rpush_intoCochains_qiso h _)).comp (f.composePush_qiso g A.god)

end Geom

namespace CxSh

lemma augment_onCochains_H (A : CxSh S) (h : A.BoundedBelow) (U : Sh S) (i) :
    (A.augment.onCochains U).H i = (A.god.intoCochains U).H i := by
  have w (x : (A.god.cochains U).H i) :
      (A.augment.god.onCochains U).H i x = (A.god.augment.onCochains U).H i x := by
    obtain ⟨x,rfl⟩ := ((A.augment_qiso h).onCochains U i).2 x
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply (g := _) (f := (A.augment.onCochains U).H i),
        ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, ← Hom.onCochains_comp, ← Hom.onCochains_comp,
        ← A.augment.augment]
  ext x
  apply (A.god.god_intoCochains_qiso h.god U i).1

  have nat (u : A.god.Hom A.god.god) :
      (A.god.god.intoCochains U).H i ((u.onSection U).H i x) =
        (u.onCochains U).H i ((A.god.intoCochains U).H i x) := by
    simpa using Cx.Hom.congr_H (u.intoCochains U) x
  exact (nat A.augment.god).trans ((w _).trans (nat A.god.augment).symm)

lemma augment_rg_H (A : CxSh S) (h : A.BoundedBelow) (i) :
    A.augment.rg.H i = A.god.intoRsections.H i :=
  A.augment_onCochains_H h _ _

end CxSh

namespace Geom

variable (f : Geom S T) {A : CxSh S}

lemma leray_Radjoint_H (h : A.BoundedBelow) {B : CxSh T}
    (u : B.Arrow A) (hu : u.base = f) (i x) :
    (f.leray A).H i (u.rg.H i x) =
      (f.Radjoint u hu).rg.H i x := by
  apply (f.Rcounit_rg_qiso h i).1
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, rg_Rcounit_leray, ← A.augment_rg_H h,
      ← AddMonoidHom.comp_apply ((f.Rcounit A).rg.H i), ← Cx.Hom.comp_H,
      ← CxSh.Hom.rg_arrow (f.Radjoint u hu), ← CxSh.Arrow.rg_comp, Rcounit_Radjoint,
      CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

end Geom
end OAI.NumberTheory.Transcendence
