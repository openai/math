module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.FilteredRG
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Joint
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-!
# Shape of logarithmic purity

For a complex of sheaves L with a weight filtration W, a comparison
to another complex R, a conjugation σ on R, we package the following
desired conclusions:
* the clever truncation τ on L includes into W by a quasi-isomorphism
  at every index;
* via this inclusion and the comparison, identify the associated
  graded for W with that of τ on R. On H^i of the mth graded piece
  the Hodge filtration (stupid cut on L) is strictly opposed with
  its σ-conjugate for weight m+i.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh.Log

open Function

variable {S : Site}
variable {L : CxSh S} {R : CxSh S} {U : CxSh S}

/-! ## API -/

abbrev gr (W : L.WFil) (m : ℤ) :=
  (W m).subquot (W (m-1))

abbrev truncGr (L : CxSh S) (m : ℤ) :=
  gr (WFil.trunc L) m

abbrev truncMap (f : L.Hom R) (m : ℤ) : (truncGr L m).Hom (truncGr R m) :=
  f.subquot (truncLE.mapsTo' f m) (truncLE.mapsTo' f (m-1))

abbrev weightMap {W : L.WFil} (le : WFil.trunc L ≤ W)
    (m : ℤ) : (truncGr L m).Hom (gr W m) :=
  (Hom.id L).subquot (Hom.mapsTo_id.mpr (le m)) (Hom.mapsTo_id.mpr (le (m-1)))

abbrev cutFil (W : L.WFil) (p : ℤ) : (L.cut p).cx.WFil where
  toFun m := (W m).comap (L.cut p).ι
  monotone' _ _ h x i _ a := W.monotone h x i a

lemma mapsTo_cutFil (W : L.WFil) (p m : ℤ) :
    (L.cut p).ι.MapsTo (cutFil W p m) (W m) :=
  fun _ _ _ a => a

abbrev cutMap (W : L.WFil) (p m : ℤ) :
    (gr (cutFil W p) m).Hom (gr W m) :=
  (L.cut p).ι.subquot (mapsTo_cutFil W p m) (mapsTo_cutFil W p (m-1))

structure Models (W : L.WFil) : Prop where
  positive : W.Positive
  le : WFil.trunc L ≤ W
  qi_w (m : ℤ) : (Subcomplex.inclusion (le m)).Qiso

/-- Target purity conclusion at the logarithmic level. -/
structure Opposed (W : L.WFil) (f : L.Hom R) (σ : R.Hom R) : Prop extends Models W where
  qi : f.Qiso
  joint (m i p q : ℤ) (hpq : p + q = m + i + 1) :
    Deligne.Joint ((cutMap W p m).rg.H i) ((cutMap W q m).rg.H i)
      ((weightMap le m).rg.H i) ((truncMap f m).rg.H i) ((truncMap (σ.comp f) m).rg.H i)

lemma Models.weight_qiso {W : L.WFil} (h : Models W) (m : ℤ) :
    (weightMap h.le m).Qiso :=
  Hom.qiso_subquot (truncLE.mono (by omega)) (W.monotone (by omega))
    (h.qi_w m) (h.qi_w (m-1))

lemma trunc_qiso {f : L.Hom R} (h : f.Qiso) (m : ℤ) :
    (truncMap f m).Qiso :=
  Hom.qiso_subquot (truncLE.mono (by omega)) (truncLE.mono (by omega))
    ((truncLE.restrict_qiso' ..).mpr fun x i _ => h x i)
    ((truncLE.restrict_qiso' ..).mpr fun x i _ => h x i)

lemma trunc_comp (f : L.Hom R) (g : R.Hom U) (m : ℤ) :
    truncMap (g.comp f) m = (truncMap g m).comp (truncMap f m) :=
  (Hom.subquot_comp ..).symm

lemma trunc_isLE (L : CxSh S) (m : ℤ) :
    (truncGr L m).IsLE m :=
  Subcomplex.isLE_quot _ truncLE.isLE

private lemma inclusion_qiso {X : Cx} {A : X.Subcomplex} {m}
    (hle : X.truncLE m ≤ A) (h : A.cx.IsHLE m) :
    (Cx.Subcomplex.inclusion hle).Qiso := by
  intro i
  rcases lt_or_ge m i with hi | hi
  · exact Cx.bijective_of_subsingletons _ (Cx.truncLE.isLE.H i hi) (h i hi)
  constructor
  · have := (Cx.truncLE.H_bijective (X := X) hi).1
    rw [← Cx.Subcomplex.ι_inclusion hle, Cx.Hom.comp_H] at this
    exact fun _ _ e => this (congrArg (A.ι.H i) e)
  · rw [Cx.Hom.H_surj_iff]
    intro y hy
    have hc := (A.cycle_iff y).mp hy
    refine ⟨⟨A.val y,(Cx.truncLE.mem _).mpr ⟨fun _ => hc,fun _ => by omega⟩⟩,
      (Cx.Subcomplex.cycle_iff ..).mpr hc, ?_⟩
    change A.cx.Bdry (y-y)
    rw [sub_self]
    exact Cx.bdry_zero

lemma models_of_gr (W : L.WFil) (h0 : L.IsGE 0)
    (bot : ∀ x m i, m < 0 → W m x i = ⊥)
    (top : ∀ x m i, i ≤ m → W m x i = ⊤)
    (hle : ∀ m, (gr W m).IsHLE m) :
    Models W := by
  have ht : WFil.trunc L ≤ W := by
    intro m x i
    rcases le_or_gt i m with hi | hi
    · rw [top x m i hi]
      exact le_top
    · exact (Cx.truncLE.obj_of_gt (X := L.stalk x) hi).le.trans bot_le
  refine ⟨⟨h0, fun m hm x i => bot x m i hm, fun m i hi x => top x m i hi.le⟩,ht,?_⟩
  intro m x
  refine inclusion_qiso (ht m x) ?_
  have hb (m : ℤ) (hm : m < 0) : (W m x).cx.IsHLE m :=
    Cx.IsLE.H fun i _ => (W m x).cx_zero_iff.mpr (bot x m i hm)
  rcases lt_or_ge m (-1) with hm | hm
  · exact hb m (by omega)
  induction m, hm using Int.leInduction with
  | base => exact hb _ (by omega)
  | succ n _ ih =>
    intro i hi
    have h := Subcomplex.shortExact_subquot
      (W.monotone (show n + 1 - 1 ≤ n + 1 by omega)) x
    exact Cx.zero_of_exact_zero (h.les.mid i)
      (by rw [add_sub_cancel_right]; exact ih i (by omega)) (hle (n+1) x i hi)

/-! ### Stalk calculation -/

def truncClass (L : CxSh S) (m : ℤ) (x : S.pt) :
    (L.stalk x).H m ≃+ ((truncGr L m).stalk x).H m :=
  let h := (Subcomplex.shortExact_subquot
    (truncLE.mono (X := L) (show m-1 ≤ m by omega)) x).les
  (AddEquiv.ofBijective ((L.truncLE m).ι.app x |>.H m) (truncLE.qisoLE x m le_rfl)).symm.trans
    (AddEquiv.ofBijective _ ⟨
      Cx.inj_of_exact_zero (h.mid m) (truncLE.isLE.H x m (by omega)),
      Cx.surj_of_exact_zero (h.right rfl) (truncLE.isLE.H x _ (by omega))⟩)

variable {x : S.pt} {m : ℤ}

lemma mem_trunc {a} (ha : (L.stalk x).Cycle (i := m) a) :
    a ∈ L.truncLE m x m :=
  (Cx.truncLE.mem _).mpr ⟨fun _ => ha, fun _ => by omega⟩

abbrev project (W : L.WFil) (x : S.pt) (m : ℤ) :=
  ((W m).πsq (W (m-1))).app x

lemma truncClass_cl {a} (ha : (L.stalk x).Cycle (i := m) a) :
    truncClass L m x ((L.stalk x).cl a) =
      ((truncGr L m).stalk x).cl ((project (WFil.trunc L) x m).f m ⟨a,mem_trunc ha⟩) := by
  let b : ((L.truncLE m).cx.stalk x).E m := ⟨a,mem_trunc ha⟩
  have hb : ((L.truncLE m).cx.stalk x).Cycle b :=
    ((L.truncLE m x).cycle_iff b).mpr ha
  rw [truncClass, AddEquiv.trans_apply]
  refine Eq.trans (congrArg _ (AddEquiv.symm_apply_eq _ |>.mpr
    (((L.truncLE m).ι.app x).H_cl hb).symm)) ?_
  exact (project (WFil.trunc L) x m).H_cl hb

lemma cycle_project {W : L.WFil} {a} (ha : (L.stalk x).Cycle (i := m) a) (h : a ∈ W m x m) :
    ((gr W m).stalk x).Cycle ((project W x m).f m ⟨a,h⟩) :=
  Cx.Cycle.map (((W m x).cycle_iff ⟨a,h⟩).mpr ha) _

lemma on_truncClass_cl (f : L.Hom R) {V : R.WFil}
    (h : ∀ m, f.MapsTo (L.truncLE m) (V m))
    {a} (ha : (L.stalk x).Cycle (i := m) a) :
    ((f.subquot (h m) (h (m-1))).app x).H m (truncClass L m x ((L.stalk x).cl a)) =
      ((gr V m).stalk x).cl
        ((project V x m).f m ⟨(f.app x).f m a,h m x (mem_trunc ha)⟩) := by
  rw [truncClass_cl ha, Cx.Hom.H_cl _ (cycle_project (W := WFil.trunc L) ha (mem_trunc ha))]
  exact congrArg _ (Cx.Hom.congr_f
    (congrArg (fun g => Hom.app g x) (Hom.subquot_πsq (h m) (h (m-1))))
    ⟨a,mem_trunc ha⟩)

lemma truncMap_class (f : L.Hom R) (y : (L.stalk x).H m) :
    ((truncMap f m).app x).H m (truncClass L m x y) =
      truncClass R m x ((f.app x).H m y) := by
  obtain ⟨a,ha,rfl⟩ := Cx.cl_surj y
  rw [(f.app x).H_cl ha, truncClass_cl (ha.map _)]
  exact on_truncClass_cl f (V := WFil.trunc R) (truncLE.mapsTo' f) ha

variable {W : L.WFil}

def Models.grClass (h : Models W) (m) (x) :
    (L.stalk x).H m ≃+ ((gr W m).stalk x).H m :=
  (truncClass L m x).trans (AddEquiv.ofBijective _ (h.weight_qiso m x m))

lemma weightMap_class (h : Models W) (y : (L.stalk x).H m) :
    ((weightMap h.le m).app x).H m (truncClass L m x y) = h.grClass m x y :=
  rfl

lemma Models.grClass_cl (h : Models W) {a} (ha : (L.stalk x).Cycle (i := m) a) :
    h.grClass m x ((L.stalk x).cl a) =
      ((gr W m).stalk x).cl ((project W x m).f m ⟨a,h.le m x m (mem_trunc ha)⟩) :=
  on_truncClass_cl (Hom.id L) (V := W) (fun m => Hom.mapsTo_id.mpr (h.le m)) ha

/-! ### Recognizing the cut -/

structure IsCut (f : L.Hom R) (p : ℤ) : Prop where
  ge : L.IsGE p
  bijective (x : S.pt) (i : ℤ) (hi : p ≤ i) : Bijective ((f.app x).f i)

variable {f : L.Hom R} {p : ℤ}

def IsCut.factor (h : IsCut f p) :
    L.Hom (R.cut p).cx :=
  (R.cut p).lift f fun x i a => (Cx.cut.mem _).mpr fun hi => by
    rw [(h.ge x i (by omega)).elim a 0, map_zero]

lemma IsCut.comm (h : IsCut f p) :
    (R.cut p).ι.comp h.factor = f :=
  rfl

lemma IsCut.qiso (h : IsCut f p) : h.factor.Qiso := by
  intro x
  refine Cx.Hom.qiso_of_bijective _ fun i => ?_
  rcases lt_or_ge i p with hi | hi
  · exact Cx.bijective_of_subsingletons _ (h.ge x i hi) (cut.isGE x i hi)
  · have b : Bijective (((R.cut p).ι.app x).f i) := Cx.cut.val_bijective hi
    exact (b.of_comp_iff' _).mp (h.bijective x i hi)

def IsCut.equiv (h : IsCut f p) (i) :
    L.Rsections.H i ≃+ ((R.cut p).cx.Rsections.H i) :=
  AddEquiv.ofBijective _ (h.qiso.rg i)

lemma IsCut.ι_equiv (h : IsCut f p) (i) (x) :
    (R.cut p).ι.rg.H i (h.equiv i x) = f.rg.H i x := by
  conv_rhs => rw [← h.comm, Hom.rg_comp, Cx.Hom.comp_H]
  rfl

private lemma bijective_induced {X : Cx} {Y : Cx} (f : X ⟶ₖ Y)
    (A A' : Y.Subcomplex) (i : ℤ) (hf : Surjective (f.f i))
    (h : f.MapsTo (A.comap f) A) (h' : f.MapsTo (A'.comap f) A') :
    Bijective ((f.subquot h h').f i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z,rfl⟩ := Cx.Subcomplex.πsq_surjective _ _ _ x
    exact (Cx.Subcomplex.πsq_eq_zero ..).mpr
      ((A.πsq_eq_zero A' ((f.restrict h).f i z)).mp hx)
  · intro y
    obtain ⟨z,rfl⟩ := A.πsq_surjective A' i y
    rcases z with ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := hf z
    exact ⟨(Cx.Subcomplex.πsq _ _).f i ⟨w,hz⟩,rfl⟩

lemma isCut_cutMap (W : L.WFil) (p m) : IsCut (cutMap W p m) p where
  ge := Subcomplex.isGE_quot _ (Subcomplex.isGE_cx _ cut.isGE)
  bijective x _ hi :=
    bijective_induced _ _ _ _ (Cx.cut.val_bijective hi).2
      (mapsTo_cutFil W p m x) (mapsTo_cutFil W p (m-1) x)

/-! ### Factorization across the comparison quasi-isomorphism

In the situation of an arrow from a complex in degrees ≤ m to one in
degrees ≥ m, we can check equalities on stalk cohomology in degree m.
And we can factor through any quasi-isomorphism to another complex
in degrees ≤ m, by truncating and inverting a strict isomorphism.
-/

private lemma overlap_ext {A : Cx} {B : Cx} {a b : A ⟶ₖ B}
    (hA : A.IsLE m) (hB : B.IsGE m)
    (h : ∀ y, a.H m y = b.H m y) :
    a = b := by
  refine Cx.Hom.ext fun i x => ?_
  rcases lt_trichotomy i m with hi | rfl | hi
  · exact (hB i hi).elim ..
  · have hx := hA.cycle x
    have e := h (A.cl x)
    rwa [a.H_cl hx,b.H_cl hx,Cx.cl_eq_cl (hx.map _) (hx.map _),hB.bdry_iff,sub_eq_zero] at e
  · rw [(hA i hi).elim x 0, map_zero, map_zero]

private lemma corner_bijective {A : Cx} {B : Cx} {a : A ⟶ₖ B}
    (hA : A.IsLE m) (hB : B.IsLE m)
    (kA : A.IsGE m) (kB : B.IsGE m)
    (ha : a.Qiso) (i : ℤ) :
    Bijective (a.f i) := by
  rcases lt_trichotomy i m with hi | rfl | hi
  · exact Cx.bijective_of_subsingletons _ (kA i hi) (kB i hi)
  · constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      exact (kA.bdry_iff x).mp ((a.H_inj_iff i).mp (ha i).1 x (hA.cycle x)
        ((kB.bdry_iff _).mpr hx))
    · intro y
      obtain ⟨x,_,hx⟩ := (a.H_surj_iff i).mp (ha i).2 y (hB.cycle y)
      exact ⟨x,sub_eq_zero.mp ((kB.bdry_iff _).mp hx)⟩
  · exact Cx.bijective_of_subsingletons _ (hA i hi) (hB i hi)

variable {T : Site} {Y : CxSh T}

lemma factor (hl : L.IsLE m) (hr : R.IsLE m) (hy : Y.IsGE m) (hf : f.Qiso)
    (f' : L.Hom R) (u : L.Arrow Y) (t : Y.Hom Y)
    (h : ∀ q a b, (f'.app (u.base q)).H m a = (f.app (u.base q)).H m b →
      (t.app q).H m ((u.app q).H m a) = (u.app q).H m b) :
    ∃ v : R.Arrow Y, v.comp f.arrow = u ∧ v.comp f'.arrow = t.arrow.comp u := by
  let g := f.mapQuot (truncGEKer.mapsTo' f m)
  have hg : g.Qiso := (truncGE.mapQuot_qiso' ..).mpr fun x i _ => hf x i
  have hb x := corner_bijective (Cx.truncGE.isLE (hl x)) (Cx.truncGE.isLE (hr x))
    Cx.truncGE.isGE Cx.truncGE.isGE (hg x)
  let w := (g.binv hb).comp (R.truncGEKer m).π
  have hw : w.comp f = (L.truncGEKer m).π := by
    have e : g.comp (L.truncGEKer m).π = _ := Hom.mapQuot_π ..
    unfold w
    rw [Hom.comp_assoc, ← e, ← Hom.comp_assoc, Hom.binv_comp, Hom.id_comp]
  let d := truncGE.descArrow u hy
  let v := d.comp w.arrow
  have base : v.base = u.base := Geom.id_comp _
  let vv q : (R.stalk (u.base q)) ⟶ₖ Y.stalk q := v.app q
  have app q : (vv q).comp (f.app (u.base q)) = u.app q := by
    have e := congrArg (fun a => Hom.app a (u.base q)) hw
    exact congrArg ((d.app q).comp) e
  have app' q : (vv q).comp (f'.app (u.base q)) = (t.app q).comp (u.app q) := by
    refine overlap_ext (hl _) (hy q) (fun a => ?_)
    obtain ⟨b,e⟩ := (hf (u.base q) m).2 ((f'.app (u.base q)).H m a)
    simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply]
    rw [h q a b e.symm, ← e, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, app]
  have e := (Geom.id_comp _).trans base
  exact ⟨v,Arrow.ext e (fun q => heq_of_eq (app q)),
    Arrow.ext (e.trans (Geom.comp_id _).symm) (fun q => heq_of_eq (app' q))⟩

lemma factor_rg (hW : Models W) (hy : Y.IsGE m) (hf : f.Qiso)
    (f' : L.Hom R) (u : (gr W m).Arrow Y) (t : Y.Hom Y)
    (h : ∀ q a b, (f'.app (u.base q)).H m a = (f.app (u.base q)).H m b →
      (t.app q).H m ((u.app q).H m (hW.grClass m _ a)) =
        (u.app q).H m (hW.grClass m _ b))
    (i : ℤ) :
    ∃ d : (truncGr R m).Rsections.H i →+ Y.Rsections.H i,
      (∀ a, d ((truncMap f m).rg.H i a) =
        u.rg.H i ((weightMap hW.le m).rg.H i a)) ∧
      (∀ a, d ((truncMap f' m).rg.H i a) =
        t.rg.H i (u.rg.H i ((weightMap hW.le m).rg.H i a))) := by
  obtain ⟨v,hv,hv'⟩ := factor (trunc_isLE L m) (trunc_isLE R m) hy (trunc_qiso hf m)
    (truncMap f' m) (u.comp (weightMap hW.le m).arrow) t (by
      intro q
      let w := (weightMap hW.le m).app (u.base q)
      change ∀ a b, ((truncMap f' m).app (u.base q)).H m a =
        ((truncMap f m).app (u.base q)).H m b →
        (t.app q).H m (((u.app q).comp w).H m a) =
        ((u.app q).comp w).H m b
      intro a b hab
      obtain ⟨a,rfl⟩ := (truncClass ..).surjective a
      obtain ⟨b,rfl⟩ := (truncClass ..).surjective b
      rw [truncMap_class, truncMap_class] at hab
      simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply, w, weightMap_class hW]
      exact h q a b ((truncClass ..).injective hab))
  refine ⟨v.rg.H i,fun a => ?_,fun a => ?_⟩
  · have e := congrArg (fun s => (Arrow.rg s).H i a) hv
    simpa only [Arrow.rg_comp,Hom.rg_arrow,Cx.Hom.comp_H, AddMonoidHom.comp_apply] using e
  · have e := congrArg (fun s => (Arrow.rg s).H i a) hv'
    simpa only [Arrow.rg_comp,Hom.rg_arrow,Cx.Hom.comp_H, AddMonoidHom.comp_apply] using e

end OAI.NumberTheory.Transcendence.CxSh.Log
