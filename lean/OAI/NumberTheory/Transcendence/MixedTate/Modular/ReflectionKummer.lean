module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionGeometry
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Supports
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence

open Analytic

section

/-! ## Analytic local injectivity and triangular maps -/

variable {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace D]

def GermInj (f : A → B) (x : A) : Prop := ∃ u ∈ 𝓝 x, Set.InjOn f u

omit [TopologicalSpace C] in
lemma GermInj.comp {f : A → B} {g : B → C} {x : A}
    (hg : GermInj g (f x)) (hc : ContinuousAt f x) (hf : GermInj f x) :
    GermInj (g ∘ f) x := by
  obtain ⟨u, hu, hi⟩ := hg
  obtain ⟨v, hv, hj⟩ := hf
  exact ⟨_, inter_mem hv (hc.preimage_mem_nhds hu), fun _ hx _ hy e =>
    hj hx.1 hy.1 (hi hx.2 hy.2 e)⟩

variable [Plots A] [Plots B] [Plots C] [Plots D]

lemma MixedTate.Elliptic.ChartAt.givesIso {f : A → B} {x : A}
    (h : MixedTate.Elliptic.ChartAt f x) : HolIsoAt f x :=
  let ⟨e, hx, hf⟩ := h
  hf ▸ e.holIsoAt hx

namespace Analytic.HolIsoAt

lemma germInj {f : A → B} {x : A} (h : HolIsoAt f x) :
    GermInj f x := h.holImmersionAt.injOn

lemma of_germInj {f : A → B} {x : A} (hf : HolAt f x)
    (hx : HasDim x 1) (hy : HasDim (f x) 1) (hi : GermInj f x) :
    HolIsoAt f x := by
  obtain ⟨e, he⟩ := MixedTate.Elliptic.MCurve.chart_to_complex hx
  have g := e.symm.holIsoAt (e.map_source he)
  have l := e.left_inv he
  rw [← l] at hf hi hy ⊢
  rw [← g.comp_iff]
  obtain ⟨u, hu, hj⟩ := hi.comp g.holAt.continuousAt g.germInj
  have h := hf.comp g.holAt
  exact (MixedTate.Elliptic.MCurve.chartAt_of_univalent h.continuousAt
    (h.eventually.filter_mono nhdsWithin_le_nhds) hu hj hy).givesIso

lemma scalar {f : ℂ → ℂ} {x : ℂ} (hf : HolAt f x) (hd : deriv f x ≠ 0) :
    HolIsoAt f x := by
  refine .of_fderiv_bijective hf ?_
  constructor
  · intro a b e
    apply mul_right_cancel₀ hd
    simpa using e
  · exact fun y => ⟨y / deriv f x, by simp [hd]⟩

lemma triangular [CManifold A] [CManifold C] {a : A} {c : C}
    {f : A → B} {g : A × C → D}
    (hf : HolIsoAt f a) (hg : HolAt g (a, c))
    (hi : HolIsoAt (fun y => g (a, y)) c) :
    HolIsoAt (fun p => (f p.1, g p)) (a, c) := by
  have da := hasDim_cdim a
  have dc := hasDim_cdim c
  have dx := da.prod dc
  have dy := (hf.hasDim_iff.mp da).prod (hi.hasDim_iff.mp dc)
  have h₁ : HolAt (fun p : A × C => f p.1) (a, c) := hf.holAt.comp regAt_fst
  refine .of_immersion_of_hasDim dx dy
    (.of_injective_dHol_of_hasDim dx (h₁.prodMk hg) ?_)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := Tg.split_dHol_prodMk h₁ hg v
  rw [hv, map_zero] at h
  have h₀ : Tg.fst v = 0 := by
    apply hf.bijective_dHol.injective
    rw [map_zero, Tg.fst, dHol_dHol (x := (a,c)) hf.holAt regAt_fst]
    exact congrArg Prod.fst h.symm
  have e := Tg.prod_fst_snd v
  rw [h₀, Tg.prod, map_zero, zero_add] at e
  have h₂ : Tg.snd v = 0 := by
    apply hi.bijective_dHol.injective
    have hy : HolAt (fun y => (a, y)) c := regAt_const.prodMk regAt_id
    rw [map_zero, ← dHol_dHol hg hy, e]
    exact congrArg Prod.snd h.symm
  rw [← e, h₂, map_zero]

lemma triangular_curve [CManifold A] [CManifold C] {a : A} {c : C}
    {f : A → B} {g : A × C → B × D}
    (hg : HolAt g (a, c)) (hf : HolIsoAt f a)
    (base : ∀ p, (g p).1 = f p.1)
    (hx : HasDim c 1) (hy : HasDim (g (a, c)).2 1) (hi : GermInj g (a, c)) :
    HolIsoAt g (a, c) := by
  have e : (fun p => (f p.1, (g p).2)) = g :=
    funext fun p => Prod.ext (base p).symm rfl
  have h := regAt_snd.comp hg
  have half : HolAt (fun y => (a, y)) c := regAt_const.prodMk regAt_id
  rw [← e]
  refine triangular hf h (of_germInj (h.comp half) hx hy ?_)
  obtain ⟨u, hu, hi⟩ := hi
  refine ⟨_, half.continuousAt.preimage_mem_nhds hu, fun x hx y hy e => ?_⟩
  have he : g (a, x) = g (a, y) := Prod.ext (by simp [base]) e
  exact congrArg Prod.snd (hi hx hy he)

end Analytic.HolIsoAt

end

/-! ## Analytic charts in the smooth site -/

open AlgebraicGeometry CategoryTheory

variable {X Y B : SmFT ℚ}

namespace SmFT

lemma étAt_iff_holIsoAt (f : X ⟶ Y) (x : X.cp) :
    ÉtAt f x ↔ HolIsoAt f.cp x :=
  f.base.hom.etaleAt_iff_holIsoAt f.base.over (X.π.smoothAt _) (Y.π.smoothAt _)

lemma Hom.hol_cp (f : X ⟶ Y) (x : X.cp) : HolAt f.cp x :=
  f.base.regAt_pt _

def cpSplit (x : (X.prod Y).cp) : X.cp × Y.cp := ((fst ..).cp x, (snd ..).cp x)

lemma iso_cpSplit (x : (X.prod Y).cp) : HolIsoAt cpSplit x :=
  HolIsoAt.ofHomeomorph (SFT.prodPtHomeo _ _ _)
    (SFT.regAt_prodPtHomeo _) (SFT.regAt_prodPtHomeo_symm _)

lemma iso_cpPair (p : X.cp × Y.cp) : HolIsoAt (fun q => cpPair q.1 q.2) p :=
  HolIsoAt.ofHomeomorph (SFT.prodPtHomeo _ _ _).symm
    (SFT.regAt_prodPtHomeo_symm _) (SFT.regAt_prodPtHomeo _)

lemma ZOpen.eventually {p : X.cp → Prop} (h : ZOpen p) {x : X.cp} (hx : p x) :
    ∀ᶠ y in 𝓝 x, p y := by
  obtain ⟨u, e⟩ := h
  have hc : Continuous (fun x : X.cp => x.supp) :=
    Scheme.pt.continuous_support.comp continuous_subtype_val
  filter_upwards [hc.continuousAt.preimage_mem_nhds
      (u.isOpen.mem_nhds ((e x).mpr hx))] with y hy
  exact (e y).mp hy

open DAgm.Relative Standard

/-- A regular function on an open set. -/
structure CPRegular (p : X.cp → Prop) (v : X.cp → ℂ) : Prop where
  isOpen : ZOpen p
  exists_raw : ∃ a : X.X.Raw, ∀ x, p x → X.X.RegAt x.supp a ∧ x.val.eval a = v x

namespace CPRegular

variable {p : X.cp → Prop} {v : X.cp → ℂ}

lemma of_eval {W : Scheme.{0}} (hp : ZOpen p) (f : X.X ⟶ W) (a : W.Raw)
    (hs : ∀ x, p x → W.RegAt (f x.supp) a)
    (he : ∀ x, p x → (f.pt x.val).eval a = v x) :
    CPRegular p v :=
  ⟨hp, f.rawMap a, fun x h =>
    ⟨(hs x h).map f _, (Scheme.pt.eval_pt ..).symm.trans (he x h)⟩⟩

lemma holAt (h : CPRegular p v) {x} (hx : p x) : HolAt v x := by
  obtain ⟨a, ha⟩ := h.exists_raw
  exact ((Scheme.pt.regAt_eval (ha x hx).1).comp regAt_subtype_val).congr
    ((h.isOpen.eventually hx).mono fun y hy => (ha y hy).2)

lemma pre (h : CPRegular p v) (f : Y ⟶ X) : CPRegular (p ∘ f.cp) (v ∘ f.cp) := by
  obtain ⟨a, ha⟩ := h.exists_raw
  exact of_eval (h.isOpen.pre f) f.base.hom a (fun y hy => (ha _ hy).1)
    (fun y hy => (ha _ hy).2)

lemma line (h : CPRegular p v) (hp : ∀ x, p x) :
    ∃ f : X ⟶ L, ∀ x, valL (f.cp x) = v x := by
  obtain ⟨a, ha⟩ := h.exists_raw
  have hreg : X.X.RegOn (⊤ : X.X.Opens) a := by
    intro y _
    obtain ⟨x, rfl⟩ := X.cp_surj y
    exact (ha x (hp x)).1
  obtain ⟨s, hs⟩ := hreg.exists_section
  refine ⟨X.lineOf s, fun x => ?_⟩
  rw [valL_lineOf, ← Scheme.pt.evalOs_germOs_top]
  exact (congrArg (↑x : X.X.pt ℂ).evalOs (hs x.supp trivial)).trans (ha x (hp x)).2

lemma torus (h : CPRegular p v) (hp : ∀ x, p x) (hne : ∀ x, v x ≠ 0) :
    ∃ f : X ⟶ T, ∀ x, (valT (f.cp x) : ℂ) = v x := by
  obtain ⟨f, hf⟩ := h.line hp
  obtain ⟨g, rfl⟩ := imm_punct.factor f (fun x => by rw [mem_range_punct, hf]; exact hne x)
  exact ⟨g, fun x => by rw [← valL_punct, ← cp_comp, hf]⟩

lemma coord (h : CPRegular p v) {s : X.cp → Prop} {b : X ⟶ B}
    (safe : ∀ x, s x → p x) (zero : ∀ x, s x → v x = 0)
    (iso : ∀ x, s x → HolIsoAt (fun y => (b.cp y, v y)) x) :
    Coord s b v := by
  obtain ⟨U, j, hj, ej⟩ := h.isOpen.chart
  obtain ⟨f, hf⟩ := (h.pre j).line (fun u => (ej _).mp ⟨u, rfl⟩)
  let t := pair (j ≫ b) f
  refine Coord.of_local (t := t) zero hj (fun x hx => (ej x).mpr (safe x hx))
    (pair_fst ..) (fun u => by rw [value_pair]; exact hf u) fun u hu => ?_
  have hi := (iso _ hu).comp ((étAt_iff_holIsoAt ..).mp (hj.ét.atCp u))
  have hs (z : (Total B).cp) : HolIsoAt (Prod.map id valL ∘ cpSplit) z := by
    refine HolIsoAt.comp ?_ (iso_cpSplit z)
    exact HolIsoAt.id.prodMap (HolIsoAt.ofHomeomorph (A1.anHomeomorph _)
      (A1.regAt_anHomeomorph _) (A1.regAt_anHomeomorph_symm _ _))
  rw [étAt_iff_holIsoAt, ← (hs _).postcomp_iff (t.hol_cp u).continuousAt]
  refine hi.congr (.of_forall fun y => ?_)
  simp [cpSplit, t, cp_comp, hf]

end CPRegular
end SmFT

open SmFT

namespace DAgm.Relative.DoubleCover

variable {f : X ⟶ Y} {r : X ⟶ X} (H : DoubleCover f r) {x : X.cp}
include H

lemma inj_away (hx : r.cp x ≠ x) : GermInj f.cp x := by
  obtain ⟨u, hu, v, hv, hd⟩ := Filter.disjoint_iff.mp (disjoint_nhds_nhds.mpr hx)
  refine ⟨_, inter_mem hv ((r.hol_cp x).continuousAt.preimage_mem_nhds hu),
    fun a ha b hb e => (H.fiber _ _ e).resolve_right ?_⟩
  rintro rfl
  exact Set.disjoint_left.mp hd hb.2 ha.1

lemma comap_le (hx : r.cp x = x) : comap f.cp (𝓝 (f.cp x)) ≤ 𝓝 x := by
  have := H.proper
  have hp : IsProperMap f.cp := f.base.hom.isProperMap_an f.base.over
  have e : f.cp ⁻¹' {f.cp x} = {x} :=
    Set.ext fun _ => ⟨H.uniq hx, by rintro (rfl : _ = _); rfl⟩
  refine hp.isClosedMap.comap_nhds_le.trans ?_
  rw [e, nhdsSet_singleton]

lemma inj_target {b : X ⟶ B} {b' : Y ⟶ B} {v : X.cp → ℂ} {v' : Y.cp → ℂ}
    (neg : ∀ x, v (r.cp x) = -v x) (sq : ∀ x, v' (f.cp x) = v x ^ 2)
    (base : f ≫ b' = b) (hx : r.cp x = x)
    (hi : GermInj (fun z => (b.cp z, v z)) x) :
    GermInj (fun z => (b'.cp z, v' z)) (f.cp x) := by
  subst b
  obtain ⟨u, hu, hi⟩ := hi
  obtain ⟨w, hw, hwu⟩ := H.comap_le hx hu
  refine ⟨_, hw, fun y hy z hz e => ?_⟩
  obtain ⟨a, rfl⟩ := H.surj y
  obtain ⟨c, rfl⟩ := H.surj z
  simp only [Prod.mk.injEq, sq, sq_eq_sq_iff_eq_or_eq_neg] at e
  suffices ∃ d, f.cp d = f.cp c ∧ v a = v d by
    obtain ⟨d, hd, ev⟩ := this
    have : a = d := hi (hwu hy) (hwu (show f.cp d ∈ w by rwa [hd]))
      (by simp [cp_comp, hd, ev, e.1])
    rwa [this]
  rcases e.2 with h | h
  · exact ⟨c, rfl, h⟩
  · exact ⟨r.cp c, fac_cp H.over _, by rwa [neg]⟩

end DAgm.Relative.DoubleCover

/-! ## The last-variable chart -/

namespace MixedTate.Elliptic

open DAgm.Relative UpperHalfPlane

variable {M m : ℕ}

namespace Model

variable (S : Model M)

def snocK (p : KCover m × ℂ) : KCover (m+1) :=
  (p.1.1, Fin.snoc p.1.2 p.2)

lemma iso_snoc (p : KCover m × ℂ) : HolIsoAt snocK p := by
  constructor
  · refine (regAt_fst.comp regAt_fst).prodMk (regAt_pi.mpr fun i => ?_)
    induction i using Fin.lastCases with
    | last => simpa using regAt_snd
    | cast i => simp; fun_prop
  refine ⟨fun q => ((q.1, fun i => q.2 i.castSucc), q.2 (Fin.last m)), by fun_prop,
    .of_forall (by simp [snocK]), .of_forall (fun q => Prod.ext rfl ?_)⟩
  funext i
  induction i using Fin.lastCases <;> simp [snocK]

lemma iso_lastChart (p : KCover m × ℂ) :
    HolIsoAt (fun q => S.lastChart q.1 q.2) p :=
  ((S.chart_unif _).givesIso).comp (iso_snoc p)

lemma surj_lastChart (x : (S.K (m+1)).cp) : ∃ w z, S.lastChart w z = x :=
  let ⟨w, hw⟩ := S.surj_unif m ((S.init m).cp x)
  ⟨w, S.exists_lastChart hw⟩

def fixedLast (x : (S.K (m+1)).cp) : Prop := (S.lastNeg m).cp x = x

lemma fixedLast_chart (w : KCover m) (z : ℂ) :
    S.fixedLast (S.lastChart w z) ↔ -S.exp w.1 z = S.exp w.1 z := by
  rw [fixedLast, Hom.cp, S.lastNeg_lastChart, S.lastChart_eq_iff, map_neg]

lemma fixedLast_iff (x : (S.K (m+1)).cp) :
    S.fixedLast x ↔ (S.familyScale' (-1)).cp ((S.last m).cp x) = (S.last m).cp x := by
  rw [last_eq, ← comm_cp (S.lastNeg_last m)]
  exact ⟨fun h => congrArg _ h, fun h => S.K_succ_pt_ext (fac_cp (S.lastNeg_init m) _) h⟩

end Model

namespace KummerChart

local notation "P" => pOne ℚ

variable {S : Model M} (c : KummerChart S)

abbrev Down (S : Model M) (m : ℕ) := (S.K m).prod P

lemma hasDim_P (p : (P).cp) : HasDim p 1 := by
  have h := (PSpace.rel (Fin 2) (Sp ℚ)).π.hasDim_an p
  rw [PSpace.rdim_rel, Nat.card_fin] at h
  exact h

lemma double (m) : DoubleCover (c.π m) (S.lastNeg m) :=
  ⟨inferInstance, S.lastNeg_involutive m, c.lastNeg_π m, c.surj_π_pt m,
    fun _ _ => c.π_pt_eq_iff.mp⟩

lemma étAway (x : (S.K (m+1)).cp) (hx : ¬ S.fixedLast x) :
    ÉtAt (c.π m) x := by
  let f : KCover m × ℂ → (S.K (m+1)).cp := fun p => S.lastChart p.1 p.2
  obtain ⟨p, rfl⟩ : ∃ p, f p = x :=
    let ⟨w, z, h⟩ := S.surj_lastChart x; ⟨(w, z), h⟩
  have hf : HolIsoAt f p := S.iso_lastChart p
  have hv := ((c.π m).hol_cp _).comp hf.holAt
  rw [étAt_iff_holIsoAt, ← hf.comp_iff,
    ← (iso_cpSplit _).postcomp_iff hv.continuousAt]
  refine HolIsoAt.triangular_curve ((iso_cpSplit _).holAt.comp hv)
    (S.chart_unif p.1).givesIso ?_ (pureDim_complex _) (hasDim_P _) ?_
  · exact fun q => (fac_cp (c.π_fst m) (f q)).trans (S.init_lastChart ..)
  · exact (iso_cpSplit _).germInj.comp hv.continuousAt
      (((c.double m).inj_away hx).comp hf.holAt.continuousAt hf.germInj)

/-! ## The two coordinate functions -/

open CategoryTheory.Limits

def baseProd (S : Model M) (m : ℕ) : (Down S m).X ⟶ S.Y.X ⨯ PSpace (Fin 2) :=
  Limits.prod.lift (fst (S.K m) P ≫ S.kBase' m).base.hom
    ((snd (S.K m) P).base.hom ≫ PSpace.relSnd ..)

lemma π_baseProd (m) :
    (c.π m).base.hom ≫ baseProd S m =
      (S.last m).base.hom ≫ Limits.prod.lift S.E.alg.π c.xi := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [baseProd, Category.assoc, Limits.prod.lift_fst, Category.assoc, Limits.prod.lift_fst]
    change (c.π m ≫ _ ≫ S.kBase' m).base.hom =
      (S.last m ≫ S.familyBase').base.hom
    rw [π_fst_assoc, S.init_kBase', S.last_eq, S.kProj'_familyBase']
  · rw [baseProd, Category.assoc, Limits.prod.lift_snd, Category.assoc, Limits.prod.lift_snd,
      ← Category.assoc]
    change (c.π m ≫ snd ..).base.hom ≫ _ = _
    rw [π_snd]
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (PSpace.relLift_snd S.family c.xi))

def safeDown (y : (Down S m).cp) : Prop :=
  (Limits.prod.snd : S.Y.X ⨯ PSpace (Fin 2) ⟶ _) (baseProd S m y.supp) ∈ c.safe

def safeE (x : (S.E').cp) : Prop := c.xi x.supp ∈ c.safe

abbrev safeUp (x : (S.K (m+1)).cp) := c.safeE ((S.last m).cp x)

lemma safe_π (x : (S.K (m+1)).cp) :
    c.safeDown ((c.π m).cp x) ↔ c.safeUp x := by
  rw [safeDown, safeUp, safeE, supp_cp, supp_cp, ← Scheme.Hom.comp_apply (c.π m).base.hom, π_baseProd,
    ← Scheme.Hom.comp_apply, Category.assoc, Limits.prod.lift_snd, Scheme.Hom.comp_apply]

open scoped Classical in
def valG (y : (Down S m).cp) : ℂ :=
  if c.safeDown y then ((baseProd S m).pt y.val).eval c.g else 0

open scoped Classical in
def valE (x : (S.E').cp) : ℂ :=
  if c.safeE x then x.val.eval c.t else 0

def valUp (x : (S.K (m+1)).cp) : ℂ := c.valE ((S.last m).cp x)

lemma regularE : CPRegular c.safeE c.valE :=
  ⟨⟨c.xi ⁻¹ᵁ c.safe, fun _ => .rfl⟩,
    c.t, fun x h => ⟨c.reg_t _ h, by rw [valE, ite_eq_left h]⟩⟩

lemma regularUp (m) : CPRegular (c.safeUp (m := m)) c.valUp :=
  c.regularE.pre _

lemma regularDown (m) : CPRegular (c.safeDown (m := m)) c.valG :=
  CPRegular.of_eval ⟨(baseProd S m ≫ Limits.prod.snd) ⁻¹ᵁ c.safe, fun _ => .rfl⟩
    (baseProd S m) c.g (fun y h => c.reg_g _ h) (fun y h => by rw [valG, ite_eq_left h])

lemma valG_π (x : (S.K (m+1)).cp) :
    c.valG ((c.π m).cp x) = c.valUp x ^ 2 := by
  rw [valG, valUp, valE]
  by_cases h : c.safeUp x
  swap
  · rw [ite_eq_right ((c.safe_π x).not.mpr h), ite_eq_right h, zero_pow (by decide)]
  rw [ite_eq_left ((c.safe_π x).mpr h), ite_eq_left h]
  have e : (baseProd S m).pt ((c.π m).cp x).val =
      (Limits.prod.lift S.E.alg.π c.xi).pt ((S.last m).cp x).val := by
    change (baseProd S m).pt ((c.π m).base.hom.pt x.val) = _
    rw [← Scheme.pt.pt_comp, π_baseProd, Scheme.pt.pt_comp]
    rfl
  rw [e, Scheme.pt.eval_pt, Scheme.pt.eval_def, Scheme.pt.eval_def,
    ← map_pow]
  exact congrArg _ (c.t_sq _ h).symm

lemma safe_neg (x : (S.K (m+1)).cp) :
    c.safeUp ((S.lastNeg m).cp x) ↔ c.safeUp x := by
  rw [← safe_π, ← cp_comp, lastNeg_π, safe_π]

lemma safe_fix (x : (S.K (m+1)).cp) (hx : S.fixedLast x) : c.safeUp x := by
  obtain ⟨w, z, rfl⟩ := S.surj_lastChart x
  rw [safeUp, Hom.cp, S.last_eq, S.kProj'_base, S.last_lastChart]
  exact c.mem_safe ((S.fixedLast_chart ..).mp hx)

lemma value_chart {w : KCover m} {z : ℂ} (h : c.safeUp (S.lastChart w z)) :
    c.valUp (S.lastChart w z) = (S.exp w.1 z).val.eval c.t := by
  rw [valUp, valE, ite_eq_left h, Hom.cp, S.last_eq, S.kProj'_base, S.last_lastChart]
  rfl

lemma neg (x : (S.K (m+1)).cp) :
    c.valUp ((S.lastNeg m).cp x) = -c.valUp x := by
  have hneg := c.safe_neg x
  by_cases h : c.safeUp x
  swap
  · rw [valUp, valE, ite_eq_right (hneg.not.mpr h), valUp, valE, ite_eq_right h, neg_zero]
  obtain ⟨w, z, rfl⟩ := S.surj_lastChart x
  rw [Hom.cp, S.lastNeg_lastChart] at hneg ⊢
  rw [c.value_chart (hneg.mpr h), c.value_chart h, map_neg]
  rw [safeUp, Hom.cp, S.last_eq, S.kProj'_base, S.last_lastChart] at h
  exact c.t_odd _ h

lemma zero (x : (S.K (m+1)).cp) (hx : S.fixedLast x) : c.valUp x = 0 := by
  have e := c.neg x
  rw [show (S.lastNeg m).cp x = x from hx] at e
  linear_combination e / 2

lemma derivUp (w : KCover m) (z : ℂ) (hx : S.fixedLast (S.lastChart w z)) :
    deriv (fun y => c.valUp (S.lastChart w y)) z ≠ 0 := by
  have safe := c.safe_fix _ hx
  have hi := S.iso_lastChart (w, z)
  have hc : ContinuousAt (S.lastChart w) z :=
    hi.holAt.continuousAt.comp (f := fun y => (w,y)) (continuousAt_const.prodMk continuousAt_id)
  have e : (fun y => c.valUp (S.lastChart w y)) =ᶠ[𝓝 z]
      fun y => (S.exp w.1 y).val.eval c.t :=
    (hc.tendsto.eventually ((c.regularUp m).isOpen.eventually safe)).mono
      fun _ h => c.value_chart h
  rw [e.deriv_eq]
  exact c.deriv_t w.1 z ((S.fixedLast_chart w z).mp hx)

private lemma triangular_deriv {A B U : Type} [TopologicalSpace A] [Plots A]
    [TopologicalSpace B] [Plots B] [TopologicalSpace U] [Plots U] [CManifold A]
    (f : A × ℂ → U) (b : U → B) (v : U → ℂ) (g : A → B) (a : A) (z : ℂ)
    (hf : HolIsoAt f (a, z)) (hg : HolIsoAt g a)
    (hb : ∀ p, b (f p) = g p.1) (hv : HolAt v (f (a, z)))
    (hd : deriv (fun y => v (f (a, y))) z ≠ 0) :
    HolIsoAt (fun y => (b y, v y)) (f (a, z)) := by
  rw [← hf.comp_iff]
  simp only [Function.comp_def, hb]
  have h := hv.comp hf.holAt
  exact HolIsoAt.triangular hg h
    (HolIsoAt.scalar (h.comp (f := fun y => (a, y)) (regAt_const.prodMk regAt_id)) hd)

lemma isoUp (x : (S.K (m+1)).cp) (hx : S.fixedLast x) :
    HolIsoAt (fun y => ((S.init m).cp y, c.valUp y)) x := by
  obtain ⟨w, z, rfl⟩ := S.surj_lastChart x
  exact triangular_deriv (fun p => S.lastChart p.1 p.2) (S.init m).cp c.valUp S.unif w z
    (S.iso_lastChart _) (S.chart_unif w).givesIso (fun _ => S.init_lastChart ..)
    ((c.regularUp m).holAt (c.safe_fix _ hx)) (c.derivUp w z hx)

lemma coordUp (m) : Coord S.fixedLast (S.init m) c.valUp :=
  (c.regularUp m).coord c.safe_fix c.zero c.isoUp

def branch (y : (Down S m).cp) : Prop :=
  ∃ x, S.fixedLast x ∧ (c.π m).cp x = y

lemma branch_safe (y : (Down S m).cp) (hy : c.branch y) : c.safeDown y :=
  by obtain ⟨x, hx, rfl⟩ := hy; exact (c.safe_π _).mpr (c.safe_fix _ hx)

lemma injectiveDown (y : (Down S m).cp) (hy : c.branch y) :
    GermInj (fun z => ((fst ..).cp z, c.valG z)) y := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact (c.double m).inj_target c.neg c.valG_π (c.π_fst m) hx (c.isoUp x hx).germInj

private lemma iso_prod (z : (X.prod Y).cp) (g : (X.prod Y).cp → X.cp × ℂ)
    (hg : HolAt g z) (base : ∀ t, (g t).1 = (fst ..).cp t)
    (hd : ∀ y : Y.cp, HasDim y 1) (hi : GermInj g z) : HolIsoAt g z := by
  let f := fun p : X.cp × Y.cp => cpPair p.1 p.2
  obtain ⟨p, rfl⟩ : ∃ p, f p = z :=
    ⟨cpSplit z, prod_cp_ext (fst_cpPair ..) (snd_cpPair ..)⟩
  have hf : HolIsoAt f p := iso_cpPair p
  rw [← hf.comp_iff]
  exact HolIsoAt.triangular_curve (hg.comp hf.holAt) HolIsoAt.id
    (fun t => (base _).trans (fst_cpPair ..)) (hd _) (pureDim_complex _)
    (hi.comp hf.holAt.continuousAt hf.germInj)

lemma isoDown (y : (Down S m).cp) (hy : c.branch y) :
    HolIsoAt (fun z => ((fst ..).cp z, c.valG z)) y :=
  iso_prod _ _
    (((fst ..).hol_cp _).prodMk ((c.regularDown m).holAt (c.branch_safe _ hy)))
    (fun _ => rfl) hasDim_P (c.injectiveDown _ hy)

lemma coordDown (m) : Coord c.branch (fst (S.K m) P) c.valG := by
  refine (c.regularDown m).coord c.branch_safe ?_ c.isoDown
  rintro _ ⟨x, hx, rfl⟩
  rw [valG_π, c.zero x hx, zero_pow (by decide)]

/-- Transfer across the Kummer cover. -/
theorem split [MixedTate.DAK.FieldFacts] (m) : DoubleSplit (S.lastNeg m) (c.π m) :=
  (c.double m).split_square c.étAway (c.coordUp m) (c.coordDown m) c.neg c.valG_π (c.π_fst m)

end KummerChart
end MixedTate.Elliptic
end OAI.NumberTheory.Transcendence
