module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
public import OAI.NumberTheory.Transcendence.Geo.QC.Projective
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Function
open ModSh

variable {k : Type} [Field k] {X Y : Scheme.{0}}

section

variable (π : X ⟶ Sp k) {F G H : ModSh.{0, 0, 0} X.𝒪}

/-- Sections with `k`-module structure via `π`. -/
@[expose] public def S (_π : X ⟶ Sp k) (F : ModSh.{0, 0, 0} X.𝒪) :=
  F.Sections

public instance : AddCommGroup (S π F) :=
  inferInstanceAs (AddCommGroup F.Sections)

public instance : Module k (S π F) :=
  Module.compHom F.Sections π.spSections

public theorem finite_S [IsProjective π] (hf : F.FP) : Module.Finite k (S π F) :=
  QC.FiniteFor.sections (QC.finite_projective π) hf

private def map (u : F.Hom G) : S π F →ₗ[k] S π G where
  toFun := u.sections
  map_add' := map_add _
  map_smul' c s := u.sections.map_smul (π.spSections c) s

/-- Dimension of global sections. -/
@[expose] public def h0 (π : X ⟶ Sp k) (F : ModSh.{0, 0, 0} X.𝒪) : ℤ :=
  Module.finrank k (S π F)

public theorem h0_congr (u : F.Hom G) (hu : ∀ x, Bijective (u x)) :
    h0 π F = h0 π G := by
  have h : Bijective u.sections := by
    apply (G.hZero.bijective.of_comp_iff' u.sections).mp
    rw [show G.hZero ∘ u.sections = u.H 0 ∘ F.hZero from (funext u.H_hZero).symm]
    exact (u.bijective_H hu 0).comp F.hZero.bijective
  exact congrArg Int.ofNat (LinearEquiv.ofBijective (map π u) h).finrank_eq

public theorem h0_push (j : Y ⟶ X) (M : ModSh.{0, 0, 0} Y.𝒪) :
    h0 π (j.map𝒪.pushMod M) = h0 (j ≫ π) M := by
  let c := (j.map𝒪.counitMod M).sections
  let f : S π (j.map𝒪.pushMod M) →ₗ[k] S (j ≫ π) M :=
    { toFun := c
      map_add' := map_add _
      map_smul' := by
        intro x s
        change (j.map𝒪.pushMod M).Sections at s
        change c (π.spSections x • s) = (j ≫ π).spSections x • c s
        rw [Scheme.Hom.comp_spSections]
        exact c.map_smulₛₗ .. }
  exact congrArg Int.ofNat (LinearEquiv.ofBijective f
    (j.map𝒪.isPush_counitMod M).bijective_sections).finrank_eq

variable [IsProjective π]

public theorem h0_prod (hf : F.FP) (hg : G.FP) :
    h0 π (F.prod G) = h0 π F + h0 π G := by
  have := finite_S π hf
  have := finite_S π hg
  let e : S π (F.prod G) ≃ₗ[k] S π F × S π G :=
    { F.prodSections G with
      map_smul' := fun c s => (F.prodSections G).map_smul (π.spSections c) s }
  rw [h0, h0, h0, e.finrank_eq, Module.finrank_prod, Nat.cast_add]

theorem h0_shortExact {u : F.Hom G} {p : G.Hom H} (h : ShortExact u p)
    (hg : G.FP) (hh : H.FP) :
    0 ≤ h0 π G - h0 π F ∧ h0 π G - h0 π F ≤ h0 π H ∧
    (F.Acyclic → h0 π G - h0 π F = h0 π H) := by
  have := finite_S π hg
  have := finite_S π hh
  have e : Exact u.sections p.sections := by
    intro x
    rw [← H.hZero.injective.eq_iff, map_zero, ← Hom.H_hZero, h.les.mid 0]
    unfold Set.range
    change (∃ a, _) ↔ _
    rw [F.hZero.surjective.exists]
    simp_rw [Hom.H_hZero, G.hZero.injective.eq_iff]
    rfl
  have e' : Exact (map π u) (map π p) := e
  have hi : Injective (map π u) := by
    change Injective u.sections
    intro s t hst
    ext x
    exact h.inj x (congrArg (fun a => a.app x ()) hst)
  have hr : h0 π G - h0 π F = (Module.finrank k (map π p).range : ℤ) := by
    rw [h0, h0, ← (map π p).finrank_range_add_finrank_ker,
      e'.linearMap_ker_eq, LinearMap.finrank_range_of_inj hi, Nat.cast_add, add_sub_cancel_right]
  rw [hr, h0]
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Submodule.finrank_le _), fun ha => ?_⟩
  rw [LinearMap.range_eq_top.mpr (show Surjective (map π p) from h.surjective_sections ha),
    finrank_top]

end

variable (π : X ⟶ Sp k) {L B : X.Line}

/-- Dimension of global sections of a line bundle. -/
@[expose] public def hd (π : X ⟶ Sp k) (L : X.Line) : ℤ :=
  h0 π L.toMod

public theorem hd_congr (h : L.Isomorphic B) : hd π L = hd π B := by
  obtain ⟨u, hu⟩ := h
  let e := LineBundle.equivOfPrincipal u hu
  exact h0_congr π e.toHom (fun x => (e.stalk x).bijective)

public theorem hd_nonneg (L : X.Line) : 0 ≤ hd π L :=
  Int.natCast_nonneg _

section

variable [IsIntegral X] {s : X.Raw}

public theorem reg_ne_zero_iff (hs : L.Reg s) (x : X) :
    s ≠ 0 ↔ s x ≠ 0 := by
  refine ⟨fun h h' => h (hs.eq_of_atGen_eq L.reg_zero ?_), fun h h' => h (congrFun h' x)⟩
  rw [map_zero]
  have e := (hs x).toFn
  rw [h', map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (L.coeff_ne_zero x)

public theorem gen_unit_of_ne (hs : L.Reg s) (h : s ≠ 0) :
    IsUnit (s (genericPoint X)) := by
  change IsUnit (X.atGen s)
  exact isUnit_iff_ne_zero.mpr ((reg_ne_zero_iff hs (genericPoint X)).mp h)

public theorem eff_iff_hd [IsProjective π] : Eff L ↔ 0 < hd π L := by
  have := finite_S π L.fp
  rw [hd, h0, Int.natCast_pos, Module.finrank_pos_iff]
  change Eff L ↔ Nontrivial L.toMod.Sections
  constructor
  · rintro ⟨s, hs, x, hx⟩
    exact ⟨L.sectionOfReg _ hs, 0, fun e => hx.ne_zero (congrArg (fun a => a.app x ()) e)⟩
  · intro h
    obtain ⟨s, hne⟩ := exists_ne (0 : L.toMod.Sections)
    have hs := L.reg_sections s
    exact ⟨_, hs, _, gen_unit_of_ne hs (fun e => hne (by ext x; exact congrFun e x))⟩

end

section Restrict

variable (j : Y ⟶ X) (L : X.Line)

/-- Restrict and push forward. -/
private abbrev resMod := j.map𝒪.pushMod (j.lineMap L).toMod

private abbrev resMap : L.toMod.Hom (resMod j L) :=
  (j.map𝒪.mapLine L).transpose

private abbrev counit := j.map𝒪.counitMod (j.lineMap L).toMod

private theorem counit_resMap (y : Y) (a : X.Os (j y)) :
    counit j L y (resMap j L (j y) a) = j.mapOs y a :=
  (j.map𝒪.mapLine L).counitMod_transpose y a

variable [IsClosedImmersion j]

open IsClosedImmersion

theorem counit_bij (y : Y) : Bijective (counit j L y) :=
  (j.map𝒪.isPush_counitMod (j.lineMap L).toMod).bijective_of_isInducing
    (isClosedEmbedding j).isInducing y

theorem resMod_subsingleton {x : X} (hx : x ∉ Set.range j) :
    Subsingleton (resMod j L x) :=
  ((Map.isPush_iff_isClosedEmbedding (isClosedEmbedding j)).mp
    (j.map𝒪.isPush_counitMod (j.lineMap L).toMod)).2 x hx

theorem resMap_surj (x : X) : Surjective (resMap j L x) := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    intro b
    obtain ⟨a, ha⟩ := j.stalkMap_surjective y (counit j L y b)
    exact ⟨a, (counit_bij j L y).1 ((counit_resMap ..).trans ha)⟩
  · exact fun _ => ⟨0, (resMod_subsingleton _ _ hx).allEq _ _⟩

theorem support_ker : (j.ker.support : Set X) = Set.range j :=
  j.support_ker.trans (isClosedEmbedding j).isClosed_range.closure_eq

theorem resMap_eq_zero (x : X) (a : X.Os x) :
    resMap j L x a = 0 ↔ a ∈ j.ker.stalk x := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    rw [← (counit_bij j L y).1.eq_iff, counit_resMap, map_zero, j.stalk_ker]
    rfl
  · have := resMod_subsingleton j L hx
    rw [← support_ker j] at hx
    have : j.ker.stalk x = ⊤ := not_ne_iff.mp
      (mt j.ker.mem_support_iff_stalk_ne_top.mpr hx)
    rw [this]
    exact ⟨fun _ => trivial, fun _ => Subsingleton.elim ..⟩

theorem resMap_bij [IsOpenImmersion j] {x : X} (hx : x ∈ Set.range j) :
    Bijective (resMap j L x) := by
  obtain ⟨y, rfl⟩ := hx
  apply ((counit_bij j L y).of_comp_iff' _).mp
  rw [show counit j L y ∘ resMap j L (j y) = j.mapOs y from funext (counit_resMap j L y)]
  exact ConcreteCategory.bijective_of_isIso (j.stalkMap y)

theorem resMod_fp [IsLocallyNoetherian X] : (resMod j L).FP :=
  (j.lineMap L).fp.pushMod j

end Restrict

public theorem hd_split [IsProjective π] {Z : Scheme.{0}}
    (j : Y ⟶ X) [IsClosedImmersion j] [IsOpenImmersion j]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsOpenImmersion i]
    (hc : Set.range i = (Set.range j)ᶜ) (L : X.Line) :
    hd π L = hd (j ≫ π) (j.lineMap L) + hd (i ≫ π) (i.lineMap L) := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [hd, hd, hd, ← h0_push π, ← h0_push π, ← h0_prod π (resMod_fp j L) (resMod_fp i L)]
  apply h0_congr π ((resMap j L).prod (resMap i L))
  intro x
  by_cases hx : x ∈ Set.range j
  · have h := resMap_bij j L hx
    have := resMod_subsingleton i L (x := x) (by rw [hc]; exact not_not_intro hx)
    refine ⟨fun _ _ e => h.1 (congrArg Prod.fst e), fun b => ?_⟩
    obtain ⟨a, ha⟩ := h.2 b.1
    exact ⟨a, Prod.ext ha (Subsingleton.elim ..)⟩
  · have h := resMap_bij i L (x := x) (by rw [hc]; exact hx)
    have := resMod_subsingleton j L hx
    refine ⟨fun _ _ e => h.1 (congrArg Prod.snd e), fun b => ?_⟩
    obtain ⟨a, ha⟩ := h.2 b.2
    exact ⟨a, Prod.ext (Subsingleton.elim ..) ha⟩

variable {j : Y ⟶ X} {s : X.Raw}

/-- An effective Cartier divisor cut out by a section. Supplied with
`[IsClosedImmersion j]`. -/
public structure Cut (j : Y ⟶ X) (B : X.Line) (s : X.Raw)
    : Prop extends Cuts j.ker B s where
  regular : ∀ x, IsRegular (s x)

public theorem exists_cut (hs : B.Reg s) (hg : ∀ x, IsRegular (s x)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧ Cut i B s := by
  obtain ⟨I, hI⟩ := Scheme.IdealSheafData.exists_ideal_line hs
  exact ⟨_, I.subschemeι, inferInstance, ⟨hs, by rwa [I.ker_subschemeι]⟩, hg⟩

public theorem exists_cut_of_ne [IsIntegral X] (hs : B.Reg s) (h : s ≠ 0) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧ Cut i B s :=
  exists_cut hs fun x => IsRegular.of_ne_zero ((reg_ne_zero_iff hs x).mp h)

namespace Cut

variable [IsClosedImmersion j] (hc : Cut j B s)
include hc

public theorem unit_iff (x : X) : IsUnit (s x) ↔ x ∉ Set.range j := by
  rw [← support_ker]
  exact hc.toCuts.isUnit_iff

private theorem ses (L : X.Line) :
    ∃ u : (L / B).toMod.Hom L.toMod, ShortExact u (resMap j L) := by
  have hr : ((L / B)⁻¹ * L).Reg s := by
    rw [inv_div, div_mul_cancel]
    exact hc.reg
  refine ⟨homOfLine s (fun x _ => hr x), ?_, ?_, resMap_surj j L⟩
  · exact fun x => (hc.regular x).right
  · intro x a
    rw [resMap_eq_zero, hc.stalk, Ideal.mem_span_singleton']
    rfl

public theorem restriction [IsProjective π] (L : X.Line) :
    0 ≤ hd π L - hd π (L / B) ∧
      hd π L - hd π (L / B) ≤ hd (j ≫ π) (j.lineMap L) ∧
      ((L / B).toMod.Acyclic → hd π L - hd π (L / B) = hd (j ≫ π) (j.lineMap L)) := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨_, h⟩ := hc.ses L
  rw [hd, hd, hd, ← h0_push]
  exact h0_shortExact π h L.fp (resMod_fp j L)

end Cut

public theorem hd_le_mul [IsIntegral X] [IsProjective π] (h : Eff B) (L : X.Line) :
    hd π L ≤ hd π (L * B) := by
  obtain ⟨s, hs, x, hx⟩ := h
  obtain ⟨_, _, _, hc⟩ := exists_cut_of_ne hs (fun e => hx.ne_zero (congrFun e x))
  simpa only [mul_div_cancel_right, sub_nonneg] using (hc.restriction π (L * B)).1

end OAI.NumberTheory.Vojta.Geometry.Numerical
