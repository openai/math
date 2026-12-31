module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Packet
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey

import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.Inflate
import OAI.NumberTheory.Langlands.FiniteInd
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.FRep.InductionRestriction
import OAI.NumberTheory.Langlands.FRep.InductionCharacter
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import OAI.NumberTheory.Langlands.LocalWeil.Dense
import OAI.NumberTheory.Langlands.ClosureHom.Open
import OAI.NumberTheory.Langlands.FRep.ResBasic

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeBase
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.ParamBasic
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo

/-!
# Weil-trace induction

Decompose both localized inductions, then use local character
induction with exactly the same fixed-coset sums.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands RepresentationTheory.Langlands

open Langlands.GlobalLanglandsGroup Langlands.LocalMaps Langlands.WeilDegree Langlands.LocalWeil
open scoped Classical

variable {k L L' : Type} [Field k]
  [NontriviallyNormedField L] [LocalFld L]
  [NontriviallyNormedField L'] [LocalFld L']

private lemma ind_local (X : FRep k (AbsGal L')) (f : ClosureHom L L')
    (hf : Continuous f.base) [f.galMap.toMonoidHom.range.FiniteIndex] :
    ((X.galInd f).comp (toGalois L).toMonoidHom).Iso
      ((X.comp (toGalois L').toMonoidHom).ind (map f hf).toMonoidHom) := by
  have hfin := f.base.finite_of_continuous_local hf
  apply X.ind_restrict 1
  · intro x; simpa using toGalois_map f hf x
  · intro z
    have hopen : IsOpen {t | z⁻¹ * t ∈ Set.range f.galMap} :=
      (f.isOpen_range hfin).preimage (continuous_const.mul continuous_id')
    obtain ⟨t, h, he⟩ := (denseRange_toGalois L).exists_mem_open hopen
      ⟨z, show z⁻¹ * z ∈ Set.range f.galMap from ⟨1, by simp⟩⟩
    exact ⟨t, h, by simpa using congrArg (z * ·) he.symm⟩
  · intro t h he
    have he' : toGalois L t = f.galMap h := by simpa using he
    obtain ⟨x, rfl⟩ : t ∈ (map f hf).toMonoidHom.range := by
      rw [range_map]; exact ⟨h, he'.symm⟩
    exact ⟨x, rfl, f.injective_galMap hfin ((toGalois_map f hf x).symm.trans he')⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  [LocMackey K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {e : ClosureHom ℚ F} {e' : ClosureHom ℚ E}
  (a : MotionArc K e' e)
  (b : LocalMaps a.f.base)
  (v : FinPlace E)

section
variable {f : E →+* F} (m : LocalMaps f) (v : FinPlace E)

local instance galIndex (w) : (m.finite v w).galMap.toMonoidHom.range.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient
    (H := ((m.finite v w).openRange
      ((m.finite v w).base.finite_of_continuous_local (m.cont_fin v w))).toSubgroup)
end

attribute [local instance] galIndex

omit [HasLoc K] [LocMackey K] in
private lemma gal_ind (X : FRep k (AbsGal F)) :
    ((X.galInd a.f).loc v).Iso (FRep.pi fun w : FinFiber a.f.base v =>
      (X.loc w.1).galInd (b.finite v w)) := by
  have hr (w : FinFiber a.f.base v) :=
    a.f.exists_isLocRep v.loc w.1.loc (b.finite v w) (b.comm_fin v w)
  choose r hr using hr
  exact X.ind_mackey (v.mackey a.f (fun w : FinFiber a.f.base v => w.1)
    Subtype.val_injective (fun u hu => ⟨⟨u, hu⟩, rfl⟩)
    _ (b.cont_fin v) r hr)

private lemma param_ind (P : Param (ZF K e)) :
    ((P.ind a.map).locFin v).weilPart =
      ∑ w : FinFiber a.f.base v, (P.locFin w.1).weilPart.ind (b.weilFin v w) := by
  have he : (P.ind a.map).locFin v =
      ∑ w : FinFiber a.f.base v, (P.locFin w.1).ind (b.mapFin v w) :=
    congrArg (fun R => R.finite v) (P.locFamily_ind a b)
  rw [he, Param.weilPart_sum]
  exact Finset.sum_congr rfl (fun w _ =>
    Param.weilPart_ind _ (b.good_weilFin v w) (compatible_map _ _))

section
variable {f : E →+* F} (m : LocalMaps f) (v : FinPlace E)

private abbrev wm (w) := (m.weilFin v w).toMonoidHom

private lemma comp_neg (w g) :
    deg (wm m v w g) < 0 ↔ deg g < 0 := by
  simpa using (compatible_map _ (m.cont_fin v w)).deg_pos g⁻¹

variable (g : LocalWeil v.Comp)

private abbrev Fixed (w) :=
  {i : LocalWeil v.Comp ⧸ (wm m v w).range // g • i = i}

private def normed (w) : CosetSection (wm m v w) :=
  (CosetSection.exists_apply_eq (f := wm m v w) 1).choose

private lemma lift_eq (w) (i : Fixed m v g w) :
    normed m v w i * wm m v w ((normed m v w).cocycle g i) =
      g * normed m v w i := by
  simpa only [i.property] using (normed m v w).mul_cocycle g i.val

private lemma lift_deg (w) (i : Fixed m v g w) :
    deg (wm m v w ((normed m v w).cocycle g i)) = deg g := by
  have h := congrArg deg (lift_eq m v g w i)
  rw [deg_mul, deg_mul] at h
  exact add_left_cancel (h.trans (add_comm ..))

private lemma lift_same (w) (i j : Fixed m v g w) :
    deg ((normed m v w).cocycle g i) = deg ((normed m v w).cocycle g j) := by
  have hc : Compatible (wm m v w) := compatible_map _ _
  apply mul_left_cancel₀ (Int.natCast_pos.mpr hc.d_pos).ne'
  rw [← hc.deg_eq, ← hc.deg_eq, lift_deg, lift_deg]

private lemma lift_one (w z) :
    ∃ i : Fixed m v (wm m v w z) w,
      (normed m v w).cocycle (wm m v w z) i = z := by
  let i : Fixed m v (wm m v w z) w := ⟨↑(1 : LocalWeil v.Comp), by
    apply QuotientGroup.eq.mpr
    exact ⟨z⁻¹, by simp⟩⟩
  have hi : normed m v w i = 1 := (CosetSection.exists_apply_eq _).choose_spec
  refine ⟨i, (m.good_weilFin v w).injective ?_⟩
  simpa only [hi, mul_one, one_mul] using! lift_eq m v _ w i

end

variable (g : LocalWeil v.Comp)

local instance {G : Type} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    Fintype (G ⧸ H) := Fintype.ofFinite _

omit [HasLoc K] [LocMackey K] in
private lemma gal_piece (X : FRep k (AbsGal F)) (w : FinFiber a.f.base v) :
    ((X.loc w.1).galInd (b.finite v w)).char (toGalois _ g) =
      ∑ i : Fixed b v g w, (X.loc w.1).char (toGalois _ ((normed b v w).cocycle g i)) := by
  refine (congrFun (ind_local (X.loc w.1) (b.finite v w) (b.cont_fin v w)).char g).trans ?_
  exact FRep.char_ind_fixed _ (b.good_weilFin v w).injective (normed _ _ _) _

private def packetMk (hg : deg g < 0) : WeilPacket a ⟨v, g, hg⟩ where
  ι := Σ w, Fixed b v g w
  x i := ⟨i.1.1, (normed b v i.1).cocycle g i.2,
    (comp_neg b v i.1 _).mp (by rw [lift_deg]; exact hg)⟩
  over i := i.1.property
  depth := by
    rintro ⟨w, i⟩ ⟨u, j⟩ h
    obtain rfl : w = u := Subtype.ext h
    exact congrArg (fun n : ℤ => (-n).toNat) (lift_same b v g w i j)
  param_trace P := by
    change (((P.ind a.map).locFin v).weilPart).char g = _
    rw [param_ind a b, Param.char_sum, Finset.sum_apply, Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun w _ =>
      Param.char_ind_fixed _ (b.good_weilFin v w) (normed _ _ _) _)
  gal_trace X := by
    rw [Fintype.sum_sigma]
    refine (congrFun (gal_ind a b v X).char (toGalois _ g)).trans ?_
    rw [FRep.char_pi]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun w _ => gal_piece a b v g X w)

private lemma cover (x : WeilProbe F) :
    ∃ (y : WeilProbe E) (t : WeilPacket a y) (i : t.ι), t.x i = x := by
  obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
  let v := x.place.restrict a.f.base
  let w : FinFiber a.f.base v := ⟨x.place, rfl⟩
  obtain ⟨i, hi⟩ := lift_one b v w x.g
  refine ⟨_, packetMk a b v _ ((comp_neg b v w _).mpr x.hg), ⟨w, i⟩, ?_⟩
  change WeilProbe.mk x.place ((normed b v w).cocycle _ i) _ = x
  simp only [hi]

private lemma res {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : _} {P : Param (ZF K e')} (u : FinPlace F)
    (h : WeilTrace ι X P (u.restrict a.f.base)) :
    WeilTrace ι (X.galRes a.f) (P.comp a.map) u := by
  obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
  let v := u.restrict a.f.base
  let w : FinFiber a.f.base v := ⟨u, rfl⟩
  have hl : (P.comp a.map).locFin u = (P.locFin v).comp (b.mapFin v w) :=
    congrArg (fun R => R.finite u) (P.locFamily_arc a b)
  have hr : ((X.galRes a.f).loc u).Iso ((X.loc v).galRes (b.finite v w)) :=
    X.galRes_iso_of_square _ _ _ _ (RingHom.ext (fun x => (b.comm_fin v w x).symm))
  intro x hx
  rw [hl, mapFin, weilFin, Param.weilPart_comp _ _ (compatible_map _ _), Param.char_comp,
    hr.char, h (map (b.finite v w) (b.cont_fin v w) x) ((comp_neg b v w _).mpr hx), toGalois_map]
  rfl

variable (K)

public theorem packetRule : PacketRule K where
  exist a y := by
    obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
    exact ⟨packetMk a b y.place y.g y.hg⟩
  cover := cover
  res a v := res a v

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Satake API

Compatibility with induction and restriction is immediately
deduced from the stronger local statement. Compatibility on open-
kernel objects is a consequence of Galois-compatibility of the
localization maps.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

  {v : FinPlace F}



attribute [local instance] inflateRule

private lemma artin_spec [LocCompatible K] [LocSM1 K] (hX : X.OpenKer) :
    Satake ι X (aut K e ι X) ∧
      ∀ g, (aut K e ι X).char g = ι (X.char (ZF.gal K e g)) := by
  let P := ((X.map ι.toRingHom).toParam (hX.map _).isContinuous).comp (ZF.gal K e)
  have hc (g) : P.char g = ι (X.char (ZF.gal K e g)) := by simp [P]
  have h : Satake ι X P :=
    satake_of_weilTrace (Eventually.of_forall fun _ => weilTrace_artin hc)
  rw [SatakeBase.right_unique (satake_aut ⟨_, h⟩) h]
  exact ⟨h, hc⟩

variable (K)

/-- Satake API from localization axioms, Chebotarev and packet rule. -/
theorem satakeAPI [LocCompatible K] [LocSM1 K] [PacketRule K]
    [PNT.FrobeniusDensity] : SatakeAPI K where
  rules e _ _ ι := {
    right_unique := SatakeBase.right_unique
    char_eq := SatakeBase.char_eq
    hasWeight_iff := SatakeBase.hasWeight_iff
    tate := fun h n => SatakeBase.tate h n <|
      eventually_away.mono fun v hv => v.cycloPowOver_aFrob hv _ _
    res := by
      intro X P h hX _ _ _ _ a
      have ht : Tendsto (fun v : FinPlace _ => v.restrict a.f.base) cofinite cofinite :=
        .cofinite_of_finite_preimage_singleton (FinPlace.finite_fiber _)
      exact satake_of_weilTrace ((ht.eventually ((satake_iff_weilTrace hX).mp h)).mono
        (fun v hv => PacketRule.res a v hv))
    ind := by
      intro X P h hX _ _ _ _ a
      exact satake_of_weilTrace ((eventually_fibers ((satake_iff_weilTrace hX).mp h)
        (fun v => v.restrict a.f.base)).mono (fun v hv => WeilTrace.ind a v hv))
    artin_spec := artin_spec
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity
