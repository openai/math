module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Cursor
public import OAI.NumberTheory.Transcendence.Modularity.EC.KernelTheory
import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.Modularity.EC.LiftNil

/-!
# Counting the kernel

For isogenies over algebraically closed fields: degree = ramification
multiplicity × number of kernel points. The same local calculation
leads to a factorization lemma.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {k : Type} [Field k] {E F G : EC k}


private lemma length_ker {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
    (x : X) (y : Y) (e : i x = y) :
    Module.length (X.Os x) (X.Os x) =
      Module.length (Y.Os y) (Y.Os y ⧸ i.ker.stalk y) := by
  subst y
  let := (i.mapOs x).toAlgebra
  let h : Y.Os (i x) →ₐ[Y.Os (i x)] X.Os x := ⟨i.mapOs x, fun _ => rfl⟩
  have hs : Function.Surjective h := i.stalkMap_surjective x
  rw [i.stalk_ker]
  symm
  exact (Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.length_eq.trans
    (Module.length_eq_of_surjective hs)

private lemma Pt.mark_ker (P : E.Pt) :
    P.mark.hom.ker.stalk P.center = maximalIdeal P.O := by
  let x : Sp k := closedPoint k
  have h := length_ker P.mark.hom x P.center rfl
  have he := h.symm.trans (Scheme.Hom.length_os_sp x)
  have hc := isSimpleModule_iff_isCoatom.mp (Module.length_eq_one_iff.mp he)
  exact Ideal.IsMaximal.eq_of_le ⟨hc⟩ (Ideal.IsMaximal.ne_top inferInstance) (le_maximalIdeal hc.1)

namespace Hom

variable {f : E.Hom F}


private lemma fiber_length (hf : f ≠ 0) (P : E.Pt) (Q : F.Pt) (h : f.pt P = Q)
    (z : (Limits.pullback f.mor.hom Q.mark.hom : Scheme))
    (hz : (pullback.fst f.mor.hom Q.mark.hom : _ ⟶ _) z = P.center) :
    Module.length ((Limits.pullback f.mor.hom Q.mark.hom : Scheme).Os z)
      ((Limits.pullback f.mor.hom Q.mark.hom : Scheme).Os z) = f.ram := by
  subst Q
  have hm : (maximalIdeal _).map (f.localPull P) = maximalIdeal P.O ^ f.ram := by
    rw [← (f.pt P).span_param, ← P.span_param, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr (pull_ram hf P)
  change Ideal.map (f.mor.hom.mapOs' _ _ (f.mor_center P)) _ = _ at hm
  rw [length_ker _ z _ hz, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    Scheme.IdealSheafData.stalk_comap' _ _ _ _ (f.mor_center P), Pt.mark_ker, hm]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal _ _


lemma degree_eq_card_mul [IsAlgClosed k] (hf : f ≠ 0) :
    f.degree = Nat.card f.pt.ker * f.ram := by
  obtain ⟨hfin,hflat⟩ := finite_flat hf
  let i := RingHom.id k
  let y := (F.points i).symm 0
  let e₀ : f.pt.ker ≃ {x // f.mor.pt x = y} :=
    Equiv.subtypeEquiv (E.points i).symm (fun P => by
      let P' : (E.map i).Pt := P
      change f.act i P' = 0 ↔ f.mor.pt ((E.points i).symm P') = (F.points i).symm 0
      rw [← f.points_act, (F.points i).symm.injective.eq_iff])
  let Q : F.Pt := 0
  let e₁ : f.pt.ker ≃ {x // f.mor.hom.pt x = Q.mark} :=
    e₀.trans (f.mor.pointsFiberValEquiv y)
  let W := Limits.pullback f.mor.hom Q.mark.hom
  let e : f.pt.ker ≃ W := e₁.trans (f.mor.hom.pointsFiberEquiv Q.mark)
  have hlen (z : W) : Module.length (W.Os z) (W.Os z) = f.ram := by
    obtain ⟨P,rfl⟩ := e.surjective z
    exact fiber_length hf P.val Q P.property _
      (f.mor.hom.pointsFiberEquiv_support Q.mark (e₁ P))

  have : Finite W := (pullback.snd f.mor.hom Q.mark.hom).finite_of_isFinite_field
  let : Fintype W := Fintype.ofFinite _
  let x : Sp k := closedPoint k
  rw [← f.hasDegree_degree.finrank (degree_ne hf) (Q.mark.hom x),
    ← Scheme.Hom.finrank_pullback_snd, Nat.card_congr e, Nat.card_eq_fintype_card]
  apply (Nat.cast_injective (R := ENat))
  rw [Scheme.Hom.finrank_field]
  change ∑ z : W, Module.length (W.Os z) (W.Os z) = _
  simp [hlen]

lemma ram_etale [IsAlgClosed k] (hf : f ≠ 0) [Etale f.mor.hom] : f.ram = 1 := by
  apply mul_left_cancel₀ (degree_ne hf)
  rw [mul_one]
  nth_rw 1 [degree_eq_card_ker]
  exact (degree_eq_card_mul hf).symm

section
variable [IsAlgClosed k]


/-- Factorization tested by kernel points and the local multiplicity. -/
lemma factor_kernel (hf : f ≠ 0) {g : E.Hom G} (hg : g ≠ 0)
    (hp : f.pt.ker ≤ g.pt.ker) (he : f.ram ≤ g.ram) :
    ∃ l : F.Hom G, l.comp f = g := by
  refine factor hf g ?_
  intro S _ _ i x hx
  have hcenter : f.mor.hom (E.atPt i x) = (0 : F.Pt).center := by
    rw [mor_atPt, hx, Pt.zero_center_iff]
    exact Pt.not_isAff_zero
  obtain ⟨P,hP⟩ := exists_center (E.atPt i x) (fun e => (0 : F.Pt).ne_generic (by
    rw [← hcenter, e, maps_generic hf]))
  rw [← hP, mor_center] at hcenter
  have h₁ : f.pt P = 0 := Pt.center_injective hcenter
  have h₂ : g.pt P = 0 := hp h₁

  have na := (P.center_iff i x).mp hP.symm
  have z := (act_zero_iff hf _ _ na).mp (by
    rw [_root_.map_sub, hx, ← f.map_pt, h₁, Pt.map_zero, sub_zero])
  have w := (act_zero_iff hg _ _ na).mpr (pow_eq_zero_of_le he z)
  rwa [_root_.map_sub, ← g.map_pt, h₂, Pt.map_zero, sub_zero] at w


end

open DualNumber TrivSqZeroExt

/-- If the tangent map vanishes then the multiplicity vanishes in k:
translate by an infinitesimal point, which has no effect on the image
but shifts the parameter. -/
lemma wild (hf : f ≠ 0) (hf' : f.tangent = 0) : (f.ram : k) = 0 := by
  let P : E.Pt := 0
  let a := algebraMap P.O P.O[ε]
  let i := a.comp P.inc
  let x : (E.map i).Pt := P.delta.map a
  let y := x + (E.map i).infinitesimal ε (by simp)
  have hact : f.act i y = f.act i x := by
    simp [y, f.act_infinitesimal, hf']
  have hx : x.t = a P.param := P.delta_y.t_map a
  have hxr : x.map (red P.O) = P.delta := by
    exact (Pt.map_map ..).trans (Pt.map_id _)
  have hyr : y.map (red P.O) = P.delta := by
    rw [Pt.map_add, infinitesimal_map, hxr]
    simp [red_apply]
    exact add_zero P.delta

  have xna : ¬ x.IsAff := fun e => P.delta_na (hxr ▸ e.map (red P.O))
  have yna : ¬ y.IsAff := fun e => P.delta_na (hyr ▸ e.map (red P.O))
  have yt := Pt.atY_of_not yna
  have ht₀ : P.reduce P.param = 0 := (P.delta_reduce.zero_iff P.delta_na).mp rfl
  have hy₁ : fst y.t = P.param := by
    rw [← red_apply, ← yt.t_map, hyr]
    rfl
  have hy₂ : P.reduce (snd y.t) = 1 := by
    let q := mapCoeff P.reduce
    have hxq : x.map q = 0 := by
      rw [Pt.map_zero_iff xna, hx]
      ext <;> simp [a, q, ht₀]
    rw [← snd_mapCoeff, ← yt.t_map, Pt.map_add, hxq, zero_add,
      infinitesimal_map, t_infinitesimal]
    simp

  have hass : Associated (x.t ^ f.ram) (y.t ^ f.ram) := by
    exact (act_ram hf i x xna).symm.trans (hact ▸ act_ram hf i y yna)
  obtain ⟨u,hu⟩ := hass.dvd
  rw [hx, ← _root_.map_pow] at hu
  have he := congrArg snd hu
  rw [snd_pow, hy₁] at he
  simp [a, nsmul_eq_mul] at he

  have he' : (f.ram : P.O) * snd y.t = P.param * snd u := by
    apply mul_left_cancel₀ (pow_ne_zero (f.ram-1) P.param_irr.ne_zero)
    rw [mul_left_comm _ (f.ram : P.O), he, ← mul_assoc _ P.param,
      ← pow_succ, Nat.sub_add_cancel (ram_pos hf)]
  simpa [hy₂, ht₀] using congrArg P.reduce he'

end Hom

section

variable [IsAlgClosed k]

private lemma ss_iff {f : E.Hom F} (hf : f ≠ 0) (n : ℕ) :
    E.Supersingular n ↔ F.Supersingular n := by
  have := Hom.finite_ker hf
  constructor
  · intro h Q hQ
    obtain ⟨P,rfl⟩ := Hom.pt_surjective hf Q
    rw [← map_nsmul] at hQ
    have hi : Function.Injective (fun x : f.pt.ker => n • x) := by
      intro x y e
      apply sub_eq_zero.mp
      exact Subtype.ext (h _ (congrArg Subtype.val
        (show n • (x-y) = 0 by rw [smul_sub]; exact sub_eq_zero.mpr e)))
    obtain ⟨x,hx⟩ := Finite.injective_iff_surjective.mp hi ⟨_, hQ⟩
    have : x.val = P := sub_eq_zero.mp (h _ (by
      rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val hx))
    subst P
    exact x.property

  · intro h P hP
    have hn : n ≠ 0 := by
      rintro rfl
      obtain ⟨x,hx⟩ := exists_ne (0 : F.Pt)
      exact hx (h x (zero_smul ..))
    have hk (x : E.Pt) (hx : n • x ∈ f.pt.ker) : x ∈ f.pt.ker :=
      h _ (by rw [← map_nsmul]; exact hx)
    have hs : Function.Surjective (fun x : f.pt.ker => n • x) := by
      rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := E.nsmul_surjective hn y
      exact ⟨⟨x,hk x hy⟩,rfl⟩
    let z : f.pt.ker := ⟨P,hk P (hP ▸ f.pt.ker.zero_mem)⟩
    have e : z = 0 := Finite.injective_iff_surjective.mpr hs (Subtype.ext (hP.trans (nsmul_zero n).symm))
    exact congrArg Subtype.val e

private lemma laws : KernelLaw k where
  card_dvd f := by
    by_cases h : f = 0
    · rw [Hom.degree_eq_zero.mpr h]; exact dvd_zero _
    rw [Hom.degree_eq_card_mul h]; exact dvd_mul_right _ _
  iso_of_kernel f g hf hd hk := by
    have hg : g ≠ 0 := Hom.degree_eq_zero.not.mp (hd ▸ Hom.degree_ne hf)
    have he : f.ram = g.ram := by
      have := Hom.finite_ker hg
      rw [Hom.degree_eq_card_mul hf, Hom.degree_eq_card_mul hg, hk] at hd
      exact mul_left_cancel₀ (Nat.card_pos.ne') hd
    obtain ⟨l,rfl⟩ := Hom.factor_kernel hf hg hk.le he.le

    have hl : l.degree = 1 :=
      mul_right_cancel₀ (Hom.degree_ne hf) (by rw [one_mul, ← Hom.degree_comp]; exact hd.symm)
    obtain ⟨σ,rfl⟩ := Hom.of_degree_one hl
    exact ⟨σ,rfl⟩
  etale f hd := by
    have hf : f ≠ 0 := Hom.degree_eq_zero.not.mp (fun e => hd (by rw [e, Nat.cast_zero]))
    rw [Hom.etale_iff]
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact hd (by rw [Hom.degree_eq_card_mul hf, Nat.cast_mul, Hom.wild hf h, mul_zero])
  divisible {E F} f {n} hn h := by
    by_cases hf : f = 0
    · exact ⟨0,by rw [hf, smul_zero]⟩
    have hn' : (n : E.End) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => hn (by rw [e, Nat.cast_zero]))
    have := Hom.etale_natCast (E := E) n hn.isUnit
    have hk : (n : E.End).pt.ker ≤ f.pt.ker := fun P hP =>
      h P (by simpa only [AddMonoidHom.mem_ker, Hom.natCast_pt] using hP)
    obtain ⟨g,rfl⟩ := Hom.factor_kernel hn' hf hk (by rw [Hom.ram_etale hn']; exact Hom.ram_pos hf)
    exact ⟨g,(Hom.comp_natCast ..).symm⟩
  ss_iff _ h p := ss_iff h p

end

/-! ### Frobenius -/

section
variable (p : ℕ) [Fact p.Prime] [CharP k p]


private def frAux {R : Type} [CommRing R] (i : k →+* R) : R →+* R where
  toFun x := x ^ p
  map_zero' := zero_pow (NeZero.ne p)
  map_one' := one_pow _
  map_mul' := by intros; rw [mul_pow]
  map_add' x y := by
    rw [add_pow_prime_eq (Fact.out : p.Prime),
      ← map_natCast i, CharP.cast_eq_zero k p, map_zero]
    simp

private lemma relative_frob [IsAlgClosed k] (E : EC k) :
    ∃ f : E.Hom (E.map (frobenius k p)), f.degree = p ∧ f.pt.ker = ⊥ ∧
      ∀ P, f.pt P = P.map _ := by
  have he {R : Type} [CommRing R] (i : k →+* R) :
      (E.map i).map (frAux p i) = (E.map (frobenius k p)).map i := by
    change E.map ((frAux p i).comp i) = E.map (i.comp (frobenius k p))
    exact congrArg _ (RingHom.ext (fun x => (map_pow i x p).symm))
  obtain ⟨f,hf⟩ := Hom.exists_of_nat (E := E) (F := E.map (frobenius k p))
    (fun i P => P.mapTo _ (he i)) (fun i P Q => Pt.mapTo_add ..)
    (fun i P j => Pt.ext (by
      simp only [Pt.val_mapTo, Pt.val_map, Scheme.pt.map_map]
      have h : (frAux p (j.comp i)).comp j = j.comp (frAux p i) :=
        RingHom.ext fun x => (map_pow j x p).symm
      calc
        _ = (P.val.map j).map (frAux p (j.comp i)) := rfl
        _ = P.val.map ((frAux p (j.comp i)).comp j) := Scheme.pt.map_map ..
        _ = _ := congrArg (fun u => P.val.map u) h))
  have hpt (P) : f.pt P = P.map _ := hf (RingHom.id k) P

  have hi : Function.Injective f.pt := fun P Q e =>
    Pt.map_injective (frobenius k p).injective ((hpt P).symm.trans (e.trans (hpt Q)))
  have hk : f.pt.ker = ⊥ := (AddMonoidHom.ker_eq_bot_iff _).mpr hi
  have hn : f ≠ 0 := by
    rintro rfl
    obtain ⟨x,hx⟩ := exists_ne (0 : E.Pt)
    exact hx (hi (by simp))

  let P : E.Pt := 0
  have ha : (f.act _ P.delta).t = P.param ^ p := by
    rw [hf]
    exact P.delta_y.t_map (frAux p P.inc)
  have hre : Associated (P.param ^ p) (P.param ^ f.ram) := by
    rw [← ha]
    exact Hom.act_ram hn _ _ P.delta_na
  refine ⟨f, ?_, hk, hpt⟩
  rw [Hom.degree_eq_card_mul hn, hk]

  suffices f.ram = p by simp [this]
  apply (Nat.cast_injective (R := ENat))
  rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal P.O,
    ← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal P.O,
    ← P.span_param, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr hre]


variable [IsAlgClosed k]

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] in
private lemma ss_ker (E : EC k) (h : E.Supersingular p) :
    (p : E.End).pt.ker = ⊥ := by
  apply le_bot_iff.mp
  intro P hp
  rw [AddMonoidHom.mem_ker, Hom.natCast_pt] at hp
  exact h P hp

private lemma charLaws : CharKernelLaw k p where
  frob E := by
    obtain ⟨f,hd,-,h⟩ := relative_frob p E
    exact ⟨f,hd,h⟩
  ss_j E h := by
    obtain ⟨f,hf,hf',-⟩ := relative_frob p E
    obtain ⟨g,hg,hg',-⟩ := relative_frob p (E.map (frobenius k p))
    obtain ⟨σ,-⟩ := laws.iso_of_kernel (p : E.End) (g.comp f)
      (Nat.cast_ne_zero.mpr (NeZero.ne p))
      (by rw [Hom.degree_natCast, Hom.degree_comp, hg, hf, sq])
      (by
        rw [ss_ker p E h, eq_comm, AddMonoidHom.ker_eq_bot_iff]
        rw [AddMonoidHom.ker_eq_bot_iff] at hf' hg'
        intro P Q e
        rw [Hom.comp_pt, Hom.comp_pt] at e
        exact hf' (hg' e))
    have hj := σ.j.symm

    change (E.toWeierstrassCurve.map ((frobenius k p).comp (frobenius k p))).j = _ at hj
    rw [WeierstrassCurve.map_j] at hj
    rw [sq, pow_mul]
    exact hj
  ordinary E h n := by
    have hn : (p : E.End) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have hc : Nat.card (E.torsion p) = p := by
      rw [torsion_eq_ker]
      have he := Hom.wild hn (by rw [Hom.tangent_natCast, CharP.cast_eq_zero])
      obtain ⟨m,hm⟩ := (CharP.cast_eq_zero_iff k p _).mp he
      have hd := Hom.degree_eq_card_mul hn
      rw [hm, Hom.degree_natCast, mul_left_comm, sq] at hd
      rcases (Nat.dvd_prime Fact.out).mp ⟨m, mul_left_cancel₀ (NeZero.ne _) hd⟩ with hz|hz
      · obtain ⟨P,hP,hP'⟩ := (E.ordinary_iff _).mp h
        have : P ∈ (p : E.End).pt.ker := by rw [AddMonoidHom.mem_ker, Hom.natCast_pt]; exact hP
        rw [AddSubgroup.card_eq_one.mp hz] at this
        exact (hP' this).elim
      · exact hz
    have surj := E.nsmul_surjective (NeZero.ne p)
    obtain ⟨b⟩ := TateModule.nonempty_basis_of_card (ι := Fin 1) surj (by simpa using hc)
    exact ⟨((TateModule.redBasis b surj n).equivFun.trans
      (LinearEquiv.funUnique ..)).symm.toAddEquiv⟩
  divisible_ss {E F} f h hd := by
    by_cases hf : f = 0
    · exact ⟨0,by rw [hf, smul_zero]⟩
    have hc : Nat.Coprime p (Nat.card f.pt.ker) := by
      have hp : p.Prime := Fact.out
      have := Hom.finite_ker hf
      let := Fintype.ofFinite f.pt.ker
      rw [hp.coprime_iff_not_dvd, Nat.card_eq_fintype_card]
      intro he
      obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p he
      have xt := addOrderOf_nsmul_eq_zero x
      rw [hx] at xt
      have xz : x = 0 := Subtype.ext (h x.val (congrArg Subtype.val xt))
      rw [xz, addOrderOf_zero] at hx
      exact hp.ne_one hx.symm
    rw [Hom.degree_eq_card_mul hf] at hd
    have hram : p ^ 2 ≤ f.ram := Nat.le_of_dvd (Hom.ram_pos hf)
      ((hc.pow_left 2).dvd_of_dvd_mul_left hd)
    have hn : (p : E.End) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have he := Hom.degree_eq_card_mul hn
    rw [Hom.degree_natCast, AddSubgroup.card_eq_one.mpr (ss_ker p E h), one_mul] at he
    rw [he] at hram
    obtain ⟨g,hg⟩ := Hom.factor_kernel hn hf (by rw [ss_ker p E h]; exact bot_le) hram
    exact ⟨g, (Hom.comp_natCast g p).symm.trans hg⟩


end

theorem KernelTheory.assemblyStep : KernelTheory where
  law _ _ _ := laws
  charLaw _ _ _ p _ _ := charLaws p

end OAI.NumberTheory.Transcendence.Modularity.EC
