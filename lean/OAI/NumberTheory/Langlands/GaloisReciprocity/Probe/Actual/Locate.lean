module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Locator
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual.ActualPort
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
import OAI.NumberTheory.Langlands.LocalMaps
import OAI.NumberTheory.Langlands.Inflate
import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic

/-! Dictionary proof by localization squares. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual

open GlobalLanglandsGroup LocalWeil Topology WeilDegree

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K] [LocCompatible K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {q : Nat.Primes}


private lemma lift {A B C : Type}
    [Group A] [TopologicalSpace A] [WeilDegree A]
    [Group B] [TopologicalSpace B] [WeilDegree B]
    [Group C] [TopologicalSpace C] [WeilDegree C]
    (f : A →ₜ* C) (g : B →ₜ* C)
    (hf : Compatible f.toMonoidHom) (hg : Compatible g.toMonoidHom)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (eg : IsEmbedding g) :
    ∃ l : A →ₜ* B, Function.Surjective l ∧ Compatible l.toMonoidHom ∧
      ∀ x, g (l x) = f x := by
  choose l hl using fun x => sg (f x)
  let a : A →ₜ* B := {
    toFun := l
    map_one' := eg.injective (by rw [hl]; simp)
    map_mul' := fun x y => eg.injective (by rw [map_mul, hl, hl, hl, map_mul])
    continuous_toFun := eg.continuous_iff.mpr (by simp only [Function.comp_def, hl]; exact f.continuous)
  }
  refine ⟨a, fun y => ?_, ⟨a.continuous, 1, ?_, fun x => ?_⟩, hl⟩
  · obtain ⟨x,h⟩ := sf (g y)
    exact ⟨x, eg.injective ((hl x).trans h)⟩
  · rw [hf.q_eq, hg.q_eq, hf.d_eq_one_of_surjective sf, hg.d_eq_one_of_surjective sg, pow_one, pow_one]
  · have h : deg (g.toMonoidHom (l x)) = deg (f.toMonoidHom x) := congrArg deg (hl x)
    rw [hg.deg_eq, hf.deg_eq, hf.d_eq_one_of_surjective sf, hg.d_eq_one_of_surjective sg,
      Nat.cast_one, one_mul] at h
    rw [Nat.cast_one]
    exact h


variable (s : Split (fieldMask e) q.val)

private lemma square (v : FinPlace F) (vp : v.p = q)
    (r : ZF K (.id ℚ)) (u : K)
    (hu : u * π K r ∈ KF K e)
    (g : ClosureHom (bot q).Comp v.Comp) (hg : Continuous g.base)
    (sg : Function.Surjective (map g hg))
    (comm : ∀ z : LocalWeil v.Comp × SU2,
      locFin K (.id ℚ) (bot q) (map g hg z.1, z.2) * r =
      r * (axis K e).map (locFin K e v z)) :
    Nonempty (Neighbor (port K q) s u v) := by
  obtain ⟨l,ls,lc,ll⟩ := lift (lower q) (map g hg) (compatible_map ..)
    (compatible_map ..) (onto q) sg (isOpenEmbedding_map ..).isEmbedding
  let c : KF K e := ⟨_, hu⟩
  let L := port K q
  have sq w x :
      fieldMask.toKF K e (L.lift s u (w,x)) =
        c * (locFin K e v (l w,x)).2 * c⁻¹ := by
    apply Subtype.ext
    change u * π K (locFin K (.id ℚ) (bot q) (lower q w,x)) * u⁻¹ =
      u * π K r * _ * (u * π K r)⁻¹
    have h := congrArg (π K) (comm (l w,x))
    rw [map_mul, map_mul, π_map] at h
    rw [← ll, mul_inv_rev, mul_assoc u (π K r), ← h]
    group
  refine ⟨vp, l, ls, lc, fun w => ?_, fun P h => ?_⟩

  · obtain ⟨h,hg⟩ := LocCompatible.gal_fin (K := K) e v v.loc rfl
    rw [← L.gal_lift s u w 1, ← fieldMask.gal_toKF, sq, map_mul, map_mul, map_inv]
    symm
    change IsConj _ (_ * ZF.gal K e _ * _)
    rw [hg]
    exact (isConj_iff.mpr ⟨h,rfl⟩).trans (isConj_iff.mpr ⟨_,rfl⟩)
  · ext ⟨w,x⟩
    let Q := P.comp (ContinuousMonoidHom.inr ..)
    change Q.char (fieldMask.toKF K e (L.lift s u (w,x))) = P.char _
    rw [sq, Q.char_conj]
    exact congrArg (fun R => Param.char R (locFin K e v (l w,x))) h.comp_snd


include s in
private lemma lands (z : ZF K (.id ℚ)) (x) :
    z * locFin K (.id ℚ) (bot q) x * z⁻¹ ∈ (axis K e).map.toMonoidHom.range := by
  obtain ⟨w,x⟩ := x
  obtain ⟨w,rfl⟩ := onto q w
  rw [← π_mem_iff, map_mul, map_mul, map_inv]
  exact ((port K q).lift s (π K z) (w,x)).property


public theorem locator [LocMackey K] : Locator (port K) where
  find {F} _ _ {e q} s := by
    let a := axis K e
    let b : LocalMaps a.f.base := default
    let I := LocalMaps.FinFiber a.f.base (bot q)
    have iff (v : FinPlace F) : v.restrict a.f.base = bot q ↔ v.p = q := by
      rw [← FinPlace.ratEquiv.injective.eq_iff, FinPlace.ratEquiv_apply, FinPlace.p_restrict,
        Equiv.apply_symm_apply]
    obtain ⟨r,hr⟩ := LocMackey.fin a (bot q) (Subtype.val (p := _)) Subtype.val_injective
      (fun w => ⟨fun h => ⟨⟨w,h⟩,rfl⟩, by rintro ⟨w,rfl⟩; exact w.2⟩)
      (b.finite _) (b.cont_fin _) (b.comm_fin _)
    let H := a.map.toMonoidHom.range
    let f := (locFin K (.id ℚ) (bot q)).toMonoidHom
    have key (i : I) z (h : z * r i ∈ H) :
        Nonempty (Neighbor (port K q) s (π K z) i.val) := by
      have hm := (π_mem_iff e _).mpr h
      rw [map_mul] at hm
      refine square s i.val ((iff _).mp i.2) (r i) _ ((mem_galMask_fieldMask ..).mp hm)
        _ (b.cont_fin _ i) ?_ (hr.comm i)
      intro w
      obtain ⟨y,hy⟩ := lands s (r i)⁻¹ (w,1)
      rw [inv_inv, mul_assoc, eq_inv_mul_iff_mul_eq] at hy
      obtain ⟨x,hx,-⟩ := hr.stabilizer hy.symm
      exact ⟨_,congrArg Prod.fst hx⟩
    constructor
    · intro u
      obtain ⟨z,rfl⟩ := π_surj u
      obtain ⟨i,x,y,h⟩ := hr.surj z⁻¹
      refine ⟨_, key i z ?_⟩
      have : (z * f x * z⁻¹) * (z * r i) ∈ H := by
        rw [mul_assoc, inv_mul_cancel_left, mul_assoc, h, mul_inv_cancel_left]
        exact ⟨_,rfl⟩
      exact (H.mul_mem_cancel_left (lands s z x)).mp this
    · intro v hv
      let i : I := ⟨v,(iff v).mpr hv⟩
      exact ⟨_, key i (r i)⁻¹ (by simp)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual
