module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Read
import OAI.NumberTheory.Langlands.MoveArch
import OAI.NumberTheory.Langlands.PlacesRestrict
import OAI.NumberTheory.Langlands.PointRestrict

/-! The subgroup-restriction recovery also works if the datum at a field
is just the stabilizer subgroup in Z_F (and marking), not a choice of
point! It suffices to choose an overlying absolute stabilizer for which
the intersection is correct, use `Read` there, and apply the comparison here.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Recovered

open Langlands

open _root_.NumberField Langlands.LocalWeil

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K] [GenuineWeil K]
  [HasCoeff K] [HasPicard K] (r : Recovered K)
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

omit [FullLocal K] [FullLocalBasic K] [GenuineWeil K] [HasCoeff K] [HasPicard K] in
private theorem swap (v : Place ℚ) (w : Place F) (Q Q' : Prolong K ι w)
    (P : Prolong K (.id ℚ) v) (h : P.pt = Q.pt) (hl : Q.loc = Q'.loc) :
    ∃ P' : Prolong K (.id ℚ) v, P'.pt = Q'.pt ∧ P.loc = P'.loc := by
  refine ⟨⟨Q'.pt, ?_, P.loc, P.loc_base, ?_⟩, rfl, rfl⟩
  · have ht := Q'.pt.restrict_rational ι
    have hu := Q.pt.restrict_rational ι
    rw [Q.place, ← h, PlacePt.rational, P.place] at hu
    rw [Q'.place, hu, PlacePt.rational] at ht
    exact ht.symm
  · intro x
    rw [Q'.abv, ← hl, ← Q.abv, ← h]
    exact P.abv x

omit [FullLocal K] [FullLocalBasic K] [GenuineWeil K] [HasCoeff K] [HasPicard K] in
private theorem move {v : Place ℚ} {w : Place F} {Q Q' : Prolong K ι w}
    {P' : Prolong K (.id ℚ) v} (hp : P'.pt = Q'.pt)
    (hd : Q.D = Q'.D)
    {z : ZF K ι} (hz : z ∈ Q.D) {t}
    (e : ZF.subtype K ι z = ZF.subtype K (.id ℚ) t) :
    t ∈ P'.D := by
  rw [hd] at hz
  change ZF.subtype K (.id ℚ) t ∈ P'.pt.D
  rwa [← e, hp]

include r

private theorem move_deligne {v : FinPlace ℚ} {w : FinPlace F} {Q Q' : Prolong K ι w}
    {P P' : Prolong K (.id ℚ) v} (hp : P.pt = Q.pt) (hp' : P'.pt = Q'.pt)
    (hd : Q.D = Q'.D) :
    deligne P ⊆ deligne P' := by
  obtain ⟨-, g, hc, hs⟩ := (r.read ι).compatible _ _ _ _ hp
  obtain ⟨c, h⟩ := (r.read ι).finite v P w Q hp g hc hs
  intro z hz
  refine ⟨?_, hz.2⟩
  rw [(r.finite P).image] at hz
  obtain ⟨u, rfl⟩ := hz
  apply move hp' hd (Q.genuineLocFin_mem (1, c⁻¹ * u * c))
  rw [h, map_one, show c * (c⁻¹ * u * c) * c⁻¹ = u by group]

theorem fixed_finite (w : FinPlace F) (Q Q' : Prolong K ι w)
    (hd : Q.D = Q'.D) (hl : Q.loc = Q'.loc) :
    ∃ c, ∀ x u, Q.genuineLocFin (x, u) = Q'.genuineLocFin (x, c * u * c⁻¹) := by
  let v := w.restrict (algebraMap ℚ F)
  obtain ⟨P, hp⟩ : ∃ P : Prolong K (.id ℚ) v, P.pt = Q.pt := by
    simpa only [Place.restrict_finite] using (r.read ι).below _ Q
  obtain ⟨P', hp', hl'⟩ := swap (ι := ι) v w Q Q' P hp hl
  obtain ⟨-, g, hc, hs⟩ := (r.read ι).compatible _ _ _ _ hp
  obtain ⟨c, h⟩ := (r.read ι).finite v P w Q hp g hc hs
  obtain ⟨c', h'⟩ := (r.read ι).finite v P' w Q' hp' g hc (by rwa [← hl', ← hl])
  have e : deligne P = deligne P' := (r.move_deligne hp hp' hd).antisymm
    (r.move_deligne hp' hp hd.symm)

  obtain ⟨Y, -, -, m⟩ := (r.finite P).exists_detector
  have m' : Marks P' (extended Y) :=
    ⟨m.simple, m.dim, by rw [← e]; exact m.sees, m.trace⟩
  have weil x : P.genuineLocFin (map g hc x,1) = P'.genuineLocFin (map g hc x,1) := by
    symm
    obtain ⟨-, k, l⟩ := ((r.finite P).weil _ m (map g hc x) _).mp rfl
    refine ((r.finite P').weil _ m' _ _).mpr ⟨?_, k, by rw [← hl']; exact l⟩
    apply move hp' hd (Q.genuineLocFin_mem (x, 1))
    rw [h, mul_one, mul_inv_cancel]

  obtain ⟨a, -, s⟩ := (r.finite P').inner (P.genuineLocFin.comp (.inr ..))
    (fun _ _ b => congrArg Prod.snd ((r.guesses.finite P).injective b))
    ((r.finite P).image.symm.trans e)
  change ∀ u, P.genuineLocFin (1,u) = _ at s
  refine ⟨c'⁻¹ * a * c, fun x u => ZF.subtype_injective _ _ ?_⟩
  rw [h, h']
  congr 1
  conv_lhs =>
    rw [show (map g hc x, c*u*c⁻¹) = (map g hc x,1)*(1,c*u*c⁻¹) by simp]
    rw [map_mul, weil, s, ← map_mul]
  rw [show c' * (c'⁻¹*a*c * u * (c'⁻¹*a*c)⁻¹) * c'⁻¹ = a * (c*u*c⁻¹) * a⁻¹ by group]
  simp

theorem fixed_infinite (w : InfinitePlace F) (Q Q' : Prolong K ι w)
    (hd : Q.D = Q'.D) (hl : Q.loc = Q'.loc) :
    ∃ c, ∀ x, Q.locInf x = Q'.locInf (c * x * c⁻¹) := by
  let v := w.comap (algebraMap ℚ F)
  obtain ⟨P, hp⟩ : ∃ P : Prolong K (.id ℚ) v, P.pt = Q.pt := by
    simpa only [Place.restrict_infinite] using (r.read ι).below _ Q
  obtain ⟨P', hp', hl'⟩ := swap (ι := ι) v w Q Q' P hp hl
  obtain ⟨-, g, hc, hs⟩ := (r.read ι).compatible _ _ _ _ hp
  obtain ⟨c, h⟩ := (r.read ι).infinite v P w Q hp g hc hs
  obtain ⟨c', h'⟩ := (r.read ι).infinite v P' w Q' hp' g hc (by rwa [← hl', ← hl])

  obtain ⟨u, e, he⟩ := (r.arch v).orients (embedding P)
  have he' : Orients qi (embedding P') u e := by
    rw [embedding, ← hl']; exact he

  have eq (z) : Q.locInf (ofComplex _ z) = Q'.locInf (ofComplex _ z) := by
    have s t : ofComplex w.Comp t * ofComplex w.Comp z * (ofComplex w.Comp t)⁻¹ =
        ofComplex w.Comp z := by
      rw [← map_mul, mul_comm t z, map_mul, mul_inv_cancel_right]
    specialize h (ofComplex _ z)
    specialize h' (ofComplex _ z)
    rw [s, map_ofComplex] at h h'
    apply ZF.subtype_injective
    rw [h, h']
    congr 1
    symm
    refine ((r.arch v).complex P' u e he' _ _).mpr
      ⟨move hp' hd (Q.locInf_mem _) h, (((r.arch v).complex P u e he _ _).mp rfl).2⟩

  obtain ⟨d, -, d'⟩ := Q'.locInf_unique Q.locInf.toMonoidHom
    (fun x => hd ▸ Q.locInf_mem x)
    (fun x => by rw [← hl]; exact Q.gal_locInf x) eq
  exact ⟨_, d'⟩

/-- Also allowing change of coordinates at the same finite prolongation. -/
theorem fixed_reindex (w : FinPlace F) (Q Q' : Prolong K ι w)
    (hd : Q.D = Q'.D) (h : Q.pt.abv = Q'.pt.abv)
    (f : ClosureHom w.Comp w.Comp) (hf : Continuous f.base) (e : f.comp Q.loc = Q'.loc) :
    ∃ c, ∀ x u, Q'.genuineLocFin (x, u) = Q.genuineLocFin (map f hf x, c * u * c⁻¹) := by
  let M : Prolong K ι w :=
    ⟨Q.pt, Q.place, Q'.loc, Q'.loc_base, fun _ => by rw [h, Q'.abv]⟩
  obtain ⟨a, ha⟩ := r.fixed_finite w Q' M hd.symm rfl
  let v := w.restrict (algebraMap ℚ F)
  obtain ⟨P, hp⟩ : ∃ P : Prolong K (.id ℚ) v, P.pt = Q.pt := by
    simpa only [Place.restrict_finite] using (r.read ι).below _ Q
  obtain ⟨-, g, hc, hs⟩ := (r.read ι).compatible _ _ _ _ hp
  obtain ⟨c, h⟩ := (r.read ι).finite v P w Q hp g hc hs
  obtain ⟨d, d'⟩ := (r.read ι).finite v P w M hp (f.comp g) (hf.comp hc)
    (by rw [ClosureHom.comp_assoc, hs, ← ClosureHom.comp_assoc, e])
  refine ⟨c⁻¹*d*a, fun x u => ZF.subtype_injective _ _ ?_⟩
  rw [ha, h, d', map_comp_apply g hc f hf]
  rw [show c * (c⁻¹*d*a * u * (c⁻¹*d*a)⁻¹) * c⁻¹ = d * (a*u*a⁻¹) * d⁻¹ by group]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Recovered
