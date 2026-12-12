module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCusp
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! Pulling cusp witnesses through a reparametrization fixing zero. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.CuspWitness

open AlgebraicGeometry CategoryTheory Limits Polynomial Cusp

variable {T : SchFT ℚ}

private lemma bij_aux {X Y S X' Y' S' : Scheme.{0}} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : S' ⟶ S} (w : f' ≫ b = a ≫ f)
    {u : X ⟶ S} {u' : X' ⟶ S'} {v : Y ⟶ S} {v' : Y' ⟶ S'}
    (hu : f' ≫ v' = u') (ha : IsPullback a u' u g) (hb : IsPullback b v' v g)
    (H : Y.Raw) (t : S'.pt ℂ)
    (bij : Set.BijOn f.pt {x | u.pt x = g.pt t}
      {y | v.pt y = g.pt t ∧ ¬IsUnit (H y.support)}) :
    Set.BijOn f'.pt {x | u'.pt x = t}
      {y | v'.pt y = t ∧ ¬IsUnit (b.rawMap H y.support)} := by
  have w' (x : X'.pt ℂ) : b.pt (f'.pt x) = f.pt (a.pt x) := by
    rw [← Scheme.pt.pt_comp, w, Scheme.pt.pt_comp]
  have ha' {x : X'.pt ℂ} (hx : u'.pt x = t) : u.pt (a.pt x) = g.pt t := by
    rw [ha.pt_comm, hx]
  have hu' {x : X'.pt ℂ} (hx : u'.pt x = t) : v'.pt (f'.pt x) = t := by
    rw [← Scheme.pt.pt_comp, hu, hx]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hu' hx, ?_⟩
    rw [Scheme.Hom.isUnit_rawMap, ← Scheme.pt.support_pt, w']
    exact (bij.mapsTo (ha' hx)).2
  · rintro x (hx : u'.pt x = t) y (hy : u'.pt y = t) e
    exact ha.pt_ext (bij.injOn (ha' hx) (ha' hy) (by rw [← w', ← w', e])) (hx.trans hy.symm)
  · rintro y ⟨hy, he⟩
    rw [Scheme.Hom.isUnit_rawMap, ← Scheme.pt.support_pt] at he
    obtain ⟨x, hx, hxy⟩ := bij.surjOn (show _ ∧ _ from ⟨by rw [hb.pt_comm, hy], he⟩)
    refine ⟨ha.ptLift x t hx, ha.ptLift_snd .., hb.pt_ext ?_ ?_⟩
    · rw [w', ha.ptLift_fst, hxy]
    · exact (hu' (ha.ptLift_snd ..)).trans hy.symm

variable {α : Type} {r : ℕ} {F F' : Cube α ⥤ SchFT ℚ[X]}
  {b : Beacon F r} {d : ℚ[X]}

/-- Transport the witness to a pulled-back family. A multiple `d'` of
the resubstituted puncture polynomial is allowed. -/
def baseChange (w : CuspWitness b d T)
    {g : ℚ[X] →+* ℚ[X]} (a : SFT.CartNat (Sp.map g) F' F)
    (h : X ∣ g X) {d' : ℚ[X]} (hd : g d ∣ d') :
    CuspWitness (b.baseChange a h) d' T := by
  let A := a.app Cube.empty
  let s : Space T ⟶ Space T := prod.map (𝟙 _) (Sp.map g)
  let p' := A.hom ≫ w.p
  have cm : map T p' ≫ s = A.hom ≫ map T w.p := by
    simp [s, Cusp.map, p']
  exact {
    p := p'
    x := w.x
    finite := w.finite
    surj := w.surj
    faces i := by
      rw [Beacon.baseChange_face, w.faces]
      unfold p'
      rw [Category.assoc]
      rfl
    H := s.rawMap w.H
    reg := by
      have hw : s ≫ prod.fst ≫ w.x = prod.fst ≫ w.x := by
        rw [← Category.assoc, prod.map_fst, Category.comp_id]
      have hr := w.reg.pull s
      rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hw] at hr
      exact hr
    center := by
      have hz : (evalRingHom 0).comp g = evalRingHom 0 := by
        apply Polynomial.ringHom_ext
        · intro z
          exact DFunLike.congr_fun (show ((evalRingHom 0).comp g).comp C =
            (evalRingHom 0).comp C from Subsingleton.elim ..) z
        · obtain ⟨q, hq⟩ := h
          simp [hq]
      have hz' : zero T ≫ s = zero T := by
        simp [s, zero, ← Sp.map_comp, hz]
      rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hz', w.center]
    image y := by
      rw [s.isUnit_rawMap, ← Scheme.Hom.comp_apply, cm, Scheme.Hom.comp_apply]
      exact w.image _
    bij t ht := by
      refine bij_aux cm (prod.lift_snd ..) A.pb
        (IsPullback.of_prod_snd_with_id _ _).flip w.H t (w.bij _ ?_)
      rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply]
      exact ne_zero_of_dvd_ne_zero ht (map_dvd _ hd)
  }

end OAI.NumberTheory.Transcendence.MumfordTate.M.CuspWitness
