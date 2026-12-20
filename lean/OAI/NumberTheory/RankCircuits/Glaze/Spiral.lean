module
-- OAI.NumberTheory.EllipticRank changes: station; sharp width; commutation for struts.
public import OAI.NumberTheory.RankCircuits.Glaze.Wire
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
set_option synthInstance.maxSize 4096
namespace Scope
variable {z : Station} (p : z.Scope)

@[trop_unfold] abbrev double := p.w + p.w
@[trop_unfold] abbrev triple := p.w + p.double

variable {o : Obs z.G}

lemma val_view_V (z : Sheets true) {o : Obs z.G} (u : ℝˢ)
    (x : z.C.Pin o z.w) (h : x ∈ₕ z.v u) :
    (z.v u).val ((z.V u).view x h) = x :=
  Zone.val_view _ _ _

/-- Base shift on wire tokens. -/
abbrev raise (x : z.C.Pin o z.w) := z.C.act (z.rung p.radix) x

lemma raise_comm (M : z.intGrid) (x : z.C.Pin o z.w) :
    p.raise (z.C.act (z.strut M) x) = z.C.act (z.strut M) (p.raise x) := by
  unfold raise; rw [← act_comp,rung_comm,act_comp]

variable {u : ℝˢ}

/-- Radix prepend. -/
def wind (h : z.Width u) : z.V p.w ×ₕ z.V u ≃ₕ z.V (p.w + u) :=
  ⟨_, z.vx_radix p.width h (by trop) p.radix_pos (by trop) p.radix_fine⟩

lemma wind_val (h : z.Width u) (x : (z.V p.w ×ₕ z.V u).El o) :
    (z.v _).val (p.wind h x) =
      (z.v _).val x.fst + p.raise ((z.v _).val x.snd) := by
  have l := p.width.pass (show z.Width (p.w+u) by trop) (by trop)
  have r : z.Pass u (p.w+u) (z.natMat p.radix) :=
    ⟨h,by trop,z.ok_natMat _, by trop [p.radix_fine]⟩
  simp only [wind,Hom.copair_apply]
  erw [Zone.val_add,z.vx_val l,z.vx_val r,z.track_one,act_id,
    raise,rung_track]

lemma raise_mem (h : z.Width u) {x : z.C.Pin o z.w} (hx : x ∈ₕ z.v u) :
    p.raise x ∈ₕ z.v (p.w+u) := by
  have r := (z.v _).val_mem (p.wind h (HX.Obj.El.pair 0 ((z.V _).view x hx)))
  simp [wind_val] at r
  rwa [val_view_V] at r

lemma raise_zero (h : z.Width u) {x : z.C.Pin o z.w} (hx : x ∈ₕ z.v u)
    (g : p.raise x ∈ₕ z.v p.w) : x = 0 := by
  let y := ((z.V _).view (p.raise x) g).pair (- ((z.V _).view x hx))
  have e : y = 0 := by
    rw [← (p.wind h).apply_eq_zero, ← Zone.val_inj, wind_val]
    simp [y,raise]
    rw [val_view_V,val_view_V]; simp
  have a := congrArg (fun a => (z.v u).val a.snd) e
  simp [y] at a
  rwa [val_view_V,neg_eq_zero] at a

lemma v_le_double : z.v p.w ≤ z.v p.double := z.v_mono p.width (by trop) (by trop)

lemma peel {x : z.C.Pin o z.w} (hx : x ∈ₕ z.v p.double) :
    ∃ y ∈ₕ z.v p.w, x - p.raise y ∈ₕ z.v p.w := by
  obtain ⟨q,e⟩ := (p.wind p.width).surjective ((z.V _).view x hx)
  refine ⟨_,(z.v _).val_mem q.snd, ?_⟩
  have b := p.wind_val p.width q
  rw [e,val_view_V] at b
  rw [b, add_sub_cancel_right]
  exact Zone.val_mem ..

lemma raise_restrict {x : z.C.Pin o z.w} (hx : x ∈ₕ z.v p.double)
    (g : p.raise x ∈ₕ z.v p.double) : x ∈ₕ z.v p.w := by
  obtain ⟨y,my,e⟩ := p.peel g
  have t := p.raise_zero (by trop) ((z.v _).sub_mem hx (p.v_le_double my))
    (by simpa [raise] using e)
  exact (sub_eq_zero.mp t).symm ▸ my

/-- Read middle digit. -/
def middle : z.V p.triple ⟶ₕ z.V p.w :=
  (Hom.fst _ _).comp ((p.wind p.width).symm.hom.comp
    ((Hom.snd _ _).comp (p.wind (by trop : z.Width p.double)).symm.hom))

lemma porch (x : (z.V p.double).El o) (h : (z.v _).val x ∈ₕ z.v p.w) :
    (z.v _).val ((p.wind p.width).symm x).fst = (z.v _).val x := by
  have e : (p.wind p.width).symm x = ((z.V _).view _ h).pair 0 := by
    apply (p.wind p.width).injective
    rw [HX.Obj.Iso.apply_symm_apply,← Zone.val_inj,wind_val]
    simp [raise]; rw [val_view_V]
  rw [e]; simp; rw [val_view_V]

lemma middle_spec (x : (z.V p.triple).El o) (h : (z.v _).val x ∈ₕ z.v p.double) :
    (z.v _).val x - p.raise ((z.v _).val (p.middle x)) ∈ₕ z.v p.w := by
  let g : z.Width p.double := by trop
  obtain ⟨q,rfl⟩ := (p.wind g).surjective x
  rw [wind_val] at h
  rw [wind_val,middle,Hom.comp_apply,Hom.comp_apply,Hom.comp_apply,HX.Obj.Iso.symm_apply_apply,
    Hom.fst_apply, Hom.snd_apply,porch, add_sub_cancel_right]
  · exact Zone.val_mem ..
  exact p.raise_restrict (Zone.val_mem ..)
    (by simpa using (z.v _).sub_mem h (p.v_le_double (Zone.val_mem _ q.fst)))

open Classical in
/-- Real action. -/
def project (A : z.realGrid) : (z.V p.w).End :=
  if h : p.Focused A then
    p.middle.comp ((z.v _).map _ _ (snap_image h))
  else 0

@[legal] lemma project_legal : Legal p.project := by unfold project; legal
variable {p} {A : z.realGrid}

lemma Reads.shot (r : p.Reads o) (h : p.Tender o A) (x : (z.V p.w).El o) :
    z.C.act (z.strut (p.snap A)) ((z.v _).val x) -
      p.raise ((z.v _).val (p.project A x)) ∈ₕ z.v p.w := by
  rw [project, dite_eq_left h.focused, Hom.comp_apply]
  have a := p.middle_spec ((z.v _).map _ _ (snap_image h.focused) x)
  rw [Zone.val_map] at a
  exact a (snap_over r h (Zone.val_mem ..))

/-- Inverse criterion. -/
lemma Reads.project_eq (r : p.Reads o) (h : p.Tender o A) {x y : (z.V p.w).El o}
    (g : z.C.act (z.strut (p.snap A)) ((z.v _).val x) -
      p.raise ((z.v _).val y) ∈ₕ z.v p.w) : p.project A x = y := by
  rw [← sub_eq_zero,← Zone.val_inj, Zone.val_zero]
  refine p.raise_zero p.width (Zone.val_mem ..) ?_
  rw [Zone.val_sub]
  simpa [raise] using (z.v _).sub_mem g (r.shot h x)

end Scope
end OAI.NumberTheory.RankCircuits.Square.Station
