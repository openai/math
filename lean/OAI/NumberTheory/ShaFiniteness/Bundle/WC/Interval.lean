module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Exact

/-! Maps on intervals. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


variable (D N : A.obj.Cut) (dn : D ≤ N) (hd : A.Good D) (hn : A.Good N)

theorem red_interval (v) (X : (D.interval N).Cut) :
    (A.interval D N dn hd hn).red v X =
      (A.red v D).intervalSub (A.red v N) (A.red_mono v dn)
        (A.red v (D.pre N X))
        (A.red_mono v (D.le_pre N dn X)) (A.red_mono v (D.pre_le N X)) := by
  let Z := D.proj.comap ((D.proj.map N).incl.map X)
  have hz : Z = D.pre N X := D.comap_map_interval dn X
  change (A.red v D).intervalSub (A.red v N) (A.red_mono v dn)
    (A.red v Z) (A.red_mono v (by rw [hz]; exact D.le_pre N dn X))
      (A.red_mono v (by rw [hz]; exact D.pre_le N X)) = _
  simp only [hz]

theorem integral_cls :
    (A.sub N hn).Integral (A.interval D N dn hd hn) (D.cls N) :=
  (A.integral_proj D hd).subMapWith N _ hn (A.span_good D N dn hd hn) le_rfl


theorem spec_cls (v) :
    (A.sub N hn).Spec (A.interval D N dn hd hn) (D.cls N) v
      ((A.red v D).cls (A.red v N) (A.red_mono v dn)) :=
  ⟨(A.spec_proj D hd v).sync.subMapWith N _ hn (A.span_good D N dn hd hn) le_rfl _,
    fun _ hx => Tower.Sub.mem_quotLat _ |>.mpr ⟨_,hx,rfl⟩⟩

variable {A B}
variable (E M : B.obj.Cut) (em : E ≤ M) (he : B.Good E) (hm : B.Good M)
variable {v} {f : A.obj ⟶ₒ B.obj} {g : A.loc v ⟶ₜ B.loc v}
  (ld : f.map D ≤ E) (ln : f.map N ≤ M)

theorem Fee.intervalMap {k} (h : A.Fee B f k) :
    (A.interval D N dn hd hn).Fee (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) k := by
  unfold Obj.Hom.intervalMap Bundle.interval
  exact (h.quotMap D E hd he ld).subMapWith _ _ _ _ _


theorem Integral.intervalMap (h : A.Integral B f) :
    (A.interval D N dn hd hn).Integral (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) :=
  Fee.intervalMap D N dn hd hn E M em he hm ld ln h

theorem Sync.intervalMap (h : A.Sync B f v g) :
    (A.interval D N dn hd hn).Sync (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) v
      (g.intervalMap _ _ (A.red_mono v dn) _ _ (B.red_mono v em)
        (h.carries ld) (h.carries ln)) := by
  unfold Obj.Hom.intervalMap Tower.Hom.intervalMap Bundle.interval
  exact (h.quotMap D E hd he ld).subMapWith _ _ _ _ _ _

theorem Spec.intervalMap (h : A.Spec B f v g) :
    (A.interval D N dn hd hn).Spec (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) v
      (g.intervalMap _ _ (A.red_mono v dn) _ _ (B.red_mono v em)
        (h.carries ld) (h.carries ln)) :=
  ⟨h.sync.intervalMap D N dn hd hn E M em he hm ld ln,
   h.sends.intervalMap _ _ _ _⟩

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
