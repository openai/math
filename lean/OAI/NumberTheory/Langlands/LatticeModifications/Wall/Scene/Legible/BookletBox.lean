module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WideDisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Booklet

/-! Booklets on native boxes by Teich slices. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands.Berk Shape Sampling

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

theorem Legible.booklet_box (button : ButtonAPI)
    {V : C.Strings → ℝ} (hV : C.Legible V)
    (x : C.Strings) {d : S.Depths} (hd : d.Native)
    (dv : ∀ i, VG F.K (d.rung i)) :
    C.Booklet (C.box x d) V := by
  choose f hf using fun i => Tags.Framed.string_surjective (x i)
  have : Framed.strings (C := C) f = x := funext hf
  subst x
  choose τ hτ using dv
  obtain ⟨a,z,ha,ha',hz,im⟩ := F.wide_disk τ
    (fun i => norm_pos_iff.mp (by rw [hτ]; exact Real.exp_pos _))
    (fun _ => 1)
    (fun i => by rw [hτ, Real.exp_lt_one_iff,neg_lt_zero]; exact (hd _).pos _) (fun _ => le_rfl)
  simp_rw [hτ] at im
  obtain ⟨y,hy⟩ := (FlatArc.const f).button z hz
  simp only [FlatArc.eval_const] at hy
  obtain ⟨g,hg,e⟩ := hV y
  refine ⟨_,inferInstance,y,a,ha,ha',?_,?_,g,hg.continuousOn,fun _ _ => e _⟩
  · intro p hp
    rw [FlatArc.strings,hy]
    exact Framed.button_near f hd (im.subset ⟨p,hp,rfl⟩)
  · intro b hb t
    obtain ⟨w,hw,hb'⟩ := button.dense f hd hb t
    obtain ⟨p,hp,rfl⟩ := im.symm.subset hw
    exact ⟨p,hp,by rw [FlatArc.strings,hy]; exact hb'.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
