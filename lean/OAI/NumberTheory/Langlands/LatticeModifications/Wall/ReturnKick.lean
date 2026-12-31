module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rendezvous
public import OAI.NumberTheory.Langlands.LatticeModifications.Launch

/-!
# Extending changes over a whole arc
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F} {Q : Osc F}

namespace Shape.Matrices.Kick
variable {A B : Type} [NormedCommRing A] [NormedCommRing B]
  {x y : S.Matrices A} {d : S.Depths} {e : ℝ}

lemma map (h : x.Kick y d e) (f : A →+* B) (hf : ∀ z, ‖f z‖ ≤ ‖z‖) :
    (Matrices.map f x).Kick (Matrices.map f y) d e :=
  ⟨fun i j => (h.before i j).map f hf, fun i => (h.last i).map f hf⟩

lemma mul_right (h : x.Kick y d e) (z : S.Matrices A) :
    Kick (x*z) (y*z) d e :=
  ⟨fun i j => (h.before i j).mul_right _, fun i => (h.last i).mul_right _⟩

lemma lift (f : A →+* B) (g : B →+* A) (hg : ∀ z, ‖g z‖ ≤ ‖z‖)
    (sec : f.comp g = .id _) {z} (h : (Matrices.map f x).Kick z d e) :
    ∃ y, x.Kick y d e ∧ Matrices.map f y = z := by
  have k := ((h.mul_right (Matrices.map f x)⁻¹).map g hg).mul_right x
  rw [mul_inv_cancel,map_one,one_mul] at k
  exact ⟨_,k,by rw [map_mul, ← Matrices.map_comp,sec,Matrices.map_id,inv_mul_cancel_right]⟩

end Shape.Matrices.Kick


namespace Scene.Window
open MerTune

variable {c r : ℝ} {d : S.Depths} (w : Window C C' c d r)
  {u : C.MerTune Q} {v : C'.MerTune Q}
  {z : Q.Hom F.osc} {x : C.Strings} {y : C'.Strings}

include w

lemma extend_rendezvous (hu : u.Soft r) {q} (le : q ≤ r) {b : C'.MerTune F.osc}
    (h : (u.map z).Rendezvous b d q) :
    ∃ v : C'.MerTune Q, u.Rendezvous v d q ∧ v.map z = b := by
  have e : z.wb.comp Q.incl.wb = .id _ := by
    rw [← Osc.Hom.wb_comp,Osc.Hom.comp_incl,show F.osc.incl = .id F.osc from rfl,Osc.Hom.wb_id]
  obtain ⟨m,hm,em⟩ := Matrices.Kick.lift _ _ Q.incl.wb_bound e h.kick
  obtain ⟨v,hv,rfl⟩ := w.rendezvous hu le hm
  exact ⟨v,hv,((hv.touch.map z).symm.trans h.touch).rigid em⟩

lemma launch_rendezvous {a : C.MerTune F.osc}
    (ha : a.Soft r) (hx : a.Attests x) (hy : CrossNear d x y) :
    ∃ b, a.Rendezvous b d r ∧ b.Attests y := by
  obtain ⟨b,hb,k⟩ := w.launch ha hx hy
  exact ⟨b,⟨k.kick ha w.native (by linarith [w.le_p])
    (fun i j => by linarith [w.p_sq,w.p_nonneg,w.room6 i j]),
    k.touch (fun i j => by linarith [w.room6 i j,w.p_sq,w.le_p,w.p_nonneg])⟩,hb⟩


lemma chase (hu : u.Soft r) {q} (le : q ≤ r) (hz : (u.map z).Soft q)
    (hx : (u.map z).Attests x) (hy : CrossNear d x y) :
    ∃ v : C'.MerTune Q, u.Rendezvous v d q ∧ (v.map z).Attests y := by
  obtain ⟨b,hb,h⟩ := (w.mono hz.nonneg le).launch_rendezvous hz hx hy
  obtain ⟨v,hv,rfl⟩ := w.extend_rendezvous hu le hb
  exact ⟨v,hv,h⟩

end Scene.Window
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

