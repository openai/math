module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Unlock

/-!
# Empty prices and empty anchors
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Slide Filter Topology

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
  {K : Kite M ι L} {n : ℕ}
variable {G F : FlagChain L n} {C : ∀ i, G.Cell i} {J : ∀ i, F.Cell i}
variable {p q : Price n} {i : Fin n} {A B R η δ ε l : ℝ}
variable {x : M.Probe ι} {Y : M.Sq ι}

namespace Kite

variable [CutOK L]

omit [CutOK L] in
lemma noSteps (G : FlagChain L 0) (C : ∀ i, G.Cell i)
    (e : ∀ x, K.e (M.square x) Y = 0) :
    K.SessionOK G C Y A := by
  intro B _ R _ ε pε
  have h0 : (⊥ : L) = ⊤ := G.cut_zero.symm.trans G.cut_last
  have w (x p) : K.W G x p = 0 := by
    refine le_antisymm (G.pressure_le_real _ _ (fun u _ => ?_)) (G.pressure_nonneg ..)
    have : u = ⊥ := le_antisymm (by rw [h0]; exact le_top) bot_le
    simp [this,G.charge_bot]
  refine ⟨0,⟨0,by simp⟩, by simp [w,pε.le], ?_⟩
  intro α _ s t p q j l path x v r hx hi lo hv hr hf hl
  have : IsEmpty α := ⟨fun a => Fin.elim0 (j a)⟩
  exact Eventually.of_forall fun _ => by simpa [e] using pε.le

lemma charge_lip (G : FlagChain L n) (p q : Price n) (u : L) :
    |G.charge p u - G.charge q u| ≤ rk u * ‖p - q‖ := by
  rw [FlagChain.charge,FlagChain.charge, ← Finset.sum_sub_distrib, mul_comm,
    ← G.sum_rk_cut u, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (rk_nonneg _)]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (p-q) i) (rk_nonneg _)

lemma pressure_lip (G : FlagChain L n) (d : Degree L) (p q : Price n) :
    |G.pressure d p - G.pressure d q| ≤ rk (⊤ : L) * ‖p - q‖ := by
  suffices w : ∀ p q, G.pressure d p ≤ G.pressure d q + rk (⊤ : L) * ‖p - q‖ by
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (w p q), by
      rw [norm_sub_rev]; exact sub_le_iff_le_add'.mpr (w q p)⟩
  intro p q
  refine G.pressure_le_real _ _ (fun u hu => ?_)
  have b := (charge_lip G p q u).trans (mul_le_mul_of_nonneg_right (rk_mono le_top)
    (norm_nonneg _))
  linarith only [(abs_le.mp b).1,G.le_pressure_real d q hu]

omit [Fintype ι] in
private lemma slack (h : Click R p q i l) :
    let d := K.W G x q - K.W G x p
    0 ≤ d ∧ d ≤ l * G.mass i ∧ K.Cap G x p l (C i) d ∧
    K.Cap G x p l (C i) (l * rk (C i)) := by
  refine ⟨sub_nonneg.mpr (G.pressure_antitone _ (fun j => ?_)), ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [h.step]; split <;> linarith [h.pos]
  · unfold W; rw [sub_le_iff_le_add]
    refine G.pressure_le_real _ _ (fun u hu => ?_)
    have b := G.le_pressure_real (K.h x) p hu
    rw [h.charge G] at b
    have a := (bonus_bounds G (⊤ : G.Cell i) u).2
    rw [G.rk_top_cell] at a
    linarith only [b, mul_le_mul_of_nonneg_left a h.pos.le]

  · unfold W
    rw [h.charge G]
    have a := sub_nonneg.mp (bonus_cmp G u (le_top (a := C i))).1
    linarith only [G.le_pressure_real (K.h x) q hu,mul_le_mul_of_nonneg_left a h.pos.le]
  · exact add_le_add (G.le_pressure_real _ _ hu)
      (mul_le_mul_of_nonneg_left (bonus_bounds G _ _).2 h.pos.le)

variable [IsEmpty ι] (s : K.Laws) (hg : K.regular G) (hy : M.PD Y)
  (hc : ∀ i, K.reg (C i).val)
include s hg hy hc

private lemma zero_tick (h : Click R p q i l) (pB : 0 ≤ B) (r) :
    K.penalty G B C x p q i l ≤
      r * (K.W G x q - K.W G x p) + l * K.call G Y B C i r := by
  have f (u : G.Cell i) (hu : K.reg u.val) := s.call_witness hg hy pB C r u hu
  have e (u : G.Cell i) : K.cell G Y i u = 0 := by
    rw [Subsingleton.elim Y 0]; simp [cell,d]
  have t := f ⊤ (hg _)
  have b := f ⊥ (hg _)
  have m := f _ (hc i)
  rw [e,zero_add,top_inf_eq,G.rk_top_cell] at t
  rw [e,zero_add,bot_inf_eq,rk_bot,mul_zero,mul_zero,sub_zero] at b
  rw [e,zero_add,inf_idem] at m
  obtain ⟨d0,d1,dx,dc⟩ := slack (K := K) (x := x) (C := C) h
  have a := dx.penalty s hg h pB
  have c := dc.penalty s hg h pB

  rcases le_total r 0 with hr|hr
  · linarith only [mul_le_mul_of_nonneg_left t h.pos.le,mul_le_mul_of_nonpos_left d1 hr,c]
  rcases le_total B r with br|br
  · linarith only [a,mul_nonneg h.pos.le b,mul_le_mul_of_nonneg_right br d0]
  rcases le_total (K.W G x q - K.W G x p) (l*rk (C i)) with le|le
  · linarith only [a,mul_le_mul_of_nonneg_left m h.pos.le,mul_le_mul_of_nonneg_left le
      (sub_nonneg.mpr br)]
  · linarith only [c,mul_le_mul_of_nonneg_left m h.pos.le,mul_le_mul_of_nonneg_left le hr]

lemma idle : K.SessionOK G C Y A := by
  intro B pB R _ ε pε
  refine ⟨fun _ => K.W G, ⟨rk (⊤ : L), Eventually.of_forall ?_⟩, ?_, ?_⟩
  · intro _ x y p q _ _ _ _
    rw [Subsingleton.elim x y,sub_self,norm_zero,zero_add]
    exact pressure_lip ..
  · exact Eventually.of_forall fun _ _ _ _ _ => by simpa using pε.le
  intro α _ z t p q j l path x v r hx hi lo hv hr hf hl
  have ec : K.e (M.square x) Y = 0 := by
    have a := s.e_add (M.square x) Y Y
    rw [Subsingleton.elim (Y+Y) Y] at a; linarith

  refine Eventually.of_forall fun h => ?_
  have y (i) : K.total G Y i = 0 := by rw [Subsingleton.elim Y 0]; simp [total,cell,d]
  have vx (a) : x + h • v a = x := Subsingleton.elim ..
  have eq (a) (p : Price n) : shift p (h * rent Y (v a)) = p := by
    rw [rent, Subsingleton.elim (M.square _) 0]
    ext; simp [shift]
  simp only [ec,y,vx,eq,mul_zero,sub_self,zero_div,Finset.sum_const_zero,add_zero]
  exact add_nonneg pε.le (Finset.sum_nonneg fun a _ => sub_nonneg.mpr
    (zero_tick s hg hy hc ⟨path.pos a,path.before a,path.after a,path.step a⟩ pB _))

end Kite
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
