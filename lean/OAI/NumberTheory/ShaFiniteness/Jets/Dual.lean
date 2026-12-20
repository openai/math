module
public import OAI.NumberTheory.ShaFiniteness.Jets.Peel
public import OAI.NumberTheory.ShaFiniteness.Jets.Packet

/-!
## Dual kernels for interpolation

We estimate the value of a column at a target point by multiplying by a
function with known divisor and with a simple pole at that point. The product
has only two possible poles, and its principal part away from the target
is known by interpolation. This lets us apply the peeling estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Packet

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Divisor Filter

variable {E : Geo} {w : World} {d j : ℕ} [NeZero d]
  {H : Packet E d j} {P Q : Pt} {M : ℝ}

def residueDiv (H : Packet E d j) (P : Pt) : Divisor := H.diff + atom (P+H.α) - atom P

structure Dual (H : Packet E d j) (w : World) (P) where
  g : FF E
  div : g.HasDiv (H.residueDiv P)
  c : ℝ
  pos : 0 < c
  formula : ∀ᶠ X in cofinite, g.Jump X 0 ∧
    w.v (g.eval X) = c * (E.delta w (H.b + d • X) / E.delta w (d • X)) ^ j *
      (E.delta w (X-P-H.α) / E.delta w (X-P))

lemma dual_exists (H : Packet E d j) (w : World) (P) : Nonempty (H.Dual w P) := by
  have h : degree (H.residueDiv P) = 0 := by simp [residueDiv, diff_degree]
  obtain ⟨g,hg⟩ := principal_exists E h (by simp [residueDiv, diff_abel])
  obtain ⟨c,hc,eg⟩ := hg.green_eq w
  obtain ⟨a,ha,ea⟩ := green_fiber d E w (-H.b)
  obtain ⟨b,hb,eb⟩ := green_fiber d E w 0
  refine ⟨g,hg,c * (a/b)^j,by positivity,?_⟩
  have avoid (R : Pt) : ∀ᶠ X in cofinite, X ≠ R := le_cofinite_iff_eventually_ne.mp le_rfl _
  filter_upwards [generic_zero (H.residueDiv P), avoid P, avoid (P + H.α),
    (tendsto_mul d).eventually (avoid (-H.b)), (tendsto_mul d).eventually (avoid 0)]
    with X hx hxP hxα hxb hx0
  refine ⟨(hg X).congr hx, ?_⟩
  rw [eg X hx, residueDiv, diff, poles, green_sub, green_add, green_sub,
    green_atom _ _ hxP, green_atom _ _ hxα, green_nsmul, green_nsmul,
    ea _ hxb, eb _ hx0, ← sub_sub, sub_neg_eq_add, add_comm _ H.b, sub_zero]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow, mul_pow]
  ring

namespace Dual

variable (L : H.Dual w P)

lemma at_target (hn : d • P ≠ 0) (hp : H.Clear P) :
    L.g.Jump P (-1) := by
  have ne : P ≠ P + H.α := by simpa using (show H.α ≠ 0 from H.nonzero)
  apply (L.div P).congr
  simp [residueDiv, H.diff_outside hn, poles_apply, ne, (show _ ≠ _ from hp)]

lemma off (hne : Q ≠ P) : L.g.Van Q (H.diff Q) := by
  apply (L.div Q).van.mono
  simpa [residueDiv, hne] using (atom_nonneg (P+H.α) Q : 0 ≤ atom (P+H.α) Q)

lemma zero (hne : P ≠ 0) : L.g.Van 0 (-j) := by
  rw [← H.diff_grid 0]
  exact L.off hne.symm

lemma reg (hne : Q ≠ P) (hn : d • Q ≠ 0) : L.g.Reg Q :=
  (L.off hne).reg (by rw [H.diff_outside hn, poles_apply]; split <;> omega)

lemma inv (hQ : H.Clear Q) (hne : Q ≠ P + H.α) : L.g⁻¹.Reg Q := by
  apply (L.div Q).inv.van.reg
  rw [neg_nonneg, residueDiv, Finsupp.sub_apply, Finsupp.add_apply, atom_ne hne,
    add_zero, sub_nonpos]
  apply le_trans _ (atom_nonneg P Q)
  rcases eq_or_ne (d • Q) 0 with hn|hn
  · let t : Grid d := ⟨Q, hn⟩
    change H.diff t.val ≤ 0
    rw [diff_grid]; omega
  rw [H.diff_outside hn, poles_apply, ite_eq_right hQ]
  exact le_rfl

lemma cancel (n : Fin j) (Q) (hq : Q ≠ 0) (hne : Q ≠ P) :
    (H.column (0,n) * L.g).Reg Q := by
  have hv : (H.column (0,n)).Van Q (-H.diff Q) := by
    rcases eq_or_ne (d • Q) 0 with hn|hn
    · let t : Grid d := ⟨Q, hn⟩
      have ht : t ≠ 0 := fun he => hq (congrArg Subtype.val he)
      change (H.column (0,n)).Van t.val (-H.diff t.val)
      rw [diff_grid, neg_neg]
      exact H.column_vanish ht
    rw [H.diff_outside hn]
    exact H.column_fits _ _
  exact (hv.mul (L.off hne)).reg (by omega)

lemma estimate {D : Disk E w} (hd : D.Tiny) (h0 : D.center = 0)
    (hn : d • P ≠ 0) (hp : H.Clear P) {B : ℝ}
    (hb : D.Holds (L.g / pole E j) B) (n : Fin j) :
    w.v ((H.column (0,n)).eval P) * w.v (coeff L.g P) ≤
      B * (E.slack w ^ 40 / D.r) ^ j := by
  have hu : D.Holds (u E) 1 := by
    have := hd.param
    rw [h0, param_zero] at this
    exact this.mono (by mist only [D.pos, hd] unfold [Disk.Tiny])
  have hp0 : P ≠ 0 := by rintro rfl; simp at hn
  have hf := H.regular hp (H.column_fits (0,n))
  have hv := (L.at_target hn hp).van
  rw [← map_mul, coeff, ← eval_mul hf (show (L.g * param E P).Reg P from
    hv.mul (jump_param E P).van), ← mul_assoc]
  have k := (hu.pow n.val).mul hb
  rw [one_pow, one_mul] at k
  apply peel hd h0 hp0 H.j_pos (hf.mul_right hv) (L.cancel n) k
  rw [mul_assoc, div_mul_cancel₀ _ (jump_pole E j).ne, ← sub_mul]
  exact ((H.column_center n).mul (L.zero hp0)).reg (by omega)

end Dual

end OAI.NumberTheory.ShaFiniteness.Jets.Packet
