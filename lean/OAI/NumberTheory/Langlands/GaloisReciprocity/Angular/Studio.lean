module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Sounds
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Finish
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Static studio: stack algebra and fees
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable {A B D : Alphabet}

lemma stack_add (x z : S.Flag A) (y w : S.Flag B) :
    stack (x + z) (y + w) = stack x y + stack z w :=
  S.screen.adjoin_add ..

lemma stack_thermal (h : C.Valid) (A B : Alphabet) (t : ℝ) :
    stack (C.thermal A t) (C.thermal B t) = C.thermal _ t :=
  (h.thermal_prod ..).symm

lemma stack_right (x : S.Flag A) (y w : S.Flag B) :
    stack x (y + w) = stack x y + S.run (.right _ _) w :=
  S.screen.adjoin_add_right ..

lemma stack_left (x z : S.Flag A) (y : S.Flag B) :
    stack (x + z) y = stack x y + S.run (.left _ _) z :=
  S.screen.adjoin_add_left ..

lemma zero_stack (A : Alphabet) (x : S.Flag B) : stack (0 : S.Flag A) x =
    S.run (.right _ _) x := by simp [stack]

lemma peel (h : C.Valid) {p : Port A D} {q : Port B D} (hp : p.Apart q)
    (x : S.Flag B) (t : ℝ) :
    C.tag p t + S.run q x + C.tag p (-t) = S.run q x := by
  let e := hp.pair
  have l : (Port.left A B).trans e = p := hp.left_pair
  have r : (Port.right A B).trans e = q := hp.right_pair
  rw [← l, ← r, C.tag_trans, C.tag_trans, Rack.run_trans,
    ← Rack.run_add, ← Rack.run_add]
  change S.run _ (stack (C.thermal A t) x + S.run (.left ..) (C.thermal A (-t))) = _
  rw [← stack_left, ← h.thermal_add, add_neg_cancel, h.thermal_zero, zero_stack]

lemma rename_sum (g : Equiv.Perm A) (x y : S.Flag A) :
    rename g (x+y) = rename g x + rename g y :=
  S.run_add ..

lemma rename_tag (g : Equiv.Perm B) (p : Port A B) (t : ℝ) :
    rename g (C.tag p t) = C.tag (p.trans (pull g)) t :=
  (C.tag_trans ..).symm

lemma rename_thermal (h : C.Valid) (g : Equiv.Perm A) (t : ℝ) :
    rename g (C.thermal A t) = C.thermal A t :=
  h.run_thermal_gate ⟨g.symm, trivial⟩ t

lemma dist_sum_left (x y z : S.Flag A) :
    dist (x + y) (x + z) ≤ dist y z :=
  (dist_sum_le ..).trans (by simp)

lemma dist_add_one (x y : S.Flag A) :
    dist (x + y) x ≤ dist y 0 := by simpa using dist_sum_left x y 0

section
variable {X U : Type} [Finite X] [Nonempty X] [Finite U] [Nonempty U]
  {t : ℝ} {x : S.Flag A} {φ : A → U → X} [Noise.Channels] (h : C.Valid)
include h

lemma Sounds.rename (hx : Sounds C t x φ) (g : Equiv.Perm A) :
    Sounds C t (rename g x) (fun a ↦ φ (g a)) :=
  hx.run h _

lemma Sounds.rightStack (hx : Sounds C t x φ) (B : Alphabet) (ht : 0 ≤ t) :
    Sounds C t (stack (C.thermal B t) x)
      (fun p u ↦ (p.1, φ p.2 u)) :=
  hx.join_tag h (Port.apart _ _) ht

lemma Sounds.stack_tag (hx : Sounds C t x φ) (p : Port D B) (ht : 0 ≤ t) :
    Sounds C t (stack (C.tag p t) x)
      (fun a u ↦ (p.get a.1, φ a.2 u)) :=
  (((sounds_thermal h _ ht).run h p).prod h hx).seed (.symm (.punitProd _))

lemma Sounds.leftStack (hx : Sounds C t x φ) (B : Alphabet) (ht : 0 ≤ t) :
    Sounds C t (stack x (C.thermal B t))
      (fun p u ↦ (p.2, φ p.1 u)) := by
  rw [stack, add_comm]
  exact hx.join_tag h (Port.apart _ _).symm ht
end

namespace Jig
variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r}
    (j : Jig F C w y)
include j

lemma little : exp (-(c.k : ℝ)*c.T) ≤ (exp c.L ^ 100)⁻¹ := by
  rw [neg_mul, exp_neg, ← exp_nat_mul]
  apply inv_anti₀ (exp_pos _)
  exact exp_le_exp.mpr (by tropical unfold [Tempo.M, Tempo.L] [j.big.start, c.cast_k, j.big.Tpos])

lemma grid_huge : bulk (y.frame p.n) ≤ (exp c.T)^2 := by
  change bulk (y.Y p.n) ≤ _
  tropical [j.big.stock,j.big.grid_cost p j.mesh.good]

lemma mask_huge : bulk p.mask ≤ exp c.T ^ 2 := by
  tropical [j.mask_bulk,p.width_T,p.width_one j.big.T_one,j.big.stock]

lemma cycle_huge : bulk p.cycles ≤ exp c.T ^ 2 :=
  p.bulk_circle.trans_le (p.width_T.trans (by tropical [j.big.stock]))

variable {X U : Type} [Finite X] [Nonempty X] [Finite U] [Nonempty U]
    {x z : S.Flag A} {φ ψ : A → U → X} [Noise.Channels]

lemma quick (hx : Sounds C p.u x φ) (hz : Sounds C p.u z ψ)
    {ε : ℝ} (hc : Close ε φ ψ) (hb : bulk X ≤ exp c.T ^ 3)
    (he : ε ≤ 2 * err c.L) :
    dist x z ≤ c.z (-100000000) := by
  obtain ⟨e,hc⟩ := hc
  apply (hx.close j.climate hz ⟨e,hc.mono he⟩ j.u_pos.le).trans
  change p.u * (2 * √(4 * √(2 * err c.L) + 2 * err c.L * bulk X)) ≤ _
  tropical unfold [err, Tempo.z] [j.big.speed,j.big.stock,j.up,j.u_pos,hb,bulk_nonneg X]

lemma fast (hx : Sounds C p.u x φ) (hz : Sounds C p.u z ψ)
    (hc : Close (err c.L) φ ψ) (hb : bulk X ≤ exp c.T ^ 3) :
    dist x z ≤ c.z (-100000000) :=
  j.quick hx hz hc hb (by tropical unfold [err] [exp_pos c.L])


omit [Noise.Channels] in
lemma pack_fee : c.z (-100000000) ≤ c.k / √c.T := by
  tropical unfold [Tempo.z] [j.big.stock,j.big.k_one]

lemma pack_dist (hx : Sounds C p.u x φ) (hz : Sounds C p.u z ψ)
    {ε : ℝ} (hc : Close ε φ ψ) (hb : bulk X ≤ exp c.T ^ 3)
    (he : ε ≤ err c.L + exp (-5*c.T)) :
    dist x z ≤ c.k / √c.T := by
  obtain ⟨e,hc⟩ := hc
  apply (hx.close j.climate hz ⟨e,hc.mono he⟩ j.u_pos.le).trans
  let E := err c.L + exp (-5*c.T)
  have hbound : E ≤ 2 * (exp c.T ^ 5)⁻¹ := by
    unfold E
    rw [show exp (-5*c.T) = (exp c.T ^ 5)⁻¹ by rw [neg_mul, exp_neg, ← exp_nat_mul]; norm_num]
    tropical unfold [err] [exp_le_exp.mpr j.big.L_top,j.big.stock]
  have hp : 0 < E := by unfold E err; positivity
  change p.u * (2 * √(4 * √E + E * bulk X)) ≤ _
  tropical [j.big.stock,j.up,j.u_pos,hb,bulk_nonneg X,hbound,hp,j.big.k_one]


lemma hum_bias {Z : Type} [Finite Z] [AddCommGroup Z] (n : Pos.Noise Z)
    (hc : bulk n.D ≤ c.M^32*c.T*p.J) :
    dist (hum C p.u n) (C.thermal _ p.u) ≤ c.M^20*p.error := by
  refine (dist_hum j.climate n j.u_pos.le).trans ?_
  change p.u * (2 * √(bulk n.D)) ≤ _
  tropical [j.big.cost_score p hc,j.error_pos,j.u_pos,bulk_nonneg n.D,j.big.start]

omit [Noise.Channels] in
lemma err_one : p.error ≤ 1 := by
  tropical [j.deep.error_le j.big,j.big.start,j.error_pos]

end Jig

section
variable {X Y U V : Type} {φ ψ : V → U → X} {ε : ℝ}

lemma Close.pre (h : Close ε φ ψ) (e : Y ≃ V) :
    Close ε (fun a ↦ φ (e a)) (fun a ↦ ψ (e a)) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,hg.equiv (e.prodCongr (.refl _))⟩

lemma Close.snd [Finite V] [Finite U] [Finite Y] (h : Close ε φ ψ) :
    Close ε (fun a : Y × V ↦ φ a.2) (fun a ↦ ψ a.2) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,hg.snd.equiv (.prodAssoc Y V U)⟩

end

section
variable {d N J : ℕ}

/-- Weight-mask rotation. -/
def dye (β : Fin d → (Tint N)ˣ) : W N d J ≃+ W N d J where
  toFun x l j := (β l : Tint N) * x l j
  invFun x l j := (↑((β l)⁻¹) : Tint N) * x l j
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ mul_add ..
  left_inv _ := by simp [← mul_assoc]
  right_inv _ := by simp [← mul_assoc]

lemma dye_paint (P : Packet N d) (x : W N d J) :
    dye P.β x = P.paint x := rfl
end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
