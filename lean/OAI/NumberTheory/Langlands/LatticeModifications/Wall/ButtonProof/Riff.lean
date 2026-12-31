module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.Harmonic

/-! # A fresh button in the second argument adds a triangular signal -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {F : FieldOver R.toGround}
variable {S : Shape R} {C : Scene S F}
local notation "D" => F.osc.Frame
local notation "A" => F.osc.W
local notation "O" => F.osc.ball
local notation "kL" => Laurent R.p (resField F.K)
local notation "ι" => algebraMap A D
local notation "ρ" => Frame.red R.p F.K
open Shape Gauge
open Scene Tune Sampling
local notation "res" => unitBall.residue F.K
variable {I : Type} {b : Prism F} {c : C.Framed}

def Flutter.center (b : Prism F) (c : C.Framed) : Flutter b c I where
  x _ := c
  u _ := 0
  data _ := by rw [smul_zero,shear_zero,mul_one]
  near _ := .refl _
  glint _ := shimmer_const _ _

lemma prism_button (b : Prism F) (z : S.Rung → O) :
    Depths.Button (.const b.a) (b.α • z) := by
  intro i
  change ‖b.α * z i‖ ≤ Real.exp (-b.a)
  rw [norm_mul,b.norm]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (z i).property

def Flutter.dial (X : Flutter b c I) (e : S.Rung → I) : Flutter b c I where
  x z := (X.x z).button (b.α • (z ∘ e))
  u z := X.u z + WittVector.teichmuller R.p ∘ z ∘ e
  near z := (X.near z).trans
    ((ofFramed _).button_near (.const b.pos) (prism_button _ _))
  data z := by
    rw [smul_add, shear_add, ← mul_assoc, ← X.data]
    have h := (ofFramed (X.x z)).button_data (.const b.pos) (prism_button b (z ∘ e))
    refine h.trans ?_
    rw [rise]
    congr 2
    funext i; exact map_mul _ _ _
  glint r := by
    simp only [Pi.add_apply,map_add]
    exact (shimmer ..).add_mem (X.glint r) (shimmer_teich _ _)

def hue (X : Flutter b c I) (z : I → O) (r : S.Rung) : kL := ρ (ι (X.u z r))

lemma hue_dial (X : Flutter b c I) (e : S.Rung → I) z r :
    hue (X.dial e) z r = hue X z r + Laurent.teich R.p (res (z (e r))) := by
  simp only [hue,Flutter.dial,Pi.add_apply,map_add,Function.comp_apply]
  congr 1
  change ρ (Frame.of (Laurent.teich _ _)) = _
  rw [Frame.red_of,Laurent.map_teich]

structure Pitch (w : I → ℕ) (i : I) (m : Note F I) : Prop where
  at_rank : m.rank = w i
  poly : ∃ n : ℕ, ∃ p : MvPolynomial (I ⊕ I) O, ∀ z, p.eval z = m.f z ^ (R.p ^ n)
  echo (x y y' : I → O) (sync : ∀ j, w j < w i → res (y j) = res (y' j)) :
    res (m.f (Sum.elim x y)) - res (m.f (Sum.elim x y')) = res (y i) - res (y' i)

lemma pitch_hear [Finite I] {w} (N : I → Note F I) (h : ∀ i, Pitch w i (N i)) :
    ∃ s : Sieve I F.K, s.Monic ∧
      ∀ i t x y, ‖(N i).f (Sum.elim x y)‖ ≤ Real.exp (-t) ↔
        ‖s.run x y i‖ ≤ Real.exp (-(s.Q * t)) := by
  apply hear N
  intro i
  exact ⟨(h i).poly, fun x y y' k => (h i).echo x y y'
    (fun j hj => k j (by rwa [(h j).at_rank,(h i).at_rank]))⟩

def Quiet (X : Flutter b c (I ⊕ I)) (w : I → ℕ) (n : ℕ) : Prop :=
  ∀ x y y', (∀ j, w j < n → res (y j) = res (y' j)) →
    ∀ r, hue X (Sum.elim x y) r = hue X (Sum.elim x y') r

lemma Quiet.center {w : I → ℕ} {n} : Quiet (.center b c) w n :=
  fun _ _ _ _ _ => rfl

lemma Quiet.left {X : Flutter b c (I ⊕ I)} {w n} (q : Quiet X w n)
    (e : S.Rung → I) : Quiet (X.dial (Sum.inl ∘ e)) w n := by
  intro x y y' k r
  rw [hue_dial,hue_dial,q x y y' k]
  rfl

lemma Quiet.right {X : Flutter b c (I ⊕ I)} {w n} (q : Quiet X w n)
    (e : S.Rung → I) (h : ∀ r, w (e r) < n) : Quiet (X.dial (Sum.inr ∘ e)) w n := by
  intro x y y' k r
  rw [hue_dial,hue_dial,q x y y' k]
  simp only [Function.comp_apply,Sum.elim_inr,k _ (h r)]

lemma riff (X Y : Flutter b c (I ⊕ I)) (w : I → ℕ) (n : ℕ)
    (qx : Quiet X w n) (qy : Quiet Y w n)
    (e : S.Rung → I) (he : ∀ r, w (e r) = n + beat r)
    (d : ℝ) :
    ∃ m : S.Rung → Note F I, (∀ r, Pitch w (e r) (m r)) ∧
      ∀ t ∈ Set.Icc b.a d, ∀ z,
        C.Near (.const t) (X.x z).strings ((Y.dial (Sum.inr ∘ e)).x z).strings ↔
          ∀ r, ‖(m r).f z‖ ≤ Real.exp (-(t-b.a)) := by
  let Z := Y.dial (Sum.inr ∘ e)
  obtain ⟨f,hf,hit⟩ := pulse X Z d
  refine ⟨fun r => ⟨w (e r),f r⟩,fun r => ⟨rfl,(hf r).poly,?_⟩,hit⟩
  intro x y y' k
  have k' := fun j (hj : w j < n) => k j (hj.trans_le (he r ▸ Nat.le_add_right n (beat r)))
  have diff (j) : flash X Z (Sum.elim x y) j - flash X Z (Sum.elim x y') j =
      Laurent.teich R.p (res (y (e j))) - Laurent.teich R.p (res (y' (e j))) := by
    change hue (Y.dial _) _ _ - hue X _ _ - (hue (Y.dial _) _ _ - hue X _ _) = _
    rw [hue_dial,hue_dial,qx x y y' k',qy x y y' k',
      sub_sub_sub_cancel_right, add_sub_add_left_eq_sub]
    rfl
  refine ((hf r).res_shift _ _ ?_).trans ?_
  · intro j hj
    rw [← sub_eq_zero,diff,k (e j) (by rw [he,he]; omega),sub_self]
  rw [diff,(Laurent.teich_fil _).digit_sub (Laurent.teich_fil _)]
  simp

lemma tuneSingle (e : S.Rung ≃ I) (X : Flutter b c (I ⊕ I))
    (q : Quiet X (beat ∘ e.symm) 0) (d : ℝ) :
    ∃ s : Sieve I F.K, s.Monic ∧
      ∀ t ∈ Set.Icc b.a d, ∀ x y,
        C.Near (.const t) (X.x (Sum.elim x y)).strings
            (c.button ((b.α • y) ∘ e)).strings ↔
          ∀ i, ‖s.run x y i‖ ≤ Real.exp (-(s.Q * (t-b.a))) := by
  have : Finite I := Finite.of_equiv _ e
  obtain ⟨m,hm,hit⟩ := riff X (.center b c) _ _ q .center e (by simp) d
  obtain ⟨s,hs,h⟩ := pitch_hear (w := beat ∘ e.symm) (m ∘ e.symm)
    (fun i => by simpa using hm (e.symm i))
  refine ⟨s, hs, fun t ht x y => (hit t ht (Sum.elim x y)).trans ?_⟩
  simp_rw [← h]
  exact e.symm.forall_congr_right.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
