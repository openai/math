module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Letter
public import OAI.NumberTheory.RankCircuits.Place.Inertia

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} {X Y Z : Cabin P}

variable [IsGalois ℚ K]

lemma frob_power (v : FinEmb K p) (k : ℕ) :
    ∀ x, ‖v x‖ ≤ 1 → ‖v ((frobeniusAt v ^ k) x) - v x ^ p.val ^ k‖ < 1 := by
  rw [← padAV_smul_pow _ _ _ (pow_ne_zero _ p.property.ne_zero)]
  intro x; rw [← Ideal.Quotient.eq,map_pow]; exact pad_frob_iter _ _ _

lemma collide_val {α : Type} {a b : Gal(K/ℚ) → α} {k : ℕ} {i j : Node K J}
    (h : j.1.val = i.1.val + k)
    (cb : ∀ g σ, IsInertia v g → b (g*σ) = b σ)
    (e : ∀ σ, a σ = b (frobeniusAt v ^ k * σ))
    (c : 0 < P.c i j) : a i.2 = b j.2 := by
  have m : IsInertia v (frobeniusAt v ^ k * i.2 * j.2⁻¹) := by
    intro x hx
    let y := j.2.symm x
    have t : j.2 y = x := by simp [y]
    have l : ‖v (i.2 y)‖ ≤ 1 := by rwa [← P.c_norm c, t]
    have r := P.c_residue c k h y l
    rw [t,norm_sub_rev] at r
    change ‖v ((frobeniusAt v ^ k) (i.2 y)) - v x‖ < 1

    rw [← sub_add_sub_cancel _ (v (i.2 y) ^ p.val ^ k)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (frob_power v k _ l) r)
  rw [e, ← cb _ j.2 m, inv_mul_cancel_right]

variable [PrismAPI]
variable {ι : Type} [Fintype ι]

lemma common {a b : Gal(K/ℚ) → Matrix ι ι K} {k : ℕ}
    (h : X.m = 0 ∧ Y.m = 0 ∨ X.j ≠ Y.j ∧ Y.j.val = X.j.val + k)
    (ia : ∀ (σ : Gal(K/ℚ)) i j, ‖v (σ (a σ i j))‖ ≤ 1)
    (ib : ∀ (σ : Gal(K/ℚ)) i j, ‖v (σ (b σ i j))‖ ≤ 1)
    (ca : ∀ g σ, IsInertia v g → a (g*σ) = a σ)
    (cb : ∀ g σ, IsInertia v g → b (g*σ) = b σ)
    (e : ∀ σ, a σ = b (frobeniusAt v ^ k * σ)) :
    ∃ r, X.Letter r a ∧ Y.Letter r b ∧ lanes ι P.O ≤ (lanes ι P.O).comap r := by
  have point (i j : ι) :
      ∃ t : P.T, P.Represents X.j X.m (P.ι t) (fun σ => a σ i j) ∧
        P.Represents Y.j Y.m (P.ι t) (fun σ => b σ i j) := by
    rcases h with ⟨x,y⟩|⟨ne,w⟩
    · rw [x,y]
      refine ⟨0,fun σ => ?_,fun σ => ?_⟩ <;> rw [B,pow_zero,atX_one,atX_one]
    let g : Gal(K/ℚ) ⊕ Gal(K/ℚ) → Node K J :=
      Sum.elim (fun σ => (X.j,σ)) (fun σ => (Y.j,σ))
    have inj : Function.Injective g := by
      rintro (σ|σ) (τ|τ) <;> simp [g,ne,Ne.symm ne]
    have co (u v) (c : 0 < P.c (g u) (g v)) : Sum.elim a b u = Sum.elim a b v := by
      rcases u with σ|σ <;> rcases v with τ|τ
      · exact collide_val (k := 0) (a := a) (by simp [g]) ca (by simp) c
      · exact collide_val (k := k) (by simpa [g]) cb e c
      · rw [P.c_symm] at c; exact (collide_val (k := k) (by simpa [g]) cb e c).symm
      · exact collide_val (k := 0) (a := b) (by simp [g]) cb (by simp) c
    obtain ⟨t,q⟩ := P.interpolate (s := Finset.univ) (y := fun u => Sum.elim a b u i j)
      inj.injOn (by rintro (σ|σ) _; exact ia ..; exact ib ..)
      (fun u _ v _ c => by rw [co u v c])
      (Sum.elim (fun _ => X.m) (fun _ => Y.m))
    exact ⟨t,fun σ => q (.inl σ) (by simp),fun σ => q (.inr σ) (by simp)⟩
  choose t x y using point
  let A := Matrix.of (fun i j => P.ι (t i j))
  exact ⟨penNib A,⟨A,rfl,x⟩,⟨A,rfl,y⟩,(penNib_le ..).mpr (fun _ _ => scale_ι _ _)⟩
end Cabin
end OAI.NumberTheory.RankCircuits.Square
