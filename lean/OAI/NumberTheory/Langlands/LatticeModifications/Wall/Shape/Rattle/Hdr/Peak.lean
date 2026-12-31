module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr.Second

/-!
# Canonical joint edition
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Ordnance Lab

namespace Shape.Rattle.Hdr

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
    {σ τ ρ : Type}


def forkArm (j : σ → τ) : (τ → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun w := w ∘ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def firstArm {K : Type} [Field K] :
    (σ → K) →ₗ[K] (σ ⊕ τ → K) where
  toFun w := Sum.elim w 0
  map_add' _ _ := funext (by rintro (_|_) <;> simp)
  map_smul' _ _ := funext (by rintro (_|_) <;> simp)

def secondArm {K : Type} [Field K] :
    (τ → K) →ₗ[K] (σ ⊕ τ → K) where
  toFun w := Sum.elim 0 w
  map_add' _ _ := funext (by rintro (_|_) <;> simp)
  map_smul' _ _ := funext (by rintro (_|_) <;> simp)

lemma rx_firstArm [Finite σ] :
    rx (firstArm (σ := σ) (τ := τ)) = firstArm :=
  Euler.linearMap_ext fun _ => by
    rw [← qr_axis,rx_qr]
    funext i
    cases i with
    | inl => rfl
    | inr => exact Rat.cast_zero

lemma rx_secondArm [Finite τ] :
    rx (secondArm (σ := σ) (τ := τ)) = secondArm :=
  Euler.linearMap_ext fun _ => by
    rw [← qr_axis,rx_qr]
    funext i
    cases i with
    | inl => exact Rat.cast_zero
    | inr => rfl

variable (h : r.Hdr A) (dA : Dial S σ) (dB : Dial r.dst τ)

def farWidth : (τ → ℝ) →ₗ[ℝ] (S.Panel → ℝ) :=
  (forkArm r.perm).comp dB.width

open Classical in
def peak : A.Edition (σ ⊕ τ) where
  ok := h.On
  price X :=
    if hx : h.On X then
      ((A.chamber dA).price X).comp (forkArm Sum.inl) +
        ((h.right X hx).comp (farWidth dB)).comp (forkArm Sum.inr)
    else 0

lemma peak_price {O} (X : A.Cell O) (hx : h.On X) (w) :
    (h.peak dA dB).price X w =
      (A.chamber dA).price X (w ∘ Sum.inl) + h.right X hx (farWidth dB (w ∘ Sum.inr)) := by
  dsimp only [peak]
  rw [dite_eq_left hx]
  rfl

lemma peak_left [Finite σ] : (A.chamber dA).Into (h.peak dA dB) firstArm where
  nonneg hw := by
    rw [rx_firstArm]
    rintro (i|i)
    · exact hw i
    · exact le_rfl
  lit _ n := by
    rw [rx_firstArm]
    exact fun e => n (funext fun i => congrFun e (Sum.inl i))
  eq {_ X} _ hx w := by
    rw [rx_firstArm,peak_price _ _ _ X hx,
      show firstArm (τ := τ) w ∘ Sum.inr = 0 from rfl,
      map_zero,map_zero,add_zero]
    rfl

lemma peak_right [Finite τ] : h.SecondInto (h.peak dA dB) dB secondArm where
  nonneg hw := by
    rw [rx_secondArm]
    rintro (i|i)
    · exact le_rfl
    · exact hw i
  lit _ n := by
    rw [rx_secondArm]
    exact fun e => n (funext fun i => congrFun e (Sum.inr i))
  eq X hx w := by
    rw [rx_secondArm,peak_price _ _ _ X hx,
      show secondArm (σ := σ) w ∘ Sum.inl = 0 from rfl,map_zero,zero_add]
    rfl

variable {h dA dB}

lemma meets_peak [Finite σ] [Finite τ]
    (v : h.Valid) (b : A.Body) (p : dA.Valid) (q : dB.Valid) :
    h.Meets dA dB (h.peak dA dB) firstArm secondArm where
  left := peak_left ..
  right := peak_right ..
  sends := fun _ x => x
  on := id
  valid :=
    { nonempty := p.nonempty.map Sum.inl
      up := fun hx => Ordnance.Heat.On.next hx
      pull := by
        intro _ _ X Y f hx w
        change h.On X at hx
        rw [peak_price _ _ _ _ hx, peak_price _ _ _ _ (hx.next f)]
        exact (map_add (EPicR.pull f.transplant.map) _ _).trans (congrArg₂ (· + ·)
          ((chamber_valid b p).pull f trivial _) (v.right_trans b hx f _).symm)
      mounts := fun hx => (h.peak_left dA dB).mounts trivial hx
        ((chamber_valid b p).mounts trivial)
      weak := by
        intro _ X hx w hw
        rw [peak_price _ _ _ _ hx]
        refine X.farm.special.gd.weak.add_mem
          ((chamber_valid b p).weak trivial _ (fun i => hw (.inl i))) ?_
        by_cases z : w ∘ Sum.inr = 0
        · rw [z,map_zero,map_zero]
          exact X.farm.special.gd.weak.zero_mem
        apply v.weak
        rw [show farWidth dB (w ∘ Sum.inr) ∘ r.perm.symm = dB.width (w ∘ Sum.inr) from
          funext fun j => congrArg _ (r.perm.apply_symm_apply j)]
        exact (q.valide (fun i => hw (.inr i)) z).partialWidth }

end Shape.Rattle.Hdr
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
