module
public import OAI.NumberTheory.RankCircuits.Rectangle.Compass.Outer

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
variable {P} (X : Cabin P)

variable {ι α : Type} [Fintype ι]

open Classical SignalLab

variable (f : α → Gal(K/ℚ) → K) (l : ι → α) (k : ι → ℤ)

variable {f l k}
variable {A B : Matrix ι ι ℤ} {h : ℕ}
variable (uh : UniversalOrder A B l k h)

include uh

lemma order_here (r : P.F) (ξ : α → P.Fˣ)
    (d : ∀ a, r ∣ (ξ a : P.F) - 1) (i j : ι) :
    r^h ∣ (A.map (Int.castRingHom P.F) *
        Matrix.diagonal (fun s => ((ξ (l s)^k s : P.Fˣ) : P.F)) *
        B.map (Int.castRingHom P.F)) i j := by
  have u := uh P.F (Ideal.span {r}) ξ (fun a => Ideal.mem_span_singleton.mpr (d a)) i j
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at u
  rwa [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)] at u

variable [PrismAPI] (t : ∀ a, TensorUnit p (f a))
include t

lemma boost (W : Matrix ι ι P.F)
    (w : ∀ i j, P.Represents X.j X.m (W i j) (fun σ => whirl f l k σ i j)) (i j : ι) :
    P.ι (P.X X.j ^ min h X.m) ∣
      (A.map (Int.castRingHom P.F) *
        (X.outer f l k * (W * B.map (Int.castRingHom P.F)))) i j := by
  rw [← P.atX_zero, ← map_zero (P.atX _)]
  apply P.combine_B; intro σ; rw [map_zero]

  have e : (P.atX (P.B X.j (min h X.m) σ)).mapMatrix W =
      (P.atX (P.B X.j (min h X.m) σ)).mapMatrix (P.float (whirl f l k σ)) := by
    ext a b
    exact P.atX_mono (pow_dvd_pow _ (min_le_right h X.m)) (w a b σ)
  obtain ⟨ξ,d,m⟩ := X.outer_ratio l k t σ
  change (P.atX (P.B X.j (min h X.m) σ)).mapMatrix
    (A.map (Int.castRingHom P.F) * (X.outer f l k * (W * B.map (Int.castRingHom P.F)))) i j = _
  rw [map_mul,map_mul,map_mul,e,
    ← map_mul,← map_mul,← map_mul,← mul_assoc (X.outer f l k),m,
    RingHom.mapMatrix_apply,Matrix.map_apply,P.atX_zero, WPrism.B,map_pow,← mul_assoc]
  exact (pow_dvd_pow _ (min_le_left h X.m)).trans (order_here uh _ ξ d i j)

def spring (q : ℕ) := P.I (P.X X.j ^ min X.m (max q 1))

lemma boost_ghost (q : ℕ) {r} (w : X.Letter r (whirl f l k)) :
    lanes ι (X.spring q) ≤ (lanes ι (X.spring (q + h))).comap
      ((penNib (P.float (A.map (Int.castRingHom K)))).comp
        ((X.trimNib f l k).comp
          (r.comp (penNib (P.float (B.map (Int.castRingHom K))))))) := by
  have e (M : Matrix ι ι ℤ) : P.float (M.map (Int.castRingHom K)) =
      M.map (Int.castRingHom P.F) := by ext; simp [float]
  obtain ⟨W,rfl,w⟩ := w
  rw [trimNib,e,e,← penNib_mul,← penNib_mul,← penNib_mul,penNib_le]
  intro i j; apply scale_le.mpr
  intro x hx
  rw [spring,mem_I,P.atX_zero] at hx ⊢
  refine dvd_trans ?_ (mul_dvd_mul (X.boost uh t W w i j) hx)
  rw [← map_mul,← pow_add]
  exact map_dvd _ (pow_dvd_pow _ (by omega))
end Cabin
end OAI.NumberTheory.RankCircuits.Square
