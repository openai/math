/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Planes
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Stylus
public import OAI.NumberTheory.RankCircuits.Rectangle.Track

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open Flow HX DeskTheory
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

def jib (q : Nat.Primes) (e : ℤ) : A.Wind := fun c => c.P.mast q e

variable {I : Type} [Fintype I]
def nib (M : Matrix I I k₀.K) : A.Rod I I :=
  fun c => penNib (c.P.float M)

lemma nib_le (M : Matrix I I k₀.K) (h : Integral M) (c : A.Chip) (X : c.P.Lattice) :
    lanes I X ≤ (lanes I X).comap (A.nib M c) := by
  refine (penNib_le ..).mpr (fun i j => ?_)
  change c.P.κ (M i j) ⊡ X ≤ X
  have v : ∃ x : 𝓞 k₀.K, (x:k₀.K) = M i j := ⟨⟨_,h i j⟩,rfl⟩
  obtain ⟨x,e⟩ := v; rw [← e,c.P.κ_of]; exact scale_ι _ _

attribute [lane_reduce] nib jib

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def jib (q : HPrime) (e : ℤˢ) : z.Wind p :=
  ★[A := z.atlas p](A.jib q e)

@[internal] def nib (M : z.mat) : z.Pen p :=
  ★[A := z.atlas p, f := z.finite](letI := @Fintype.ofFinite _ f; A.nib M)


lemma jib_add (q e f) : z.jib (p := p) q (e+f) = z.jib q e * z.jib q f := by
  standardize; funext; exact mast_add ..

lemma jib_p (e) : z.jib (p := p) p e = z.ballast e := by
  standardize; funext; exact mast_p ..

lemma jib_zero (q) : z.jib (p := p) q 0 = 1 := by
  apply mul_right_cancel (b := z.jib q 0)
  rw [← jib_add,one_mul,add_zero]

lemma jib_neg (q e) : z.jib (p := p) q (-e) = (z.jib q e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← jib_add,neg_add_cancel,jib_zero])

open Classical

lemma nib_one : z.nib (p := p) 1 = 1 := by
  astd; funext; rw [Atlas.nib,float_one,penNib_one]; rfl

lemma nib_mul (M N) : z.nib (p := p) (M*N) = z.nib M * z.nib N := by
  astd; funext; rw [Atlas.nib,float_mul,penNib_mul]; rfl

lemma nib_pow (q e) : z.nib (p := p) (z.powMat q e) = (z.jib q e).pen := by
  astd; funext; rw [Atlas.nib,float_pow,penNib_smul,penNib_one]; rfl

lemma nib_p (e) : z.nib (p := p) (z.powMat p e) = (z.ballast e).pen := by
  rw [nib_pow,jib_p]


variable {M : z.mat}

lemma nib_earth (h : z.OK M) : (z.nib (p := p) M).Sends z.earth z.earth := by
  rw [← Rod.pull_iff]
  astd with h; exact fun c => a₀.nib_le M h c _

lemma nib_sea (h : z.OK M) : (z.nib (p := p) M).Sends z.sea z.sea := by
  rw [← Rod.pull_iff]
  astd with h; exact fun c => a₀.nib_le M h c _


end Params
end OAI.NumberTheory.RankCircuits.Square
