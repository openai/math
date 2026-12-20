module
public import OAI.NumberTheory.RankCircuits.Ukulele.Chain
public import OAI.NumberTheory.RankCircuits.Ukulele.Digest
public import OAI.NumberTheory.RankCircuits.Glaze.Spiral

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Square.Uke
set_option synthInstance.maxSize 4096

open NSA Growth

/-- Supply a height-zero integral wheel (will be the shift) and size control. -/
structure Spool {z : Station} (p : z.Scope) where
  wheel : z.mat
  ok : z.OK wheel
  ht : NF.ht wheel ≤ 0
  slim : z.sharp.Mod (hlog (hcard z.L))

variable {z : Station} {p : z.Scope}

namespace Spool
variable (s : Spool p)

theorem thin : z.ht s.wheel ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg s.ht (by trop)

theorem pass {x} (h : z.Width x) : z.Pass x x s.wheel :=
  ⟨h,h,s.ok, by trop [s.thin]⟩

/-- Radix minus wheel. -/
def gap : z.mat := z.natMat p.radix - s.wheel

theorem gap_eq : s.gap = z.natMat p.radix + - s.wheel := by
  unfold gap; standardize; rw [sub_eq_add_neg]

theorem pass_gap : z.Pass p.w p.double s.gap := by
  rw [s.gap_eq]
  refine ⟨p.width,by trop,(z.ok_natMat _).add s.ok.neg, by trop [p.radix_fine,s.thin]⟩

/-- Two widths for product ⇒ one width for factor. -/
theorem back (C : z.mat) (m : z.ht (s.gap * C) ≤ₐ[z.sharp.v] p.double) :
    z.ht C ≤ₐ[z.sharp.v] p.w := by
  have i := z.finite
  have u := s.ht
  have x := p.radix_pos
  have y : 2 ≤ hlog p.radix := by trop [p.log_bounds]
  have e : NF.ht C ≤ max 0 (NF.ht (s.gap * C) + 1 - hlog p.radix) := by
    unfold gap
    standardize with i u x y
    let := @Fintype.ofFinite _ i
    exact spring_back u x y _
  have d : z.ht C ≤ max 0 (z.ht (s.gap * C) + 1 / z.n - z.logSize p.radix) := by
    unfold Params.ht Params.logSize
    have n : 0 ≤ (z.n : ℝˢ) := by trop
    simpa only [← max_div_div_right n,zero_div,add_div,sub_div] using div_le_div_of_nonneg_right e n
  trop [p.radix_fine]

@[internal] def fee (p : z.Scope) :=
  hlog (hcard z.L) + (hlog z.k.dg + z.k.kitCost z.kit + hlog p.radix) + 2

include s in
theorem passes {A} (a : z.OK A) (b : NF.ht A ≤ fee p) : z.Pass p.w p.double A := by
  refine ⟨p.width,by trop,a,?_⟩
  have g : z.ht A ≤ fee p / z.n := div_le_div_of_nonneg_right b (by trop)
  unfold fee at g; simp only [add_div] at g
  trop [p.radix_fine,s.slim,z.fits.log_dg,z.fits.kit]

/-- Internal choice of carried representative to pass from single to double width. -/
@[internal] def rep (A : z.mat) : z.mat :=
  ★[i := z.finite, u := z.kit, r := p.radix, S := s.wheel](
    letI := @Fintype.ofFinite _ i; digest u r S A)

theorem issued {A : z.mat} (a : z.OK A) :
    Chain s.gap A (s.rep A) ∧ z.Pass p.w p.double (s.rep A) := by
  have b : Chain s.gap A (s.rep A) ∧ z.OK (s.rep A) ∧ NF.ht (s.rep A) ≤ fee p := by
    have i := z.finite; have j := z.nonempty
    have u := s.ht; have v := s.ok
    have x := p.radix_pos; have y : 4 ≤ hlog p.radix := by trop [p.log_bounds]
    unfold gap
    standardize with i j u v x y a
    let := @Fintype.ofFinite _ i
    exact digest_spec _ x y v u a
  exact ⟨b.1,s.passes b.2.1 b.2.2⟩

section
variable {I : Obj.{0}} (tag : z.L ⟶ᵢ I)

@[internal] def Label (A : z.mat) := ∀ i j, A i j ≠ 0 → tag i = tag j

/-- If wheel respects tag blocks, so can a representative. -/
theorem along (w : Label tag s.wheel) {A} (a : z.OK A) (h : Label tag A) :
    ∃ B : z.mat, Chain s.gap A B ∧ z.Pass p.w p.double B ∧ Label tag B := by
  have b : ∃ B : z.mat, Chain s.gap A B ∧ z.OK B ∧ NF.ht B ≤ fee p ∧ Label tag B := by
    have i := z.finite; have j := z.nonempty
    have u := s.ht; have v := s.ok
    have x := p.radix_pos; have y : 4 ≤ hlog p.radix := by trop [p.log_bounds]
    generalize hh : z.kit = k
    unfold gap fee
    rw [hh]
    standardize with i j u v x y a w h
    let := @Fintype.ofFinite _ i
    obtain ⟨B,c,o,t,r⟩ := digest_along k x y v u a (fun i j => tag i = tag j)
      (fun i t _ g => by rw [w i t g]) (fun i j g => not_imp_comm.mp (h i j) g)
    exact ⟨B,c,o,t,fun i j => not_imp_comm.mp (r i j)⟩
  obtain ⟨B,c,o,t,r⟩ := b
  exact ⟨B,c,s.passes o t,r⟩
end
end Spool
end OAI.NumberTheory.RankCircuits.Square.Uke
