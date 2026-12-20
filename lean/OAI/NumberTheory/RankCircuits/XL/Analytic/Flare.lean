module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Cascade
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Spool

/-!
# Characters to functions

Using the weighted Eisenstein series construction. Take rows in the
orbit of (0,1), and read off the coefficient from any preimage in
the group.

Then the fixed-level parabolic surjection, and assembly of Sparks,
under the two inputs.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Nat (Primes)
open scoped OnePoint

variable {p : Primes} {f : QG → Divs p} {N : ℕ}

namespace Rain

def ReadsRow (N : ℕ) (i : Row) (γ : SG) :=
  sgQ γ ∈ GammaQ N ∧ pushRow i γ = south

variable {i : Row} {γ δ : SG} (h : Par N f)

lemma reads_south (N) : ReadsRow N south 1 :=
  ⟨by simp,row_one _⟩

lemma ReadsRow.move (r : ReadsRow N i γ) (d : sgQ δ ∈ GammaQ N) :
    ReadsRow N (pushRow i δ⁻¹) (δ*γ) :=
  ⟨by rw [map_mul]; exact mul_mem d r.1,
   by rw [← row_mul,inv_mul_cancel_left,r.2]⟩

include h

lemma ReadsRow.null (r : ReadsRow N i γ) (hi : i 0 = 0) :
    f (sgQ γ) = 0 := by
  have e : pushRow south γ⁻¹ 0 = 0 := by
    rw [← r.2,← row_mul,mul_inv_cancel,row_one,hi]
  generalize hd : γ⁻¹ = δ at e
  simp [south,pushRow,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at e
  exact h.vanishes _ r.1 ∞ (by rw [← eq_inv_smul_iff,← map_inv,hd]; symm; simp [e])

lemma ReadsRow.consistent (r : ReadsRow N i γ) (s : ReadsRow N i δ) :
    f (sgQ γ) = f (sgQ δ) := by
  have t := s.move (δ := γ⁻¹) (by rw [map_inv]; exact inv_mem r.1)
  rw [inv_inv,r.2] at t
  have e := h.mul _ r.1 _ t.1
  rwa [t.null h rfl, add_zero,← map_mul,mul_inv_cancel_left,eq_comm] at e

lemma coefficients :
    ∃ b, Seed b ∧
      (∀ i, i 0 = 0 → b i = 0 ∨ b i = 1) ∧ b south = 1 ∧
      ∀ δ, sgQ δ ∈ GammaQ N → ∀ i, chute b δ i = chime (f (sgQ δ)) * b i := by
  have each (i) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧
      (∀ γ, ReadsRow N i γ → c = chime (f (sgQ γ))) ∧
      ((¬ ∃ γ, ReadsRow N i γ) → c = 0) := by
    by_cases e : ∃ γ, ReadsRow N i γ
    · obtain ⟨γ,r⟩ := e
      exact ⟨_,(norm_chime _).le,fun δ s => congrArg chime (r.consistent h s),
        fun e => (e ⟨γ,r⟩).elim⟩
    · exact ⟨0,by simp,fun γ r => (e ⟨γ,r⟩).elim,fun _ => rfl⟩
  choose b hb val van using each
  refine ⟨b,hb,?_,by rw [val _ _ (reads_south N),(reads_south N).null h rfl,chime_zero],?_⟩
  · intro i hi
    by_cases e : ∃ γ, ReadsRow N i γ
    · obtain ⟨γ,r⟩ := e
      right; rw [val _ _ r,r.null h hi,chime_zero]
    · exact Or.inl (van i e)
  · intro δ hd i
    by_cases e : ∃ γ, ReadsRow N i γ
    · obtain ⟨γ,r⟩ := e
      rw [chute,val _ _ (r.move hd),map_mul,h.mul _ hd _ r.1,chime_add,val _ _ r]
    · rw [van i e,mul_zero]
      apply van
      rintro ⟨γ,r⟩
      have s := r.move (δ := δ⁻¹) (by rw [map_inv]; exact inv_mem hd)
      rw [← row_mul,mul_inv_cancel,row_one] at s
      exact e ⟨_,s⟩

lemma scored [NeZero N] :
    ∃ F, Lace N F ∧ F ≠ 0 ∧ Pattern N f F := by
  obtain ⟨b,hb,hp,hs,e⟩ := coefficients h
  have d : Pattern N f (stream b) := by
    intro g hg τ
    obtain ⟨δ,rfl⟩ := GammaQ.exists_sgQ hg
    rw [sgQ_smul]
    exact stream_scalar b (e δ hg) τ
  refine ⟨_,lace_of_parabolic (stream_holo hb) (stream_tilt hb) ?_,stream_ne hb hp hs,d⟩
  intro g hg z he τ
  rw [d g hg,h.vanishes g hg z he,chime_zero,one_mul]

end Rain

namespace FieldChart

variable [Weighted] [Germs]

lemma par_hit (hN : 3 ≤ N) (h : Par N f) :
    ∃ w : V p, Loop w f ∧ At N w := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨F,a,ne,d⟩ := Rain.scored h
  obtain ⟨k,l⟩ := Germs.par_finite p (NeZero.ne N) h
  obtain ⟨w,rep,r,loop⟩ := d.growth l hN a ne
  exact ⟨w,loop,k,_,rep,r.horiz⟩

lemma par_surj (hN : N ≠ 0) (h : Par N f) :
    ∃ w : V p, Loop w f := by
  have sub := GammaQ_anti (by omega) (dvd_mul_right N 3)
  have h' : Par (N*3) f :=
    ⟨fun _ hg _ hd => h.mul _ (sub hg) _ (sub hd),fun _ hg => h.vanishes _ (sub hg)⟩
  obtain ⟨w,l,_⟩ := par_hit (by omega) h'
  exact ⟨w,l⟩

end FieldChart

theorem sparks [Weighted] [Germs] : Sparks where
  toGlobe := globe
  law p := {
    total := loop_total
    surj := fun hN _ => par_surj hN
    congr := Loop.congr
    unique := Loop.unique
    add := Loop.add
    smul := Loop.smul
    shift := by have := globe; intro v f; exact Loop.shift
  }
  stage hN l h := by
    obtain ⟨w,l',s⟩ := par_hit hN h
    obtain rfl := (l.unique l').mpr .rfl
    exact s

end OAI.NumberTheory.RankCircuits.XL.Analytic
