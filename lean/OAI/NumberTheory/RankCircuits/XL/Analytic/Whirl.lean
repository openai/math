module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Chime
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Lace

/-!
# Kummer classes and parabolic character germs: basic operations

The graph relation is functional both ways. Here we can ignore
horizontality and work at unspecified levels.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped Manifold

variable {p : Primes} {w v : V p} {f g : QG → Divs p}
variable {N k : ℕ} {x y : X} {F G : ℍ → ℂ}

lemma loop_iff : Loop w f ↔ ∃ k x F, Flicker w f k x F := by
  rw [Loop,stopDelta_eq]

namespace Flicker

lemma loop (h : Flicker w f k x F) : Loop w f :=
  loop_iff.mpr ⟨_,_,_,h⟩

lemma nonzero (h : Flicker w f k x F) : F ≠ 0 := by
  rintro rfl
  exact h.light.face_ne h.rep.ne (by rw [← h.root,zero_pow (pp_nz p k)])

lemma raise (h : Flicker w f k x F) (m : ℕ) : Flicker w f (k+m) (x^(p.val^m)) F where
  rep := by rw [pow_add]; exact h.rep.raise _
  light := h.light.pow _
  holo := h.holo
  root := by rw [pow_add,pow_mul,h.root,h.light.face_pow]
  dance := h.dance

lemma add (h : Flicker w f k x F) (h' : Flicker v g k y G) :
    Flicker (w+v) (f+g) k (x*y) (F*G) where
  rep := h.rep.add h'.rep
  light := h.light.mul h'.light
  holo := h.holo.mul h'.holo
  root := by rw [mul_pow,h.root,h'.root,h.light.face_mul h'.light]
  dance := by
    filter_upwards [h.dance,h'.dance] with γ hγ hγ' τ
    rw [Pi.mul_apply,Pi.mul_apply,Pi.add_apply,hγ,hγ',chime_add,mul_mul_mul_comm]

lemma move [Globe] (h : Flicker w f k x F) (δ : QG) :
    Flicker (δ • w) (fun γ => f (δ⁻¹ * γ * δ)) k (ratAct δ x)
      (fun τ => F (δ⁻¹ • τ)) where
  rep := by rw [← companion_rat]; exact h.rep.rat δ
  light := h.light.rat δ
  holo := h.holo.comp (mdiff_QG_smul _)
  root := by rw [h.light.face_rat,← h.root]; rfl
  dance := by
    filter_upwards [(tendsto_conj_congr δ⁻¹).eventually h.dance] with γ hγ τ
    simpa only [inv_inv,mul_smul,smul_inv_smul] using hγ (δ⁻¹ • τ)

lemma zero_of_germ (h : Flicker w f k x F) (hf : GermEq f 0) : w = 0 := by
  have hi : ∀ᶠ g in congrFilter, ∀ τ, F (g • τ) = F τ := by
    filter_upwards [hf,h.dance] with g e d τ
    rw [d,e,Pi.zero_apply,chime_zero,one_mul]
  obtain ⟨N,hn,inv⟩ := congrFilter_iff.mp hi
  have : NeZero N := ⟨hn⟩
  have slow (γ : SG) : Slow (tilt F γ) := by
    have hx := h.light.works
    rw [← h.root] at hx
    obtain ⟨m,_,hw⟩ := hx.level
    exact slow_of_pow (pp_nz p k) (weak_slow hw _)
  have wF := works ((lace_of_parabolic h.holo slow (fun g hg _ _ => inv g hg)).weak inv)
  exact (h.rep.zero_iff (pp_nz p k)).mpr
    ⟨shape F,by rw [← wF.shape_pow,h.root,h.light.shape_face]⟩

end Flicker

lemma FieldChart.Light.eventually_fixed (h : Light x) :
    ∀ᶠ g in congrFilter, ∀ τ, face x (g • τ) = face x τ := by
  obtain ⟨N,_,hf⟩ := h.works.level
  filter_upwards [eventually_GammaQ N] with g hg
  exact weak_fixed hf hg

lemma function_ne {G : ℍ → ℂ} (h : G ≠ 0) : ∃ τ, G τ ≠ 0 :=
  not_forall.mp (fun e => h (funext e))

lemma Flicker.germ_of_zero (h : Flicker 0 f k x F) : GermEq f 0 := by
  obtain ⟨z,hz⟩ := h.rep.of_zero
  obtain ⟨a,b,la,lb,bn,rfl⟩ := light_surj z
  rw [div_pow,div_eq_iff (pow_ne_zero _ bn)] at hz
  have e : (F * face b) ^ (p.val ^ k) = face a ^ (p.val ^ k) := by
    rw [mul_pow,h.root,← lb.face_pow,← la.face_pow,← h.light.face_mul (lb.pow _),hz]
  obtain ⟨c,hc,ce⟩ := proportional (pp_nz p k) (h.holo.mul lb.holo) la.holo e
  have nn : F * face b ≠ 0 := by
    intro he
    exact (h.light.mul (lb.pow (p.val^k))).face_ne (mul_ne_zero h.rep.ne (pow_ne_zero _ bn))
      (by rw [h.light.face_mul (lb.pow _), lb.face_pow, ← h.root,← mul_pow,
        he,zero_pow (pp_nz p k)])
  obtain ⟨τ,nt⟩ := function_ne nn
  filter_upwards [h.dance,la.eventually_fixed,lb.eventually_fixed] with g hd ha hb
  have ea : (F * face b) (g • τ) = (F * face b) τ := by
    rw [ce,Pi.smul_apply,Pi.smul_apply,ha]
  apply chime_injective
  rw [Pi.zero_apply,chime_zero]
  rw [Pi.mul_apply,hd,hb,mul_assoc] at ea
  exact mul_right_cancel₀ nt (by rw [one_mul]; exact ea)

namespace Loop

lemma congr (h : Loop w f) (e : GermEq f g) : Loop w g := by
  obtain ⟨k,x,F,h⟩ := loop_iff.mp h
  refine loop_iff.mpr ⟨k,x,F,{h with dance := ?_}⟩
  filter_upwards [e,h.dance] with γ he d τ
  rw [d,he]

lemma zero_iff (h : Loop w f) : w = 0 ↔ GermEq f 0 := by
  obtain ⟨k,x,F,h⟩ := loop_iff.mp h
  exact ⟨by rintro rfl; exact h.germ_of_zero,h.zero_of_germ⟩

lemma add (h : Loop w f) (h' : Loop v g) : Loop (w+v) (f+g) := by
  obtain ⟨k,x,F,h⟩ := loop_iff.mp h
  obtain ⟨l,y,G,h'⟩ := loop_iff.mp h'
  have i := h'.raise k
  rw [add_comm] at i
  exact ((h.raise l).add i).loop

lemma zero : Loop (0 : V p) 0 :=
  loop_iff.mpr ⟨0,1,1,Rep.one,Light.one,mdifferentiable_const,
    by rw [face_one,one_pow], .of_forall (by simp [chime_zero])⟩

lemma nsmul (h : Loop w f) (n : ℕ) : Loop (n • w) (n • f) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h

lemma smul (h : Loop w f) (r : ℤ_[p]) : Loop (r • w) (r • f) := by
  obtain ⟨k,hk⟩ := V.torsion w
  rw [Primary.smul_eq_residue r hk]
  apply (h.nsmul _).congr
  filter_upwards [(h.nsmul _).zero_iff.mp hk] with γ e
  rw [Pi.smul_apply,Pi.zero_apply] at e
  exact (Primary.smul_eq_residue r e).symm

lemma neg (h : Loop w f) : Loop (-w) (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma unique (h : Loop w f) (h' : Loop v g) : w = v ↔ GermEq f g := by
  have e := (h.add h'.neg).zero_iff
  simpa only [← sub_eq_add_neg,sub_eq_zero,GermEq,EventuallyEq,Pi.sub_apply,Pi.zero_apply] using e

lemma shift [Globe] (h : Loop w f) (γ : QG) :
    Loop (γ • w) (fun x => f (γ⁻¹ * x * γ)) := by
  obtain ⟨_,_,_,h⟩ := loop_iff.mp h
  exact (h.move γ).loop

end Loop
end OAI.NumberTheory.RankCircuits.XL.Analytic
