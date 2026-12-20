module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Whirl
public import OAI.NumberTheory.RankCircuits.XL.Auto.GermAPI

/-!
# Exact characters at a fixed level

Use Auto.Germs injectivity. The character is forced by the Kummer class,
not just as a germ but on the entire principal congruence group. This
has a descent consequence (`ReturnLaw`).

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

namespace FieldChart

/-- A dance law. Linear at fixed character. -/
def Pattern (N : ℕ) (f : QG → Divs p) (F : ℍ → ℂ) : Prop :=
  ∀ γ ∈ GammaQ N, ∀ τ : ℍ, F (γ • τ) = chime (f γ) * F τ

def Low (N k : ℕ) (f : QG → Divs p) : Prop :=
  ∀ γ ∈ GammaQ N, (p.val^k : ℕ) • f γ = 0

lemma Pattern.sub (h : Pattern N f F) (h' : Pattern N f G) :
    Pattern N f (F-G) := by
  intro γ hg τ
  rw [Pi.sub_apply,Pi.sub_apply,h γ hg,h' γ hg,mul_sub]

lemma Pattern.smul (h : Pattern N f F) (c : ℂ) : Pattern N f (c • F) := by
  intro γ hg τ
  rw [Pi.smul_apply,Pi.smul_apply,h γ hg,smul_eq_mul,smul_eq_mul,mul_left_comm]

lemma Pattern.loop (h : Pattern N f F) (r : Rooted N (p.val^k) x F)
    (rep : Rep (p.val^k) w x) : Loop w f :=
  loop_iff.mpr ⟨k,x,F,rep,r.light,r.holo,r.root,(eventually_GammaQ N).mono h⟩

variable [NeZero N] [Weighted]

lemma Rooted.pattern (r : Rooted N (p.val^k) x F) :
    ∃ f : QG → Divs p, Par N f ∧ Low N k f ∧ Pattern N f F := by
  have h (γ) (hg : γ ∈ GammaQ N) :
      ∃ d : Divs p, (p.val^k : ℕ) • d = 0 ∧ ∀ τ, F (γ • τ) = chime d * F τ := by
    obtain ⟨c,hc,e⟩ := r.dance hg
    obtain ⟨d,rfl⟩ := chime_root hc
    exact ⟨d,chime_injective (by rw [chime_nsmul,hc,chime_zero]),e⟩
  choose! f l d using h
  refine ⟨f,⟨?_,?_⟩,l,d⟩
  · intro γ hg δ hd
    obtain ⟨τ,ht⟩ := function_ne r.nonzero
    apply chime_injective
    apply mul_right_cancel₀ ht
    rw [← d _ (mul_mem hg hd),mul_smul,d γ hg,d δ hd,chime_add,mul_assoc]
  · intro γ hg z e
    obtain ⟨τ,ht⟩ := function_ne r.nonzero
    apply chime_injective
    apply mul_right_cancel₀ ht
    rw [← d γ hg,chime_zero,one_mul,r.parabolic hg e]

lemma Pattern.growth (h : Pattern N f F) (l : Low N k f) (hN : 3 ≤ N)
    (a : Lace N F) (ne : F ≠ 0) :
    ∃ w : V p, Rep (p.val^k) w (shape (F ^ (p.val ^ k))) ∧
      Rooted N (p.val^k) (shape (F ^ (p.val ^ k))) F ∧ Loop w f := by
  have r := a.grow hN (pp_nz p k) ne (fun γ hg τ => by
    rw [h γ hg,mul_pow,← chime_nsmul,l γ hg,chime_zero,one_mul])
  obtain ⟨w,rep⟩ := r.horiz.exists_rep p (NeZero.pos N)
  exact ⟨w,rep,r,h.loop r rep⟩

lemma Pattern.growth_at (h : Pattern N f F) (l : Low N k f) (hN : 3 ≤ N)
    (a : Lace N F) (ne : F ≠ 0) (loop : Loop w f) :
    Rep (p.val^k) w (shape (F ^ (p.val ^ k))) ∧
      Rooted N (p.val^k) (shape (F ^ (p.val ^ k))) F := by
  obtain ⟨v,rep,r,lv⟩ := h.growth l hN a ne
  obtain rfl := (loop.unique lv).mpr .rfl
  exact ⟨rep,r⟩

variable [Germs]

lemma Rooted.tight (r : Rooted N (p.val^k) x F)
    (rep : Rep (p.val^k) w x) (par : Par N f) (loop : Loop w f) :
    Low N k f ∧ Pattern N f F := by
  obtain ⟨g,pg,l,d⟩ := r.pattern
  have e := Germs.par_ext p (NeZero.ne N) par pg
    ((loop.unique (d.loop r rep)).mp rfl)
  exact ⟨fun γ hg => by rw [e γ hg,l γ hg],
    fun γ hg τ => by rw [e γ hg,d γ hg]⟩

lemma descent_light (p : Primes)
    (hx : Horiz (full N) (p.val^k) (x ^ (p.val^k))) (hl : Light x) :
    x ∈ full N := by
  have ne := pp_nz p k
  have r : Rooted N (p.val^k) (x ^ (p.val^k)) (face x) :=
    ⟨ne,hx,hl.pow _,hl.holo,(hl.face_pow _).symm⟩
  have par : Par N (0 : QG → Divs p) :=
    ⟨by simp, fun _ _ _ _ => rfl⟩
  have d := (r.tight (Rep.nth _ (by
    rintro rfl; exact hx.ne (zero_pow ne))) par Loop.zero).2
  rw [← hl.shape_face]
  exact shape_full (r.lace.weak (fun γ hg τ => by
    rw [d γ hg,Pi.zero_apply,chime_zero,one_mul]))

lemma descent (p : Primes)
    (hx : Horiz (full N) (p.val^k) (x ^ (p.val^k))) :
    x ∈ full N := by
  obtain ⟨d,md,_,dn,l⟩ := denominator_one x
  have m := full_mono (one_dvd N) md
  rw [← mul_div_cancel_right₀ x dn]
  exact div_mem (descent_light (k := k) p
    (by rw [mul_pow]; exact hx.mul (.nth m dn)) l) m

end FieldChart

theorem returnLaw [Weighted] [Germs] : ReturnLaw where
  descent := by
    intro p k N hN z hz
    have : NeZero N := ⟨by omega⟩
    exact descent p hz

end OAI.NumberTheory.RankCircuits.XL.Analytic
