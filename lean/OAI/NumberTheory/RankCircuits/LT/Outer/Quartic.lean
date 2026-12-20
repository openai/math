module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Axle
public import OAI.NumberTheory.RankCircuits.XL.Seed.Block
import OAI.NumberTheory.RankCircuits.XL.Seed.Torsion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

namespace Oct

variable (o : Oct)

lemma cantor_exists : ∃ c : Cant o.spoke, Set.InjOn c.val (o.spoke : Set Cube) := by
  obtain ⟨c,i,_⟩ := Cant.spin o.ax _ (twine_order (orderOf_pos _))
  exact ⟨c,i⟩

def cantor := o.cantor_exists.choose

/-- Quartic character; meaning only on the axle. -/
def note (g : GQ) := o.cantor.val (o.ρ g)
def tone (g : GQ) := glow (o.note g)

variable {g h : GQ}

lemma note_mul (hg : g ∈ o.axle) (hh : h ∈ o.axle) :
    o.note (g*h) = o.note g + o.note h := by
  rw [note,map_mul]
  exact o.cantor.mul hg hh

lemma tone_mul (hg : g ∈ o.axle) (hh : h ∈ o.axle) :
    o.tone (g*h) = o.tone g * o.tone h := by rw [tone,o.note_mul hg hh,glow_add]; rfl

lemma tone_conj (hg : g ∈ o.quats) (ng : g ∉ o.axle) (hh : h ∈ o.axle) :
    o.tone (g⁻¹*h*g) = (o.tone h)⁻¹ := by
  simp only [tone,note,o.off_conj hg ng hh,o.cantor.inv hh]
  rfl

lemma tone_one (e : o.ρ g = 1) : o.tone g = 1 := by
  simp [tone,note,e,glow_zero]

lemma tone_neg (e : o.ρ g = -1) : o.tone g = -1 := by
  have hg := o.scalar_axle (Or.inr e)
  have s : o.tone g ^ 2 = 1 ^ 2 := by
    rw [sq,← o.tone_mul hg hg,one_pow]
    exact o.tone_one (by rw [map_mul,e,neg_mul_neg,one_mul])
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp s).resolve_left fun h => ?_
  have q : o.cantor.val (o.ρ g) = o.cantor.val 1 :=
    (glow_eq_one.mp h).trans o.cantor.one.symm
  exact neg_cube_ne _ (e.symm.trans (o.cantor_exists.choose_spec hg o.spoke.one_mem q))

lemma tone_sq (hg : g ∈ o.axle) (q : Quarter (o.ρ g)) : o.tone g ^ 2 = -1 := by
  rw [sq,← o.tone_mul hg hg]; exact o.tone_neg (by rw [map_mul,q.mul_self])

lemma tone_trace (hg : g ∈ o.axle) : o.tone g + (o.tone g)⁻¹ = o.tr g := by
  rcases o.quats_cases (o.axle_quats hg) with (e|e) | q
  · rw [o.tone_one e,o.tr_scalar_one e]; norm_num
  · rw [o.tone_neg e,o.tr_scalar_neg e]; norm_num
  · rw [o.tr_quarter q]
    have : (o.tone g)⁻¹ = -o.tone g :=
      inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, o.tone_sq hg q, neg_neg])
    rw [this,add_neg_cancel]

lemma humming {J : Type} [Field J] [NumberField J] (a : Emb J) (e : a.den = o.axle) :
    ∃ χ : Hum J, ∀ g ∈ a.den, glow (χ.val a g) = o.tone g := by
  have m : ∀ g ∈ a.den, ∀ h ∈ a.den, o.note (g*h) = o.note g + o.note h := by
    rw [e]; exact fun _ hg _ hh => o.note_mul hg hh
  have v := (IsLocallyConstant.iff_eventually_eq _).mp o.local_rho 1
  obtain ⟨χ,h⟩ := Hum.extend a o.note m (v.mono fun g hg _ => by
    rw [note,hg,map_one,o.cantor.one])
  exact ⟨χ,fun _ hg => congrArg glow (h _ hg)⟩

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
