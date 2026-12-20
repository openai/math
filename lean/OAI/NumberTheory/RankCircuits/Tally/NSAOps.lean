/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Tally.Bounds
public import OAI.NumberTheory.RankCircuits.NSA.RSum

/-!
# Tally instances for hyperreal and residue integrals
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Tally

open Growth NSA NSA.HMeasure

universe u v
variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale} (μ : HMeasure I)

/-- Residue on moderate elements (variant with proof for `Legal`,
reducible for tactic matching). -/
@[trop_unfold]
abbrev moderateRes (G : Scale) (x : ℝˢ) (_ : G.Mod x) : G.R := G.res x

@[legal]
theorem legal_moderateRes : Legal (moderateRes G) := Scale.legal_res'

/-- Choose a support expression for `+ae`. -/
class Support (μ : HMeasure I) (s : outParam (HFinset I)) : Prop where
  eq : supp μ = s

instance (priority := low) : Support μ (supp μ) := ⟨rfl⟩

instance (s : HFinset I) : Support (count s) s := ⟨supp_count s⟩

variable [SlimSupport μ]

section Hyper

instance : Summator (heval μ) where
  Valid := Legal
  valid_const x := by legal
  valid_add hf hg := by legal
  valid_mul x {_} hf := by legal
  mass := mass μ
  map_const := heval_const μ
  map_add := heval_add μ
  map_mul x {_} := heval_mul μ x

instance (priority := low) : Display (heval μ) (mass μ) := ⟨rfl⟩

instance (P : HDist I) [SlimSupport (HDist.measure P)] : Display (hexpect P) 1 := ⟨(HDist.mass_eq P).symm⟩

instance (s : HFinset I) [SlimSupport (count s)] : Display (hsumOn s) (HFinset.card s : ℝˢ) :=
  ⟨(mass_count s).symm⟩

instance (priority := high) [HFinite I] [Testable I] : Display (hsum (I:=I)) (hcard I : ℝˢ) :=
  ⟨(by rw [← HFinset.card_univ]; exact (mass_count _).symm)⟩

instance {s} [h : Support μ s] : Attains (heval μ) false (fun p => ∀ i ∈ s, p i) where
  sure k i _ := k i
  bound {p f} hp hf := by
    rcases heval_bounds μ hf with b | ⟨pos,_,_,i,hi,_,b⟩
    · exact .inl b
    · exact .inr ⟨pos,i,hp i (h.eq ▸ hi),b⟩

instance (ν : HMeasure J) [SlimSupport ν] :
    Exchange (heval μ) (heval ν) where
  Side := Legal
  swap {f} h _ := ⟨by change Legal _; legal, (heval_comm ν μ h).symm⟩

end Hyper

section Residue

instance [G.ModMass μ] : Summator (reval (G:=G) μ) where
  Valid := Legal
  valid_const x := by legal
  valid_add hf hg := by legal
  valid_mul x {_} hf := by legal
  mass := moderateRes G _ (G.mod_mass μ)
  map_const := reval_const μ
  map_add := reval_add μ
  map_mul x {_} := reval_mul μ x

instance (priority := low) [G.ModMass μ] :
    Display (reval μ) (moderateRes G _ (G.mod_mass μ)) := ⟨rfl⟩

instance (P : HDist I) [SlimSupport (HDist.measure P)] : Display (rexpect (G:=G) P) 1 := by
  constructor
  change 1 = G.res (mass (HDist.measure P))
  rw [HDist.mass_eq, Scale.res_one]

instance (s : HFinset I) [SlimSupport (count s)] [G.ModMass (count s)] :
    Display (reval (count s))
      (moderateRes G (HFinset.card s) (by rw [← mass_count]; exact G.mod_mass _)) :=
  ⟨congrArg G.res (mass_count s).symm⟩

instance (priority := high) [HFinite I] [Testable I] [G.ModMass (count (HFinset.univ I))] :
    Display (reval (count (HFinset.univ I))) (moderateRes G (hcard I)
      (by rw [← HFinset.card_univ, ← mass_count]; exact G.mod_mass _)) :=
  ⟨congrArg G.res (by rw [mass_count, HFinset.card_univ])⟩

variable [G.ModMass μ]

/-- Residue integral has bounds witnesses on support. -/
theorem interval {f : I → G.R} (hf : Legal f) :
    (G.res (mass μ) = 0 ∧ reval μ f = 0) ∨
    (0 < G.res (mass μ) ∧ ∃ i ∈ supp μ, reval μ f ≤ G.res (mass μ) * f i) := by
  obtain ⟨g,h⟩ := hf.approxRes_on μ
  have hm := G.mod_mass μ
  have hr : 0 ≤ G.res (mass μ) := by rtrop only [hm,mass_nonneg μ]
  have e := reval_approx_on μ (by legal) h
  rcases heval_bounds μ (f:=g) (by legal) with b | ⟨_,i,hi',j,hj,lo,hi⟩
  · left; rtrop only [b,e]
  rcases hr.eq_or_lt with z | pos
  · left; rtrop only [hm,e,h _ hi',h _ hj,z,lo,hi]
  · right
    have gj : G.Mod (g j) := by rtrop only [h _ hj]
    refine ⟨pos,j,hj,?_⟩
    rw [← Scale.res_eq (h _ hj), ← Scale.res_mul hm gj]
    rtrop only [e,hm.mul gj,hi]

instance {s} [h : Support μ s] :
    Attains (reval (G:=G) μ) false (fun p => ∀ i ∈ s, p i) where
  sure k i _ := k i
  bound {p f} hp hf := by
    rcases interval μ hf with b | ⟨pos,i,hi,b⟩
    · exact .inl b
    · exact .inr ⟨pos,i,hp i (h.eq ▸ hi),b⟩

instance (ν : HMeasure J) [SlimSupport ν] [G.ModMass ν] :
    Exchange (reval (G:=G) μ) (reval ν) where
  Side := Legal
  swap {f} h _ := ⟨by change Legal _; legal, (reval_comm ν μ h).symm⟩

end Residue

end OAI.NumberTheory.RankCircuits.Tally
