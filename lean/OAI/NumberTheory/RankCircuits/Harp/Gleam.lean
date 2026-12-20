module

public import OAI.NumberTheory.RankCircuits.Harp.Fare
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA EC Igneous

namespace Igneous.Rack

theorem play_test {E : Env} {r : Rack} {j : Job E} {p : Nat.Primes}
    (u : r.Line j) (hp : j.Test p) (σ : FinEmb j.K p) {t : ℝ}
    (h : ∀ x, ‖σ (u x)‖ ≤ t) (a b) :
    ‖σ (play u a b)‖ ≤ t := by
  classical
  let := Fintype.ofFinite (r.Actor j)
  rw [← soundboard_mat]
  refine (r.soundboard j).finEmb_of_relPrime σ ?_ h _ _
  rw [soundboard_den,Registry,Nat.card_fun,Nat.card_eq_fintype_card (α := Grid j.d),Grid.card]
  exact (((E.clean_coprime hp.1).pow_right j.k).pow_right _).pow_right _

end Igneous.Rack

namespace Harp

variable {E : Env}

/-- Nonvanishing line unit-valued over p. -/
@[internal] def Gleams (p : HPrime) (u : Line E) :=
  Ringing u ∧ ★[k := field E](∀ (σ : FinEmb k.K p) x, ‖σ (u x)‖ = 1)

variable {p : HPrime} {u : Line E}

theorem Gleams.ringing (h : Gleams p u) : Ringing u := h.1

theorem Gleams.inv (h : Gleams p u) : Gleams p u⁻¹ := by
  refine ⟨h.ringing.inv,?_⟩
  standardize with h
  intro σ x; rw [Pi.inv_apply,map_inv₀,norm_inv,h.2,inv_one]

theorem Gleams.mul (h : Gleams p u) {v : Line E} (g : Gleams p v) : Gleams p (u*v) := by
  refine ⟨h.ringing.mul g.ringing,?_⟩
  standardize with h g
  intro σ x; rw [Pi.mul_apply,map_mul,norm_mul,h.2,g.2,mul_one]

theorem Gleams.div (h : Gleams p u) {v : Line E} (g : Gleams p v) : Gleams p (u/v) := by
  refine ⟨h.ringing.div g.ringing,?_⟩
  standardize with h g
  intro σ x; rw [Pi.div_apply,map_div₀,norm_div,h.2,g.2,div_one]

theorem Shielded.gleams {n t} (h : Shielded n t u) (hp : TestPrime E p) : Gleams p u := by
  refine ⟨h.ringing,?_⟩
  standardize with h hp; intro σ x; exact (h x).unit hp σ

theorem Gleams.integral (h : Gleams p u) (hp : TestPrime E p) :
    (field E).IntegralAt p (play u) := by
  standardize with h hp
  intro σ a b
  exact Rack.play_test u hp σ (fun x => (h.2 σ x).le) a b

end Harp

theorem Square.NF.Clones.preservesIntegralAt {k : NF} {p : HPrime}
    {I J : Obj.{0}} [HFinite I] [HFinite J] {F : k.mat I I → k.mat J J} (h : NF.Clones F)
    {A} (g : k.IntegralAt p A) : k.IntegralAt p (F A) := by
  have e := h.entry A
  standardize with e g
  intro σ a b
  rcases e a b with z | ⟨i,j,t⟩
  · rw [z,map_zero,norm_zero]; exact zero_le_one
  rw [t]; exact g σ i j

end OAI.NumberTheory.RankCircuits
