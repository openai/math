module
public import OAI.NumberTheory.RankCircuits.EC.Good
public import OAI.NumberTheory.RankCircuits.EC.Growth
public import OAI.NumberTheory.RankCircuits.EC.Height

/-!
# Unramifiedness outside a fixed set
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open Aut

variable {p : Nat.Primes} {S : Subfield ℂ}
  {e : ℂ ≃+* Cp p} {g : G} {n : ℕ}

local notation "w" => World.fin e
local notation "v" => World.v (World.fin e)

namespace Aut

def Inertia (S : Subfield ℂ) (e : ℂ ≃+* Cp p) (g : G) : Prop :=
  ∀ x ∈ S, (World.fin e).v x ≤ 1 → (World.fin e).v (g x - x) < 1

lemma unramified [NumberField S]
    (h : ∀ (e : ℂ ≃+* Cp p) g, Inertia S e g → g ∈ fixes S) :
    UnramifiedAt S p := by
  have : Countable S := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  intro V σ a
  obtain ⟨e,he⟩ := extend_pair_Cp S.subtype V
  obtain ⟨g,hg⟩ := extend_pair S.subtype (S.subtype.comp σ.toRingHom)
  have f := h e g (by
    intro x hx
    change ‖e (S.subtype ⟨x,hx⟩)‖ ≤ 1 → ‖e (g (S.subtype ⟨x,hx⟩) - S.subtype ⟨x,hx⟩)‖ < 1
    rw [map_sub,he,hg,RingHom.comp_apply,he]
    exact a _)
  exact AlgEquiv.ext fun x => Subtype.ext ((hg x).symm.trans (f _ x.property))

lemma unity_close (hn : v (n:ℂ) = 1) {z : ℂ} (hz : z ^ n = 1) (hc : v (z-1) < 1) :
    z = 1 := by
  have h (k : ℕ) : v ((∑ i ∈ Finset.range k, z ^ i) - k) < 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [geom_sum_succ]
      rw [show ∀ S : ℂ, z * S + 1 - (k.succ:ℂ) = (S-k) * z + k*(z-1) by
        intro S; push_cast; ring]
      mist only [ih,hc]
  by_contra he
  simpa [geom_sum_eq he,hz,hn] using h n

lemma Inertia.radical (h : Inertia S e g) (hn : v (n:ℂ) = 1)
    {x : ℂ} (xs : x ∈ S) (unit : v x = 1)
    (hx : (g x / x) ^ n = 1) : g x = x := by
  have nz : x ≠ 0 := by mist +canonProp only [unit]
  rw [← div_eq_one_iff_eq nz]
  apply unity_close hn hx
  rw [div_sub_one nz]
  mist only [unit,h x xs unit.le]

lemma Inertia.radical_normalize (h : Inertia S e g) (hn : v (n:ℂ) = 1)
    {x : ℂ} (xs : x ∈ S) (hx : (g x / x) ^ n = 1) (nz : x ≠ 0)
    {a : ℂ} (am : a ∈ S) (norm : v a = v x) (fixed : g a = a) :
    g x = x := by
  have unit : v (x/a) = 1 := by mist +canonProp only [norm,nz]
  have an : a ≠ 0 := by mist +canonProp only [unit]
  have he : g (x/a) / (x/a) = g x / x := by rw [map_div₀,fixed,div_div_div_cancel_right₀ an]
  rw [← div_eq_one_iff_eq nz, ← he]
  exact (div_eq_one_iff_eq (div_ne_zero nz an)).mpr
    (h.radical hn (S.div_mem xs am) unit (by rwa [he]))

lemma Inertia.integral (h : Inertia S e g) {x : ℂ} (xs : x ∈ S) :
    v (g x) ≤ 1 ↔ v x ≤ 1 := by
  constructor
  · intro b
    by_contra! hx
    have c := h _ (S.inv_mem xs) (by mist only [hx])
    rw [map_inv₀] at c
    have : g x ≠ 0 := by
      rintro e'
      rw [(map_eq_zero g).mp e'] at hx
      mist only [hx]
    mist +canonProp only [hx,b,c,this]
  · intro b; mist only [b,h _ xs b]

end Aut

namespace Base
variable {E : Base}

lemma inertia_point (h : Inertia (E.field n) e g) (good : E.Good p)
    (hn : v (n:ℂ) = 1) {P} (hp : P ∈ E.level n) :
    E.auto g P = P := by
  rw [← sub_eq_zero]
  by_contra ne
  have u := E.rho_grid_unit w hn (E.drift_grid g hp) ne
  have x := E.in_field (.x _ hp)
  have y := E.in_field (.y _ hp)
  have eq : E.rho w (E.auto g P) = 1 ↔ E.rho w P = 1 := by
    rw [Model.rho_eq_one,Model.rho_eq_one,E.auto_x,h.integral x]
    simp
  have r : E.rho w P = 1 := by mist only [u,eq]
  have lo := E.xy_lower w (eq.mpr r) r
  rw [good.unit,u,E.auto_x,E.auto_y] at lo
  obtain ⟨bx,by'⟩ := E.xy_int w r
  mist only [lo,h _ x bx,h _ y by']

namespace Tune
variable {ι : Type} (T : Tune E ι) [NeZero n]
include T

lemma inertia_lead (h : Inertia (E.field n) e g) (good : E.Good p)
    (hn : v (condN n:ℂ) = 1) {z} (hz : pr z ∈ E.level n)
    (hp : E.auto g (pr z) = pr z) :
    g (E.T.lead z) = E.T.lead z := by
  rcases eq_or_ne (pr z) 0 with zero|ne
  · rw [E.T.lead_of_period zero]
    rcases sq_eq_one_iff.mp (eps_sq zero) with e|e <;> simp [e]
  have norm : v (E.T.lead z) = E.rho w (pr z) := by
    rw [E.T.lead_of_ne ne,E.metric,E.logN_fin _ hz,Real.exp_zero,mul_one,E.delta_good _ good]
  have pow := T.diagonal_pow hz hp
  have mem := E.in_field (.lead _ hz)
  rcases (E.rho_le_one w (pr z)).eq_or_lt with eq|lt
  · exact h.radical hn mem (norm.trans eq) pow
  refine h.radical_normalize hn mem pow (E.T.lead_ne _) ?_
    ((E.v_param w lt).trans norm.symm) ?_
  · exact (E.field n).div_mem (E.in_field (.x _ hz)) (E.in_field (.y _ hz))
  · rw [Model.param,map_div₀,← E.auto_x,← E.auto_y,hp]

lemma inertia (h : Inertia (E.field n) e g)
    (hp : p ∉ E.bad) (cop : Nat.Coprime p.val n) :
    g ∈ E.Fix n := by
  have good := E.clean_good p hp
  have hn := (World.v_nat_unit e n).mpr (p.prop.coprime_iff_not_dvd.mp cop)
  have two := (World.v_nat_unit e 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_lt_of_le (by decide) good.1))
  have hd : v (condN n:ℂ) = 1 := by
    rw [condN,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,two,hn]; simp
  refine E.mem_Fix ?_ ?_ (fun _ => inertia_point h good hn)
    (fun _ hz => T.inertia_lead h good hd hz (inertia_point h good hn hz))
  · have unit : v E.root ^ 2 = 1 := by
      rw [← map_pow,E.root_sq]
      exact (World.v_int_unit ..).mpr (E.clean_rad _ hp)
    apply h.radical two (E.in_field .root) (by mist only [unit])
    rw [div_pow,← map_pow,E.root_sq,map_intCast,div_self]
    exact_mod_cast E.rad_ne
  · intro z hz
    apply h.radical hd (E.in_field (.unity _ hz)) (World.v_of_pow w (NeZero.pos _) hz)
    rw [div_pow,← map_pow,hz,map_one,div_one]

lemma unr [Finite ι] (hp : p ∉ E.bad) (cop : Nat.Coprime p.val n) :
    UnramifiedAt (E.field n) p :=
  have := (T.arithmetic n).1
  unramified (fun _ _ h => T.inertia h hp cop)

end Tune
end Base
end OAI.NumberTheory.RankCircuits.EC
