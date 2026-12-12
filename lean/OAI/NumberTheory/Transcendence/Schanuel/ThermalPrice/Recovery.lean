module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Crossings

/-!
## Hint-assisted recovery from a crossing
Decoder via epsilon/glue as in PeriodRelations.ModularFlow (weighted/comparison
variants there).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open Crossing

variable {L L' : Layout Plane X}

namespace Braid
variable (b : Braid L L' I)

lemma decoder [Nonempty X] (f : X → Y)
    (hf : ∀ s x x', LY.rel s (f x) (f x') → LX.rel s x x') :
    ∃ d, LY.Local LX d ∧ ∀ x, d (f x) = x := by
  let z y s := Classical.epsilon fun x => LY.rel s (f x) y
  choose d hd using fun y => LX.glue Classical.ofNonempty (z y)
  refine ⟨d, ?_, fun x => LX.separate (fun s =>
    LX.trans (hd _ _) (hf s _ _ (Classical.epsilon_spec
      (p := fun x' => LY.rel s (f x') (f x)) ⟨x,LY.refl ..⟩)))⟩
  intro s y y' e
  have ez : z y s = z y' s :=
    congrArg Classical.epsilon (funext fun x => propext
      ⟨fun h => LY.trans h e, fun h => LY.trans h (LY.symm e)⟩)
  refine LX.trans (hd y s) ?_
  rw [ez]
  exact LX.symm (hd y' s)

variable [Fintype X] [Nonempty X] [Fintype I]

lemma unturn (x : X → K) :
    (b.deck.prod b.boards).Res
      (tmul (b.turn x) (tpi (fun _ => bend K))) L' x := by
  let R := L.prod b.slots
  have loc : (R.prod b.spine).Local (b.deck.prod b.boards)
      (fun z => ((z.1.1,z.2), fun i => (z.1.2 i,z.2 i))) :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,fun i => ⟨e.1.2 i,e.2 i⟩⟩
  let f x i := hint (b.read i x)
  have learn s y z (e : R.rel s (y,f y) (z,f z)) : L'.rel s y z := by
    refine b.exit s y z e.1 ?_ ?_
    · intro i hi
      subst s
      have same := (b.loc i _ e.1).2 rfl
      simpa only [f,hint,same,Bool.xor_left_inj] using (e.2 i).2 rfl
    · intro i hi
      subst s
      have same := (b.loc i _ e.1).1 rfl
      simpa only [f,hint,same,Bool.xor_right_inj] using (e.2 i).1 rfl
  obtain ⟨d,hd,ok⟩ := decoder (fun y => (y,f y)) learn
  refine (Layout.res_pull_contract _ loc ((R.prod b.spine).pure_const (1:K))).trans
    (Push.res ⟨d,hd, fun g => ?_⟩)
  rw [Fintype.sum_prod_type]
  simp only [tmul_apply,mul_one,turn,tpi,key,mul_assoc (x _),
    ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  have rev y (e : I → Ends) :
      ∑ c : I → Bool, ∏ i, strike K (b.read i y,c i) * bend K (e i,c i) =
        if e = f y then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i c => strike K (b.read i y,c) * bend K (e i,c))]
    simp_rw [reverse]
    simp [Fintype.prod_ite_zero,f,funext_iff]
  simp [rev,ok]

lemma frost_turn (hv : v.Tight) {x : X → K} (hx : NonzeroIntegral x) :
    frost v L' x ≤ frost v b.deck (b.turn x) + (∑ i, b.gap i) * Real.log 2 := by
  rw [← Real.exp_le_exp,Real.exp_add,exp_frost v _ hx.ne,
    exp_frost v _ (b.sturdy hx).ne,two_exp]
  refine (cold_mono v (b.unturn x)).trans ?_
  rw [cold_tmul]
  exact mul_le_mul_of_nonneg_left (b.cold_boards v (fun _ => cold_bend _ _ _ hv)) (cold_nn ..)

lemma clear [NumberField K] (hv : v.Tight) (hs : SharpSelection K v t) {x : X → K}
    (hx : NonzeroIntegral x) :
    ∃ p : LocalFamily K v t,
      2 * frost v L' x - frost v L x + ∑ i, reward t (b.gap i) ≤ arch p L x ∧
      ∀ σ, (priceAt p (some σ)).Sharp := by
  obtain ⟨p,h,hp⟩ := hs b.deck (b.turn x) (b.sturdy hx)
  refine ⟨p,?_,hp⟩
  have eqn : 2*((∑ i, b.gap i)*Real.log 2) + (∑ i, (b.gap i + t/2))*Real.log 2 +
      ∑ i, zinc t (b.gap i) + ∑ i, reward t (b.gap i) = 0 := by
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    unfold zinc reward
    ring
  unfold surplus at h
  linarith only [eqn,h,b.frost_turn hv hx,b.arch_turn hv p hx,b.dy_turn p hx]

end Braid
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
