/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Flight
public import OAI.NumberTheory.RankCircuits.EC.Paint

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

@[internal] def set (C : Cabinet) : NSA.Obj.{0} := ★[j := C.job](j.Palette)

@[internal] def exponent (f : set C) : ℝˢ := ★((f.m : ℝ))

/-- EC packet parameters. -/
structure Pack (R : Rotor C S) where
  f : set C
  many : 1 ≺ₐ[R.b.v] R.η * exponent f ^ 2
  few : R.η * exponent f ^ 2 ≺ₐ[R.b.v] 1 / R.η

theorem packet : Nonempty R.Pack := by
  obtain ⟨n,p,d,s⟩ := R.size
  obtain ⟨f,e⟩ : ∃ f : set C, exponent f = 2 * (n:ℝˢ)^2 := by
    standardize with d
    exact ⟨⟨_,d⟩,by simp [EC.Job.Palette.m]⟩
  exact ⟨⟨f,by trop,by trop⟩⟩

variable {R}

namespace Pack
variable (P : R.Pack)

@[internal] def m := exponent P.f
@[internal] def Word : NSA.Obj.{0} := ★[p := P.f](p.Word)
@[internal] def Sheet : NSA.Obj.{0} := ★[p := P.f](p.Sheet)
@[internal] def turn (s t : P.Sheet) : P.Sheet := ★(s-t)

theorem turn_bij (s) : Function.Bijective (P.turn s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  standardize; exact ⟨sub_right_injective, fun t => ⟨s-t,by simp⟩⟩


theorem cards :
    1 ≤ P.m ∧ (hcard P.Sheet : ℝˢ) = P.m^2 ∧ (hcard P.Word : ℝˢ) = P.m^2/2 := by
  standardize
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    EC.Job.Palette.word_card,EC.Grid.card]
  norm_num
  refine ⟨by exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos capture.m)),?_⟩
  rw [eq_div_iff (by norm_num),mul_comm]
  exact_mod_cast EC.Job.Palette.twice_count _

theorem rates :
    (1 ≺ₐ[R.b.v] R.η * P.m ^ 2) ∧
    (R.η * P.m ^ 2 ≺ₐ[R.b.v] 1 / R.η) ∧ S.r.Mod P.m := by
  unfold m; trop only [P.many,P.few]

theorem small : S.r.Mod (hcard P.Sheet) ∧ S.r.Mod (hcard P.Word) := by
  trop -triggers only [P.cards,P.rates]

instance : HFinite P.Word := by standardize; infer_instance
instance : HFinite P.Sheet := by standardize; infer_instance
instance : Nonempty P.Word := by standardize; infer_instance
instance : Nonempty P.Sheet := by standardize; infer_instance

instance : C.G.Small P.Word := ⟨inferInstance,by trop only [P.small]⟩
instance : C.G.Small P.Sheet := ⟨inferInstance,by trop only [P.small]⟩

def W := C.G.res (hcard P.Word)
def T := P.W / R.p

theorem W_pos : 0 < P.W := C.G.small_card_pos _
theorem T_pack : P.T = C.G.res (R.η * P.m^2) := by
  unfold T W p
  rw [←Scale.res_div (by trop [P.small]) (by trop) (by trop),P.cards.2.2]
  congr 1; field_simp [R.price.1.ne']


theorem T_good :
    0 < P.T ∧ 1 ≺ₐ[R.B] P.T ∧ P.T ≼ₐ[S.D.r] 1 ∧ P.T ≺ₐ[R.B] R.p := by
  rw [P.T_pack]; rtrop only [P.rates]

theorem W_half : P.W = C.G.res (hcard P.Sheet) / 2 := by
  unfold W; rw [P.cards.2.2,P.cards.2.1, Scale.res_div (by trop only [P.rates])
    (by trop) (by trop)]
  simp

open EC
section Half
variable {E : Env} {j : Job E} (p : j.Palette)

def reindex (b) : p.Word ≃ p.Half b :=
  Fintype.equivOfCardEq <| by rw [p.word_card,p.half_card]

private theorem sum_half (f : p.Sheet → ℝ) :
    (∑ q, f (reindex p false q).val) + (∑ q, f (reindex p true q).val) = ∑ s, f s := by
  have h b : (∑ q, f (reindex p b q).val) = ∑ s : p.Half b, f s.val :=
    (reindex p b).sum_comp (fun s => f s.val)
  rw [h,h]
  simpa [add_comm,Fintype.sum_sigma] using (Equiv.sigmaFiberEquiv p.half).sum_comp f


private theorem avg_half (f : p.Sheet → ℝ) :
    (∑ i, f i) / (Finset.univ (α := p.Sheet)).card =
      ((∑ i, f (reindex p false i).val) + ∑ i, f (reindex p true i).val)
        / (Finset.univ (α := p.Word)).card / (↑(2:ℕ):ℝ) := by
    rw [sum_half p f,Finset.card_univ,Finset.card_univ,Grid.card,p.word_card,
      ← p.twice_count]
    push_cast
    ring

end Half

@[internal] def wing (b : Bool) (q : P.Word) : P.Sheet :=
  ★[p := P.f]((reindex p b q).val)

theorem avg_wing (f : P.Sheet → C.G.R) (l : Legal f := by legal) :
    avg f = (avg (fun q => f (P.wing false q)) + avg (fun q => f (P.wing true q))) / 2 := by
  obtain ⟨g,h⟩ := l.approxRes
  have e :
      hexpect (HDist.unif _) g =
        (hexpect (HDist.unif _) (fun q => g (P.wing false q)) +
          hexpect (HDist.unif _) (fun q => g (P.wing true q))) / 2 := by
    standardize
    rw [FProb.eval_uniform,FProb.eval_uniform,FProb.eval_uniform,← add_div]
    convert! avg_half _ g
  xrtrop only [e,avg_approx (by legal) h,
    avg_approx (by legal) (fun q => h (P.wing false q)),
    avg_approx (by legal) (fun q => h (P.wing true q))]
