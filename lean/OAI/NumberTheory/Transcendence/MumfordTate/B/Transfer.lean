module

public import OAI.NumberTheory.Transcendence.Compiler.Slots.Falters
public import OAI.NumberTheory.Transcendence.Curves.RCost.Supply

import OAI.NumberTheory.Transcendence.Compiler.Slots.Packing
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

/-!
# Sensor transfer for arithmetic packets

Section B, paper 1. Transfer across two archimedean gauges of one
arithmetic model. No quantitative inputs on the good gauge. This file
does not need to know anything about jets or sheets. All costs are in
natural logs.

For the purpose of this argument the model is a polynomial family of
gates with low height, with two (at most) archimedean conjugations
relevant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Compiler Tensor.Sensor Compiler.Slots MatrixApprox Curves
open Fintype (card)

abbrev Family (C B A W : Type) := (ℕ → ℂ) → Matrix (C × B) (A × W) ℂ

variable {l c : ℝ}
  {A W C B : Type} [Fintype A] [Fintype W] [Fintype C] [Fintype B]

section
variable (g : Game l c) (copies : ℕ)

/-- Some stack survives. -/
def Hot (r : ℝ) (T : Family C B A W) : Prop :=
  ∃ a : Fin copies → ℕ → ℂ, ¬ g.lost 0 r (stack fun i => T (a i))

/-- All stacks on the unit polydisc fall close to defeated. -/
def Cold (r P : ℝ) (T : Family C B A W) : Prop :=
  ∀ a : Fin copies → ℕ → ℂ, (∀ i j, ‖a i j‖ ≤ 1) →
    Falters g 1 r P (stack fun i => T (a i))

end

variable {g : Game l c} {n : ℕ} {r s d P Q H : ℝ}

section
variable {D Y : Type}

theorem stackWire_small {M : Fin n → Matrix D Y ℂ} (h : ∀ i, MatSmall H (M i)) :
    MatSmall H (stackWire M) := by
  intro i j
  rw [stackWire_apply]
  split
  · exact h _ _ _
  · rw [norm_zero]; exact (Real.exp_pos _).le

theorem stack_perturb {T U : Fin n → Matrix (C × B) (A × W) ℂ}
    (h : ∀ i, LowRank d (T i - U i)) :
    LowRank (n * d) (stack T - stack U) := by
  have hr := LowRank.stack h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  convert hr using 1
  ext
  simp [stack_apply]
  split <;> simp

variable [Fintype D] [Fintype Y] {T : Family C B A W} {U : Family D B Y W}

/-- Hot propagates backwards along arbitrary state warps up to rank. -/
theorem Hot.pull (h : Hot g n r U)
    (rep : ∀ a, ∃ L R, LowRank d (U a - warp L R (T a))) (hr : r + n * d ≤ s) :
    Hot g n s T := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a, fun h => ha ?_⟩
  choose L R hLR using (fun i => rep (a i))
  have hlow := stack_perturb hLR
  rw [stack_warp] at hlow
  have hd := (h.warp (stackWire L) (stackWire R)).add_rank hlow hr
  rwa [add_sub_cancel] at hd

theorem Hot.pull_exact (h : Hot g n r U)
    (rep : ∀ a, ∃ L R, U a = warp L R (T a)) :
    Hot g n r T := by
  refine h.pull (d := 0) (fun a => ?_) (by simp)
  obtain ⟨L,R,hLR⟩ := rep a
  exact ⟨L,R, by rw [hLR, sub_self]; exact LowRank.zero⟩

/-- Cold propagates forwards along controlled state warps up to rank. -/
theorem Cold.push (h : Cold g n r P T)
    (rep : ∀ a, ∃ L R, MatSmall H L ∧ MatSmall H R ∧ LowRank d (U a - warp L R (T a)))
    (hr : s + n * d ≤ r)
    {K : ℝ}
    (hC : Real.log (n * (card C : ℝ)) ≤ K)
    (hA : Real.log (n * (card A : ℝ)) ≤ K)
    (hQ : Q + 2*H + 2*K ≤ P) :
    Cold g n s Q U := by
  intro a ha
  choose L R hL hR hLR using (fun i => rep (a i))
  have hlow := stack_perturb hLR
  rw [stack_warp] at hlow
  refine ((h a ha).warp (stackWire_small hL) (stackWire_small hR) ?_).via_rank hlow hr
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end

/-! ## Polynomial stacks and step -/

open MvPolynomial

abbrev GatePoly (C B A W : Type) :=
  Matrix (C × B) (A × W) (MvPolynomial ℕ qbar)

variable (T : GatePoly C B A W)

def atEmb (σ : qbar →+* ℂ) : Family C B A W :=
  fun a => T.map (eval₂Hom σ a)

abbrev here := atEmb T (algebraMap qbar ℂ)

def copies (n : ℕ) :=
  stack fun i : Fin n => T.map (rename (Prod.mk i))

omit [Fintype C] [Fintype B] [Fintype A] [Fintype W] in
theorem eval_copies {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (a : Fin n × ℕ → K) :
    (copies T n).map (eval₂Hom σ a) =
      stack fun i => T.map (eval₂Hom σ (Function.curry a i)) := by
  rw [copies, map_stack _ (map_zero _)]
  exact congrArg stack (funext fun i => Matrix.ext fun _ _ => eval₂Hom_rename ..)

open scoped ComplexConjugate

private def positive (σ : qbar →+* ℂ) : Prop :=
  ∀ i : qbar, (i:ℂ) = Complex.I → σ i = Complex.I

private lemma conj_positive {σ : qbar →+* ℂ} (h : ¬ positive σ) :
    positive ((starRingEnd ℂ).comp σ) := by
  intro i hi
  have hn : σ i ≠ Complex.I := fun e => h fun j hj =>
    show σ j = Complex.I from (show i = j from Subtype.ext (hi.trans hj.symm)) ▸ e
  have hi₂ : i ^ 2 = -1 := Subtype.ext (by
    change (i:ℂ) ^ 2 = -1
    rw [hi, Complex.I_sq])
  have he : (σ i)^2 = Complex.I^2 := by rw [← map_pow, hi₂, map_neg, map_one, Complex.I_sq]
  rw [RingHom.comp_apply, (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hn]
  simp

theorem Cold.persistent {T : GatePoly C B A W}
    (h : Cold g n r P (here T)) (height : RCost.LowHeight T H)
    (σ : qbar →+* ℂ) : Cold g n r P (atEmb T σ) := by
  by_cases hp : positive σ
  · rw [show atEmb T σ = here T from funext (height.2 σ hp)]
    exact h
  intro a ha
  have eq := height.2 _ (conj_positive hp)
  let Tσ := stack fun i => atEmb T σ (a i)
  have hconj : Tσ.map conj = stack fun i => here T (conj ∘ a i) := by
    unfold Tσ
    rw [map_stack _ (map_zero _)]
    refine congrArg stack (funext fun i => ?_)
    exact (Matrix.ext (fun s t => map_eval₂Hom σ (a i) conj (T s t))).trans (eq _)
  have hf : Falters g 1 r P (Tσ.map conj) := hconj.symm ▸ h _ (by simpa using ha)
  have hf' := hf.map conj Complex.norm_conj
  have hcc : (Tσ.map conj).map conj = Tσ := Matrix.ext fun _ _ => Complex.conj_conj _
  rw [hcc] at hf'; exact hf'

open Arith

/-- The low-height model cannot have both behaviors. -/
theorem transfer (height : RCost.LowHeight T H)
    (hot : Hot g n r (here T))
    (cold : Cold g n r P (here T))
    (hc : 0 ≤ c) (hp : 0 ≤ P) (cost : c * (l + H) ≤ P) :
    False := by
  obtain ⟨h,hl,hm,hn,hs⟩ := height.1
  obtain ⟨a,ha⟩ := hot
  apply ha
  rw [← show (copies T n).map (eval₂Hom (algebraMap qbar ℂ) (Function.uncurry a)) =
    stack fun i => here T (a i) from eval_copies ..]
  refine g.step_poly (p := ⟨Fin n × A, W, Fin n × C, B⟩) (r := r) (copies T n) h
    (fun v => v.arch P) le_rfl zero_le_one le_rfl hl (Emb.light_arch _) hn
    (fun v => v.arch_nonneg hp) ?_ ?_ ?_ (algebraMap qbar ℂ) (Function.uncurry a)
  · rw [Emb.mean_arch, sub_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hc).trans cost
  · intro v x hx
    rw [eval_copies]
    exact MatSmall.stack fun i => hs v _ (fun j => hx (i,j))
  · rintro ⟨(_ | p),σ⟩ hv
    · intro x hx
      rw [eval_copies]
      exact cold.persistent height σ _ fun i j => hx (i,j)
    · exact False.elim (lt_irrefl (0:ℝ) hv)

/-! ## Channels for archimedean gauges -/

variable {D Y : Type} [Fintype D] [Fintype Y] {K : ℝ}

section

variable (gin : Matrix A A ℂ) (gout : Matrix C C ℂ)

/-- In physical coordinates via given gauges, the gate is obtained from
`f` at bounded cost. We phrase this without needing a nonsingularity
assumption. -/
def Drops (K : ℝ)
    (t : Matrix (C × B) (A × W) ℂ) (f : Matrix (D × B) (Y × W) ℂ) : Prop :=
  ∃ (L : Matrix C D ℂ) (R : Matrix Y A ℂ),
    MatSmall K L ∧ MatSmall K R ∧
    ∀ b w, gout * cut b w t = L * cut b w f * R * gin

/-- An archimedean conflict witness at precision P and size K. -/
structure Facing (g : Game l c) (n : ℕ) (fee P K : ℝ)
    (raw : Family C B A W) : Prop where
  sizeOut : Real.log (card C) ≤ K
  sizeIn : Real.log (card A) ≤ K
  hot : Hot g n fee raw
  term : ∃ (D Y : Type) (_ : Fintype D) (_ : Fintype Y),
    Real.log (n * (card D : ℝ)) ≤ K ∧ Real.log (n * (card Y : ℝ)) ≤ K ∧
    ∃ f : Family D B Y W, Cold g n (4 * fee) P f ∧
      ∀ a, Drops gin gout K (raw a) (f a)

/-- Arithmetic proxy of low height, with rank tolerance d and size H. -/
def Backed (d H : ℝ) (raw : Family C B A W) : Prop :=
  ∃ T : GatePoly C B A W, RCost.LowHeight T H ∧
    (∀ a, ∃ U W', MatSmall H (gin * U) ∧ MatSmall H W' ∧
      LowRank d (here T a - warp (W' * gout) U (raw a))) ∧
    (∀ a, ∃ L R, LowRank d (raw a - warp L R (here T a)))

variable {gin gout}

/-- Contradiction after paying rank and precision (with a little leeway). -/
theorem Facing.clash {raw : Family C B A W} {fee : ℝ}
    (h : Facing gin gout g n fee P K raw)
    (ha : Backed gin gout d H raw)
    (hl : 0 ≤ l) (hc : 0 ≤ c) (hfee : 0 ≤ fee) (hh : 0 ≤ H)
    (hrank : n * d ≤ fee)
    (hprec : c * (l + H) + 2*H + 6*K ≤ P) : False := by
  obtain ⟨T,height,hf,hr⟩ := ha
  obtain ⟨D,Y,_,_,hD,hY,f,hcold,hd⟩ := h.term
  refine transfer T height (h.hot.pull (s := 2 * fee) hr (by linarith)) ?_ hc ?_ le_rfl
  swap
  · exact mul_nonneg hc (add_nonneg hl hh)
  refine hcold.push (H := H + 2*K) (d := d) ?_ (by linarith) hD hY (by linarith)
  intro a
  obtain ⟨U,V,hU,hV,hT⟩ := hf a
  obtain ⟨L,R,hL,hR,hLR⟩ := hd a
  have e : warp (V * gout) U (raw a) = warp (V * L) (R * (gin * U)) (f a) := by
    refine eq_of_cut_eq fun b w => ?_
    rw [cut_warp, cut_warp, Matrix.mul_assoc V gout, hLR]
    simp only [Matrix.mul_assoc]
  rw [e] at hT
  exact ⟨_,_, (hV.mul hL).mono (by linarith [h.sizeOut]),
    (hR.mul hU).mono (by linarith [h.sizeIn]), hT⟩

omit [Fintype W] [Fintype B] in
/-- Physical gauge transit for a restriction through commuting wires. -/
theorem Drops.of_warp
    {t : Matrix (C × B) (A × W) ℂ}
    {u f : Matrix (D × B) (Y × W) ℂ}
    {L : Matrix C D ℂ} {R : Matrix Y A ℂ}
    {jin : Matrix Y Y ℂ} {jout : Matrix D D ℂ}
    (hL : MatSmall K L) (hR : MatSmall K R)
    (raw : t = warp L R u)
    (phys : ∀ b w, jout * cut b w u = cut b w f * jin)
    (commL : gout * L = L * jout)
    (commR : jin * R = R * gin) :
    Drops gin gout K t f := by
  refine ⟨L,R,hL,hR,fun b w => ?_⟩
  rw [raw, cut_warp]
  simp only [← Matrix.mul_assoc]
  rw [commL, Matrix.mul_assoc L, phys]
  simp only [Matrix.mul_assoc, commR]

end

section

open scoped PowerSeries

variable {line : Line ℚ} {cv : Cover line}
  {S : Type} [Fintype S] [DecidableEq S] {st mem : ℕ → Type}
  [∀ i, Fintype (st i)] [∀ i, DecidableEq (st i)]
  [∀ i, Fintype (mem i)] [∀ i, DecidableEq (mem i)]

theorem Backed.of_supply
    {x : ℂ} {fr : cv.Frame S} {e : S ≃ cv.Fiber (algebraMap ℚ ℂ) x}
    {t : L.Tape ℂ} {m stages len : ℕ}
    {f : Fin len → L.Steps (RCost.Slots S st) mem ℚ⟦X⟧}
    (h : ∃ a, RCost.GoodCmp fr e t m stages d H f a ∧ RCost.LowHeight a H) :
    Backed (RCost.physical fr e m) (RCost.physical fr e m) d H
      (fun p => t.gate m stages (RCost.stations f p)) := by
  obtain ⟨a,hcmp,hl⟩ := h
  refine ⟨a,hl,fun p => ?_,fun p => ?_⟩
  · obtain ⟨U,_,V,hU,rfl,hV,hr⟩ := (hcmp p).1
    exact ⟨U,V,hU,hV, by rw [warp_eq_kron]; exact hr⟩
  · obtain ⟨R,L,h⟩ := (hcmp p).2
    exact ⟨L,R, by rw [warp_eq_kron]; exact h⟩

end

end OAI.NumberTheory.Transcendence.MumfordTate.B
