module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.EngineRaw
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Book

/-! # Trimming to a binary book

The output format has powered target labels and catalyst wires. As
in P5 (see PadicLogarithms.Obs.Book), trim powered alphabets to binary alphabets
and locally duplicate legs for wires; relative Frobenius error
increases by at most a constant. This places us in the book format
required for mesh robustness on noisy tensors.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor Real
open scoped Classical

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine.Scene

open Robust

/-- Catalyst alphabet (same one used for each station's auxiliary wire). -/
structure Catalyst where
  C : Type
  [fin : Fintype C]
  [add : AddCommGroup C]
  binary (x : C) : x+x = 0

attribute [instance] Catalyst.fin Catalyst.add

/-- Round alphabet down to a binary one. -/
structure Round (p d : ℕ) where
  R : Type
  [fin : Fintype R]
  [add : AddCommGroup R]
  binary (x : R) : x + x = 0
  word : R ↪ (Fin p → Fin d)
  budget : (p : ℝ) * logb 2 d ≤ bits R + 1

attribute [instance] Round.fin Round.add

lemma exp_round (p d : ℕ) [NeZero d] :
    (2 : ℝ)^((p : ℝ) * logb 2 d) = (d : ℝ)^p := by
  have := NeZero.pos d
  rw [mul_comm, rpow_mul_natCast (by norm_num),
    rpow_logb (by norm_num) (by norm_num) (by positivity)]

lemma Round.card {p d} [NeZero d] (r : Round p d) :
    (d : ℝ)^p ≤ (Fintype.card r.R : ℝ) * 2 := by
  rw [← exp_round, ← rpow_bits, ← rpow_add_one (by norm_num)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) r.budget

lemma roundable (p d : ℕ) [NeZero d] : Nonempty (Round p d) := by
  let w := (p : ℝ) * logb 2 d
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _)
    (logb_nonneg (by norm_num) (by exact_mod_cast NeZero.pos d))
  obtain ⟨e⟩ : Nonempty ((Fin ⌊w⌋₊ → Fin 2) ↪ (Fin p → Fin d)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.floor_le hw)
    rw [rpow_natCast, exp_round] at h
    exact_mod_cast h
  refine ⟨{ R := _, binary := ?_, word := e, budget := ?_ }⟩
  · intro x
    funext j
    exact (show ∀ i : Fin 2, i+i=0 by decide) _
  · rw [bits_fun]
    simpa [bits] using (Nat.lt_floor_add_one w).le

variable (c : Scene) (K : Catalyst)

def rBin : Round c.p c.r := (roundable ..).some
def dBin : Round c.p c.d := (roundable ..).some

abbrev Cable := Fin c.k → K.C × K.C
abbrev Full := c.Tape × c.Cable K

def cables : Layout Plane (c.Cable K) :=
  Layout.pi fun j => Layout.wire (c.u false j) (c.u true j) _

def full : Layout Plane (c.Full K) := c.tape.prod (c.cables K)

def idOn : c.Cable K → ℂ := tpi fun _ => wire _ _

def toll : ℝ := ∑ j, dist (c.u false j) (c.u true j) * bits K.C

abbrev Page := Option (Option (Fin c.k))

def label : c.Page → Label
  | none => { A := c.rBin.R, x := c.a, y := c.b, z := c.y }
  | some none => { A := c.dBin.R, x := c.a, y := c.b, z := c.b }
  | some (some j) =>
    { A := K.C, x := c.u false j, y := c.u true j, z := c.u true j }

def book : Book where
  I := c.Page
  lab := c.label K

lemma width_full : Width (c.full K).supp 100 :=
  c.width.subset (c.cover_prod c.tape_supp ((Layout.supp_pi ..).trans
    (Set.iUnion_subset fun j =>
      c.cover_prod (c.covered (c.hu _ j)) (c.covered (c.hu _ j)))))

lemma width_book : Width (c.book K).layout.supp 100 := by
  refine c.width.subset ((Layout.supp_pi ..).trans (Set.iUnion_subset ?_))
  rintro (_|(_|j))
  · exact c.cover_prod (c.covered c.ha) (c.cover_prod (c.covered c.hb) (c.covered c.hy))
  · exact c.cover_prod (c.covered c.ha) (c.cover_prod (c.covered c.hb) (c.covered c.hb))
  · exact c.cover_prod (c.covered (c.hu _ j))
      (c.cover_prod (c.covered (c.hu _ j)) (c.covered (c.hu _ j)))

lemma binary_book (i : (c.book K).I) (x : ((c.book K).lab i).A) : x+x = 0 := by
  rcases i with (_|(_|j))
  · exact c.rBin.binary x
  · exact c.dBin.binary x
  · exact K.binary x

lemma book_cost :
    c.p * c.target + c.toll K ≤ (c.book K).cost + 20 := by
  change _ ≤ (∑ i : c.Page, (c.label K i).cost) + _
  have eq (x y : Plane) : perim3 x y y = dist x y := by
    rw [perim3, dist_self, dist_comm y x]; ring
  rw [target, toll, Fintype.sum_option, Fintype.sum_option]
  simp only [label, Label.cost, eq]
  have hr := mul_le_mul_of_nonneg_left c.rBin.budget
    (show 0 ≤ perim3 c.a c.b c.y by unfold perim3; positivity)
  have hd := mul_le_mul_of_nonneg_left c.dBin.budget
    (dist_nonneg (x := c.a) (y := c.b))
  linarith only [hr, hd, c.tri, c.dst]

lemma target_nonneg : 0 ≤ c.target := by
  have hr := logb_nonneg (by norm_num : (1:ℝ)<2)
    (show 1 ≤ (c.r : ℝ) by exact_mod_cast c.r_pos)
  have hd := logb_nonneg (by norm_num : (1:ℝ)<2)
    (show 1 ≤ (c.d : ℝ) by exact_mod_cast c.d_pos)
  unfold target perim3
  positivity

def fetch (x : (c.book K).Index) : c.Full K :=
  (fun l =>
    ((c.rBin.word (x none).1 l, c.dBin.word (x (some none)).1 l),
     (c.rBin.word (x none).2.1 l, c.dBin.word (x (some none)).2.1 l),
      c.rBin.word (x none).2.2 l),
   fun j => ((x (some (some j))).1, (x (some (some j))).2.1))

def valid (x : (c.book K).Index) : Prop :=
  ∀ j, (x (some j)).2.1 = (x (some j)).2.2

def trim {S : Type} [Zero S] (Z : c.Full K → S) (x : (c.book K).Index) : S :=
  if c.valid K x then Z (c.fetch K x) else 0

lemma fetch_local : (c.book K).layout.Local (c.full K) (c.fetch K) := by
  intro s x y h
  refine ⟨fun l => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, fun j =>
    ⟨(h (some (some j))).1, (h (some (some j))).2.1⟩⟩
  · simp only [fetch, (h none).1 e, (h (some none)).1 e]
  · simp only [fetch, (h none).2.1 e, (h (some none)).2.1 e]
  · simp only [fetch, (h none).2.2 e]

set_option backward.isDefEq.respectTransparency false in
lemma trim_tp {Z : c.Full K → ℂ} {w : ℝ} (h : TP (c.full K) Z w) :
    TP (c.book K).layout (c.trim K Z) w := by
  let m (j : Option (Fin c.k)) (x : (c.book K).Index) : ℂ :=
    if (x (some j)).2.1 = (x (some j)).2.2 then 1 else 0
  have hm (j) : (c.book K).layout.At (c.label K (some j)).y (m j) := by
    intro x y e
    unfold m
    rw [(e _).2.1 rfl, (e _).2.2 (by cases j <;> rfl)]
  have h' := (TP.prod (s := Finset.univ) (fun j _ => (hm j).tp)).mul
    (h.pull (c.fetch_local K))
  exact (h'.mono (by simp)).congr (by simp [m, Finset.prod_boole, trim, valid])

set_option backward.isDefEq.respectTransparency false in
lemma trim_tensor :
    c.trim K (tmul (tpow c.Y c.p) (c.idOn K)) = (c.book K).tensor := by
  funext x
  simp only [trim, valid, tmul_apply, fetch, Y, delta, idOn, wire,
    Book.tensor, tpi_apply, Label.tensor, triple, Finset.prod_boole]
  erw [@Finset.prod_boole]
  simp only [ite_mul, one_mul, zero_mul, ← ite_and, Prod.mk.injEq,
    Finset.mem_univ, forall_const]
  refine @if_congr _ _ _ ?_ ?_ _ _ _ _ ?_ rfl rfl
  constructor
  · rintro ⟨v,h,k⟩ (_|(_|j))
    · exact ⟨c.rBin.word.injective (funext fun l => (h l).1.1),
        c.rBin.word.injective (funext fun l => (h l).2)⟩
    · have e := c.dBin.word.injective (funext fun l => (h l).1.2)
      exact ⟨e, e.trans (v _)⟩
    · exact ⟨k j, (k j).trans (v _)⟩
  · intro h
    exact ⟨fun j => (h _).1.symm.trans (h _).2, fun l =>
      ⟨⟨by rw [(h _).1], by rw [(h _).1]⟩, by rw [(h _).2]⟩,
      fun j => (h _).1⟩

set_option backward.isDefEq.respectTransparency false in
lemma fetch_inj : Set.InjOn (c.fetch K) {x | c.valid K x} := by
  rintro x (hx : c.valid K x) y (hy : c.valid K y) h
  simp only [fetch, funext_iff, Prod.mk.injEq] at h
  funext i
  rcases i with (_|(_|j))
  · exact Prod.ext
      (c.rBin.word.injective (funext fun l => (h.1 l).1.1))
      (Prod.ext (c.rBin.word.injective (funext fun l => (h.1 l).2.1.1))
        (c.rBin.word.injective (funext fun l => (h.1 l).2.2)))
  · have e := c.dBin.word.injective (funext fun l => (h.1 l).2.1.2)
    exact Prod.ext
      (c.dBin.word.injective (funext fun l => (h.1 l).1.2))
      (Prod.ext e ((hx _).symm.trans (e.trans (hy _))))
  · exact Prod.ext (h.2 j).1 (Prod.ext (h.2 j).2
      ((hx _).symm.trans ((h.2 j).2.trans (hy _))))

lemma trim_sub (Z Z' : c.Full K → ℂ) :
    c.trim K (Z - Z') = c.trim K Z - c.trim K Z' := by
  funext x
  by_cases h : c.valid K x <;> simp [trim, h]

section
variable {I J : Type} [Fintype I] [Fintype J]

lemma fpos (Z : I → ℂ) : 0 ≤ frob Z := PadicLogarithms.Obs.fpos Z

lemma fsq (Z : I → ℂ) : frob Z ^ 2 = ∑ i, ‖Z i‖ ^ 2 := PadicLogarithms.Obs.fsq Z

lemma fmul (Z : I → ℂ) (Z' : J → ℂ) :
    frob (tmul Z Z') = frob Z * frob Z' := by
  rw [frob, frob, frob, ← sqrt_mul (by positivity)]
  simp [Fintype.sum_prod_type, mul_pow, Finset.sum_mul, ← Finset.mul_sum]

end

lemma trim_sum_sq (Z : c.Full K → ℂ) :
    ∑ x, ‖c.trim K Z x‖ ^ 2 ≤ ∑ i, ‖Z i‖ ^ 2 := by
  let s := Finset.univ.filter (c.valid K)
  calc
    _ = ∑ i ∈ s.image (c.fetch K), ‖Z i‖ ^ 2 := by
      rw [Finset.sum_image]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases h : c.valid K x <;> simp [trim, h]
      · exact (c.fetch_inj K).mono (fun _ hx => (Finset.mem_filter.mp hx).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intros; positivity)

lemma trim_frob (Z : c.Full K → ℂ) : frob (c.trim K Z) ≤ frob Z :=
  sqrt_le_sqrt (c.trim_sum_sq K Z)

lemma Y_sq : frob c.Y ^ 2 = (c.r : ℝ) * c.d := by
  simp [fsq, Fintype.sum_prod_type, Y, delta,
    apply_ite (fun x : ℂ => ‖x‖^2), ite_and, Finset.sum_ite_irrel]

lemma idOn_sq :
    frob (c.idOn K) ^ 2 = (Fintype.card K.C : ℝ) ^ c.k := by
  simp only [fsq, idOn, tpi_apply, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun _ : Fin c.k => fun x => ‖wire K.C ℂ x‖^2)]
  simp_rw [Fintype.sum_prod_type]
  simp [wire, apply_ite (fun x : ℂ => ‖x‖^2)]

lemma book_sq :
    frob (c.book K).tensor ^ 2 =
      (Fintype.card c.rBin.R : ℝ) * Fintype.card c.dBin.R * (Fintype.card K.C : ℝ)^c.k := by
  rw [show frob _ ^ 2 = _ from PadicLogarithms.Obs.book_norm (c.book K)]
  change (∏ i : c.Page, (Fintype.card (c.label K i).A : ℝ)) = _
  rw [Fintype.prod_option, Fintype.prod_option, mul_assoc]
  change _ * (_ * (∏ _ : Fin c.k, (Fintype.card K.C : ℝ))) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

lemma lower_book :
    (Fintype.card K.C : ℝ)^c.k ≤ ∑ x, ‖(c.book K).tensor x‖^2 := by
  rw [← fsq, c.book_sq]
  apply le_mul_of_one_le_left (by positivity)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast Fintype.card_pos)

lemma frob_ratio :
    frob c.Y ^ c.p * frob (c.idOn K) ≤ 2 * frob (c.book K).tensor := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (fpos _))
  rw [mul_pow, pow_right_comm, c.Y_sq, mul_pow, c.idOn_sq,
    mul_pow (2 : ℝ), c.book_sq]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul c.rBin.card c.dBin.card
    (by positivity) (by positivity)) (by positivity)).trans (le_of_eq (by ring))

lemma trim_target {Z : c.Target → ℂ}
    (h : frob (Z - c.Y) ≤ 1 / c.N ^ 200 * frob c.Y) :
    frob (c.trim K (tmul (tpow Z c.p) (c.idOn K)) - (c.book K).tensor) ≤
      frob (c.book K).tensor / 8 := by
  conv_lhs => rw [← c.trim_tensor, ← c.trim_sub]
  refine (c.trim_frob K _).trans ?_
  rw [show tmul (tpow Z c.p) _ - _ =
    tmul (tpow Z c.p - tpow c.Y c.p) (c.idOn K) by funext; simp [sub_mul]]
  rw [fmul]
  have hp : 2 * c.p * (1 / c.N ^ 200 : ℝ) ≤ 1 / 16 := by
    rw [mul_one_div, c.cast_p, div_le_div_iff₀ (pow_pos c.pos _) (by norm_num)]
    linarith only [c.absorb (x := 32) (by norm_num) (show 30 < 200 by decide)]
  have he : 0 ≤ 1 / c.N ^ 200 := one_div_nonneg.mpr (pow_nonneg c.pos.le _)
  calc
    _ ≤ (1/16 * frob c.Y ^ c.p) * frob (c.idOn K) := by
      refine mul_le_mul_of_nonneg_right ?_ (fpos _)
      exact (PadicLogarithms.Obs.fpow_error _ _ he h _ (hp.trans (by norm_num))).trans
        (mul_le_mul_of_nonneg_right hp (pow_nonneg (fpos _) _))
    _ ≤ _ := by linarith only [c.frob_ratio K]

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine.Scene
