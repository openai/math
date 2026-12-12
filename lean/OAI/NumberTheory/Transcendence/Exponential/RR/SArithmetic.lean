module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SProgram
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height

/-!
# Arithmetic bounds for scalar programs

The same height estimates hold locally everywhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR

open Matrix MatrixApprox Arith
open Real (exp log)

namespace Sized

variable {ι : Type*} {x : ι → qbar} {a b : ℝ}

lemma nonneg (h : Sized x a) : 0 ≤ a :=
  (affineHeight_nonneg _).trans h.height

lemma mono (h : Sized x a) (hab : a ≤ b) : Sized x b where
  height := h.height.trans hab
  loc v i := (h.loc v i).trans (Real.exp_le_exp.mpr hab)

lemma completed (h : Sized x a) (p : Option Nat.Primes)
    (σ : qbar →+* completedAt p) (i : ι) : ‖σ (x i)‖ ≤ exp a := by
  rw [← Emb.cHom_ofCompleted _ σ, Emb.norm_cHom]
  exact h.loc _ _

lemma complex (h : Sized x a) (σ : qbar →+* ℂ) (i : ι) :
    ‖σ (x i)‖ ≤ exp a :=
  h.completed none σ i

lemma padic (h : Sized x a) {p : ℕ} [Fact p.Prime] (σ : qbar →+* ℂ_[p]) (i : ι) :
    ‖σ (x i)‖ ≤ exp a :=
  h.completed (some ⟨p, Fact.out⟩) σ i

lemma of_field (h : affineHeight x ≤ a) (hx : (Set.range x).Finite)
    (F : IntermediateField ℚ qbar) [NumberField F] (hF : ∀ i, x i ∈ F) :
    Sized x (Module.finrank ℚ F * a) := by
  have hd : (1:ℝ) ≤ Module.finrank ℚ F := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  refine ⟨h.trans (le_mul_of_one_le_left ((affineHeight_nonneg _).trans h) hd), fun v i => ?_⟩
  exact (v.abv_le_affineHeight hx i).trans (Real.exp_le_exp.mpr
    (mul_le_mul (Nat.cast_le.mpr (jointDegree_le_of_mem F hF)) h
      (affineHeight_nonneg _) (Nat.cast_nonneg _)))

end Sized

namespace S

structure Fee (f : Emb qbar → ℝ) (a : ℝ) : Prop where
  budget : Emb.Budget f a
  pointwise : ∀ v, f v ≤ a

variable {f g : Emb qbar → ℝ} {a b : ℝ} {ι : Type*} {x : ι → qbar}

lemma Fee.sized (h : Fee f a) (hx : ∀ v i, v.abv (x i) ≤ exp (f v)) :
    Sized x a where
  height := h.budget.aff hx
  loc v i := (hx v i).trans (Real.exp_le_exp.mpr (h.pointwise v))

lemma Fee.of_sized (h : Sized x a) (hx : (Set.range x).Finite) :
    ∃ f, Fee f a ∧ ∀ v i, v.abv (x i) ≤ exp (f v) :=
  ⟨_, ⟨(Emb.Budget.logsAff hx).mono h.height, fun v => v.logsAff_le h.nonneg (h.loc v)⟩,
    fun v => v.abv_le_exp_logsAff hx⟩

lemma Fee.arch (ha : 0 ≤ a) : Fee (fun v => v.arch a) a :=
  ⟨.arch ha, fun v => v.arch_le ha⟩

lemma Fee.mono (h : Fee f a) (hab : a ≤ b) : Fee f b :=
  ⟨h.budget.mono hab, fun v => (h.pointwise v).trans hab⟩

lemma Fee.add (h : Fee f a) (h' : Fee g b) : Fee (fun v => f v + g v) (a+b) :=
  ⟨h.budget.add h'.budget, fun v => add_le_add (h.pointwise v) (h'.pointwise v)⟩

variable {V W U X Y H : Type} {p : ℝ}

/-- A budget paying for a qbar matrix locally and in the mean. -/
def Bill (a : ℝ) (M : Matrix V W qbar) : Prop :=
  ∃ f, Fee f a ∧ ∀ v i j, v.abv (M i j) ≤ exp (f v)

/-- Also tracking field of definition. -/
structure Cash (K : Subfield qbar) (a : ℝ) (M : Matrix V W qbar) : Prop where
  bill : Bill a M
  mem : ∀ i j, M i j ∈ K

variable {A A' : Matrix V W qbar} {B : Matrix W U qbar} {K K' : Subfield qbar}

lemma Bill.sized (h : Bill a A) :
    Sized (fun p : _ × _ => A p.1 p.2) a :=
  let ⟨_, hf, hx⟩ := h
  hf.sized (fun v p => hx v p.1 p.2)

lemma Bill.mono (h : Bill a A) (hab : a ≤ b) : Bill b A :=
  h.imp fun _ hf => ⟨hf.1.mono hab, hf.2⟩

lemma Bill.mul [Fintype W] (h : Bill a A) (h' : Bill b B) (hW : Charge W p) :
    Bill (p+a+b) (A * B) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,h'⟩ := h'
  rw [add_assoc]
  refine ⟨_, (Fee.arch hW.nonneg).add (hf.add hg), fun v i j => ?_⟩
  rw [Matrix.mul_apply]
  exact (v.abv_sum_le (fun _ _ => v.abv_mul_le (h _ _ _) (h' _ _ _))).trans
    (Real.exp_le_exp.mpr (by rw [Finset.card_univ]; gcongr; exact v.arch_mono hW.log))

namespace Cash

lemma mono (h : Cash K a A) (hab : a ≤ b) : Cash K b A :=
  ⟨h.bill.mono hab, h.mem⟩

lemma enlarge (h : Cash K a A) (hK : K ≤ K') : Cash K' a A :=
  ⟨h.bill, fun i j => hK (h.mem i j)⟩

lemma sized (h : Cash K a A) :
    Sized (fun p : _ × _ => A p.1 p.2) a := h.bill.sized

lemma completed (h : Cash K a A) (p : Option Nat.Primes)
    (σ : qbar →+* completedAt p) : MatSmall a (A.map σ) :=
  fun i j => h.sized.completed p σ (i,j)

lemma mul [Fintype W] (h : Cash K a A) (h' : Cash K b B) (hW : Charge W p) :
    Cash K (p+a+b) (A * B) :=
  ⟨h.bill.mul h'.bill hW, fun i j => by
    rw [Matrix.mul_apply]
    exact sum_mem (fun _ _ => mul_mem (h.mem _ _) (h'.mem _ _))⟩

lemma add (h : Cash K a A) (h' : Cash K b A') :
    Cash K (1+a+b) (A + A') := by
  refine ⟨?_, fun i j => add_mem (h.mem ..) (h'.mem ..)⟩
  obtain ⟨f,hf,hx⟩ := h.bill
  obtain ⟨g,hg,hy⟩ := h'.bill
  rw [add_assoc]
  refine ⟨_, (Fee.arch zero_le_one).add (hf.add hg), fun v i j => ?_⟩
  rw [Matrix.add_apply]
  exact (v.abv_add_le (a := f v + g v)
    ((hx v i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.budget.nonneg v))))
    ((hy v i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.budget.nonneg v))))).trans
      (Real.exp_le_exp.mpr (by
        gcongr; apply v.arch_mono; linarith [Real.log_le_sub_one_of_pos zero_lt_two]))

lemma restrict (h : Cash K a A) {C : Matrix X Y qbar}
    (hC : ∀ i j, C i j = 0 ∨ ∃ x y, C i j = A x y) : Cash K a C := by
  obtain ⟨f,hf,hx⟩ := h.bill
  refine ⟨⟨f,hf,fun v i j => ?_⟩,fun i j => ?_⟩
  · rcases hC i j with he | ⟨x,y,he⟩
    · rw [he, map_zero]; positivity
    exact he ▸ hx v x y
  rcases hC i j with he | ⟨x,y,he⟩
  · rw [he]; exact zero_mem _
  · rw [he]; exact h.mem ..

lemma dup' (X : Type) [DecidableEq X] (h : Cash K a A) : Cash K a (dup X A) := by
  apply h.restrict
  rintro ⟨x,i⟩ ⟨y,j⟩
  by_cases he : x = y
  · right; exact ⟨i,j, by simp [dup,he]⟩
  · left; simp [dup,he,one_apply]

lemma of_numberField [Finite V] [Finite W] (F : IntermediateField ℚ qbar)
    [NumberField F] (h : SmallHeight a A) (hF : ∀ i j, A i j ∈ F) :
    Cash F.toSubfield (Module.finrank ℚ F * a) A :=
  ⟨let ⟨_,hf,hx⟩ := Fee.of_sized (Sized.of_field h.affineHeight_le
     (Set.finite_range _) F (fun _ => hF _ _)) (Set.finite_range _)
   ⟨_, hf, fun v i j => hx v (i,j)⟩,
   hF⟩

end Cash

variable {P R : ℝ} {c L m n : ℕ} {F : Port V H qbar}

lemma Light.arch [Fintype H] (h : Light K P R c F) (σ : qbar →+* ℂ) :
    LightArch P R c (F.map σ) where
  a i j n := by
    simp only [Port.map, map_apply, PowerSeries.coeff_map]
    let v : Emb qbar := ⟨none, σ⟩
    obtain ⟨_, -, hf, hv⟩ := h.a n
    exact (hv v (i,j) n le_rfl).trans (Real.exp_le_exp.mpr (hf v))
  b i j n := by
    simp only [Port.map, map_apply, PowerSeries.coeff_map]
    let v : Emb qbar := ⟨none, σ⟩
    obtain ⟨_, -, hf, hv⟩ := h.b n
    exact (hv v (i,j) n le_rfl).trans (Real.exp_le_exp.mpr (hf v))

lemma Light.rsp [Fintype H] (h : Light K P R c F) (hR : 1 ≤ R^c)
    (hH : Charge H P) (hp : P ≤ p) (hm : (m:ℝ) ≤ p) (hn : (n:ℝ) ≤ p) :
    Cash K (8*p*R^c) (F.rsp m n) := by
  constructor
  · have ha : Bill ((P+(m+n : ℕ))*R^c) (tail m n F.a) := by
      obtain ⟨_,hf,hg,hv⟩ := h.a (m+n)
      exact ⟨_,⟨hf,hg⟩, fun v i j => hv v (i.1, j.1) _ (by omega)⟩
    have hb : Bill ((P+n)*R^c) (jetMat n F.b) := by
      obtain ⟨_,hf,hg,hv⟩ := h.b n
      refine ⟨_,⟨hf,hg⟩, fun v i j => ?_⟩
      rw [jetMat_apply]; split
      · exact hv v (i.1, j.1) _ (by omega)
      · rw [map_zero]; positivity
    exact (ha.mul hb (hH.product (.fin hn))).mono
      (by rw [Nat.cast_add]; nlinarith [hH.nonneg])
  · rintro ⟨i,x⟩ ⟨j,y⟩
    rw [Port.rsp, mul_apply, Fintype.sum_prod_type_right]
    apply sum_mem
    intro t _
    simp only [jetMat_apply, tail, of_apply]
    split
    · exact h.field_mem ..
    · simp

namespace Program

structure Ready (K : Subfield qbar) (p : ℝ) (s : Program L m n qbar) : Prop where
  u : Cash K p s.u
  v : Cash K p s.v
  w : Cash K p s.w
  m_le : m ≤ p
  n_le : n ≤ p

variable {s : Program L m n qbar}

lemma Ready.mono (h : s.Ready K a) (hab : a ≤ b) : s.Ready K b :=
  ⟨h.u.mono hab, h.v.mono hab, h.w.mono hab, h.m_le.trans hab, h.n_le.trans hab⟩

lemma Ready.enlarge (h : s.Ready K a) (hK : K ≤ K') : s.Ready K' a :=
  ⟨h.u.enlarge hK, h.v.enlarge hK, h.w.enlarge hK, h.m_le, h.n_le⟩

lemma Ready.map (h : s.Ready K a) (p : Option Nat.Primes) (σ : qbar →+* completedAt p) :
    (s.map σ).Small a :=
  ⟨h.u.completed p σ, h.v.completed p σ, h.w.completed p σ⟩

lemma Ready.arch (h : s.Ready K a) (σ : qbar →+* ℂ) :
    (s.map σ).Small a := h.map none σ

lemma Ready.padic (h : s.Ready K a) {p : ℕ} [Fact p.Prime] (σ : qbar →+* ℂ_[p]) :
    (s.map σ).Small a := h.map (some ⟨p, Fact.out⟩) σ

lemma Ready.rewire (h : s.Ready K p)
    {m' n' : ℕ} {A : Matrix (Fin m) (Fin m') qbar} {B : Matrix (Fin n') (Fin n) qbar}
    (hA : Cash K b A) (hB : Cash K b B) (hm : (m':ℝ) ≤ b) (hn : (n':ℝ) ≤ b) :
    (s.rewire A B).Ready K (p+p+b) := by
  have hp := (Charge.fin h.m_le).nonneg
  have hb := (Charge.fin hm).nonneg
  exact ⟨h.u.mono (by linarith),
    h.v.mul hA (.fin h.m_le),
    (hB.mul h.w (.fin h.n_le)).mono (by linarith), by linarith, by linarith⟩

lemma Ready.run [Fintype V] [DecidableEq V] [Fintype H]
    (h : s.Ready K p) (hR : 1 ≤ R^c)
    (hV : Charge V P) (hH : Charge H P) (hp : P ≤ p) (hp' : 1 ≤ p)
    (hF : Light K P R c F) :
    Cash K (16*p*R^c) (s.run F) :=
  ((h.u.dup' V).add
    (((h.v.dup' V).mul (hF.rsp hR hH hp h.m_le h.n_le)
      (hV.product (.fin h.m_le))).mul (h.w.dup' V) (hV.product (.fin h.n_le)))).mono
    (by nlinarith)

end Program

end S
end OAI.NumberTheory.Transcendence.Exponential.RR
