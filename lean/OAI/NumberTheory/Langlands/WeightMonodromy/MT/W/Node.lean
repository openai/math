module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Enlarge
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps

/-!
# Big stages

`big p` means eventually as precision tends to infinity and then sample
at each precision grows. An `Edge` is an extension of both parameters.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
open Filter

structure Node (p : ℕ) [Fact p.Prime] where
  n : ℕ
  s : Sample p n

def big (p : ℕ) [Fact p.Prime] : Filter (Node p) :=
  atTop.bind fun n => atTop.map (Node.mk n)

variable {p : ℕ} [Fact p.Prime]

instance : (big p).NeBot := by
  refine ⟨fun e => ?_⟩
  have h : ∀ᶠ _ in big p, False := by simp [e]
  obtain ⟨n,h⟩ := (eventually_bind.mp h).exists
  obtain ⟨_,h⟩ := (eventually_map.mp h).exists
  exact h

lemma ev_depth (k : ℕ) : ∀ᶠ A in big p, k ≤ A.n :=
  (eventually_ge_atTop k).mono fun _ h => Eventually.of_forall fun _ => h

lemma ev_width (w : ℝ) : ∀ᶠ A in big p, w ≤ A.s.width := by
  refine eventually_bind.mpr (Eventually.of_forall fun n => eventually_map.mpr ?_)
  obtain ⟨D,h,-⟩ := Sample.large (p := p) (n := n) w Set.finite_empty
  exact (eventually_ge_atTop D).mono fun _ k => h.trans (Sample.width_mono k)

lemma ev_mem (x : Whole p) : ∀ᶠ A in big p, ∃ a, Ball.proj p A.n x = A.s.embed a := by
  refine eventually_bind.mpr (Eventually.of_forall fun n => eventually_map.mpr ?_)
  obtain ⟨D,h⟩ := Sample.exists_cover (Set.finite_singleton (Ball.proj p n x))
  filter_upwards [eventually_ge_atTop D] with C hC
  obtain ⟨a,ha⟩ := (C.mem_iff _).mp (hC (h _ rfl))
  exact ⟨a,ha.symm⟩

lemma logp (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))

lemma ev_budget (m : ℝ) : ∀ᶠ A in big p, m ≤ depthBudget p A.n := by
  obtain ⟨k,h⟩ := exists_nat_gt (m / Real.log p)
  exact (ev_depth k).mono fun _ e => (div_le_iff₀ (logp p)).mp (h.le.trans (Nat.cast_le.mpr e))


lemma ev_fit {f} (hf : Frame f) : ∀ᶠ A in big p, OFit .base A.s f := by
  obtain ⟨a,b,h⟩ := hf.support
  obtain ⟨m,-,hm⟩ := hf.energy_bound
  filter_upwards [ev_width (b-a),ev_budget m] with A u v
  exact ⟨hf,⟨_,narrow_Icc u,h⟩,fun _ => hm.enlarge v⟩

structure Edge (A D : Node p) : Prop where
  le : A.n ≤ D.n
  incl : A.s ≤ D.s.down le

lemma ev_edge (A : Node p) : ∀ᶠ D in big p, Edge A D := by
  refine eventually_bind.mpr ?_
  filter_upwards [eventually_ge_atTop A.n] with n hn
  obtain ⟨C,h⟩ := Sample.exists_pre hn A.s
  exact eventually_map.mpr ((eventually_ge_atTop C).mono fun _ u =>
    ⟨hn,h.trans (Sample.down_mono hn u)⟩)

namespace Edge

variable {A D E : Node p}

lemma refl (A : Node p) : Edge A A := ⟨le_rfl,by simp⟩

lemma trans (e : Edge A D) (e' : Edge D E) : Edge A E :=
  ⟨e.le.trans e'.le, e.incl.trans (by simpa using Sample.down_mono e.le e'.incl)⟩

variable (e : Edge A D)

include e in
lemma width : A.s.width ≤ D.s.width := by simpa using Sample.width_mono e.incl

include e in
lemma fit {f} (hf : OFit .base A.s f) : OFit .base D.s f :=
  hf.mono e.width (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.le) (logp p).le)

def Rel (x : A.s) (y : D.s) : Prop :=
  A.s.embed x = Ball.reduce p e.le (D.s.embed y)

def SRel {l} (x : Stack p l A.s) (y : Stack p l D.s) : Prop :=
  ∀ i, e.Rel (x.coeff i) (y.coeff i)

def red := (Ball.reduce p e.le).comp D.s.embed

lemma stack_iff {l} (x : Stack p l A.s) (y : Stack p l D.s) :
    e.SRel x y ↔ Stack.map p l A.s.embed x = Stack.map p l e.red y := by
  simp only [Stack.ext_iff,Stack.coeff_map]
  rfl

lemma rel_zero : e.Rel 0 0 := by simp [Rel]
lemma srel_zero (l) : e.SRel (0 : Stack p l _) 0 := by simp [stack_iff]

lemma lift0 : ∃ f : A.s → D.s, f 0 = 0 ∧ ∀ x, e.Rel x (f x) := by
  classical
  choose g hg using fun x : A.s =>
    (D.s.mem_down _ _).mp (e.incl (A.s.mem x))
  refine ⟨fun x => if x = 0 then 0 else g x, ite_eq_left rfl,fun x => ?_⟩
  dsimp
  split
  · subst x; exact e.rel_zero
  · exact (hg x).symm

lemma lift (l) : ∃ f : Stack p l A.s → Stack p l D.s, ∀ x : Stack p l A.s, e.SRel x (f x) := by
  obtain ⟨g,-,h⟩ := e.lift0
  exact ⟨fun x => Stack.mk p (fun i => g (x.coeff i)), fun x i => by simpa using h (x.coeff i)⟩

variable {e} {l : ℕ} {x x' : Stack p l A.s} {y y' : Stack p l D.s}

lemma SRel.add (h : e.SRel x y) (k : e.SRel x' y') :
    e.SRel (x + x') (y + y') := by
  rw [stack_iff] at *
  rw [map_add,map_add,h,k]

lemma SRel.sub (h : e.SRel x y) (k : e.SRel x' y') :
    e.SRel (x - x') (y - y') := by
  rw [stack_iff] at *
  rw [map_sub,map_sub,h,k]

lemma SRel.mul (h : e.SRel x y) (k : e.SRel x' y') :
    e.SRel (x * x') (y * y') := by
  rw [stack_iff] at *
  rw [map_mul,map_mul,h,k]

lemma Rel.trans {e' : Edge D E} {a b c} (h : e.Rel a b) (k : e'.Rel b c) :
    (e.trans e').Rel a c := by
  rw [Rel,h,k,Ball.reduce_reduce]

lemma SRel.trans {e' : Edge D E} {z} (h : e.SRel x y) (k : e'.SRel y z) :
    (e.trans e').SRel x z := fun i => (h i).trans (k i)

end Edge
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
