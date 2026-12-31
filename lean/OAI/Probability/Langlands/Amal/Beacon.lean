module

public import OAI.Probability.Langlands.Amal.Probe
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Composable probes
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac
open Slots Alg Filter
open scoped Topology

variable {Λ : Type} {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
local notation "S" => Slots Λ ℕ
local notation "K" => Cube S A

variable {X Y : A}

inductive Locked (P : Set (Arr S X X)) (b : K → ℝ) : ℕ → Arr S X X → Prop
  | zero (x) (m : x ∈ P) (h : Depth b 0 x) : Locked P b 0 x
  | mul {x y n} (m : (x ≫ₐ y) ∈ P)
      (l : Locked P b n x) (r : Locked P b n y) : Locked P b (n+1) (x ≫ₐ y)

namespace Locked

variable {P Q R : Set (Arr (Slots Λ ℕ) X X)}
variable {a b : Cube (Slots Λ ℕ) A → ℝ} {n : ℕ} {x y : Arr (Slots Λ ℕ) X X}

theorem mem (h : Locked P a n x) : x ∈ P := by cases h <;> assumption

theorem depth (h : Locked P a n x) : Depth a n x := by
  induction h with
  | zero _ _ h => exact h
  | mul _ _ _ u v => exact ⟨_,_,rfl,u,v⟩

theorem seq (h : Locked P a n x) (k : Locked Q b n y)
    (m : ∀ x ∈ P, ∀ y ∈ Q, (x ≫ₐ y) ∈ R)
    (c : ∀ x ∈ P, ∀ y ∈ Q, x ≫ₐ y = y ≫ₐ x) :
    Locked R (fun z => min (a z) (b z)) n (x ≫ₐ y) := by
  induction h generalizing y with
  | zero x hx d =>
    refine .zero _ (m x hx y k.mem) (fun W T => ?_)
    rcases min_choice (a (T.law W)) (b (T.law W)) with e | e <;> rw [e]
    · exact (T.rk_seq_le_left W _ _).trans (d W T)
    · exact (T.rk_seq_le_right W _ _).trans (k.depth W T)
  | @mul x x' n hx l r u v =>
    cases k with
    | @mul y y' _ hy l' r' =>
      have e : (x ≫ₐ x') ≫ₐ (y ≫ₐ y') = (x ≫ₐ y) ≫ₐ (x' ≫ₐ y') := by
        rw [Mor.seq_assoc,← Mor.seq_assoc x',c x' r.mem y l'.mem,Mor.seq_assoc,Mor.seq_assoc]
      rw [e]
      exact .mul (e ▸ m _ hx _ hy) (u l') (v r')

theorem make (i : ℕ ↪ ℕ)
    (F : Arr S Y Y → Arr S X X) (m : ∀ y, F y ∈ P)
    (mul : ∀ y z, F (y ≫ₐ z) = F y ≫ₐ F z)
    (rk : ∀ (W : World A) (T : Env S W.B) y,
      T.rk W (F y) = (T.pull (color i)).rk W y)
    {y} (d : Depth b n y) :
    Locked P (fun z => b (project i z)) n (F y) := by
  induction n generalizing y with
  | zero =>
    refine .zero _ (m _) (fun W T => ?_)
    rw [rk,law_project]
    exact d W _
  | succ n ih =>
    obtain ⟨g,h,rfl,dg,dh⟩ := d
    rw [mul]
    exact .mul (by rw [← mul]; exact m _) (ih dg) (ih dh)

end Locked

structure Beacon (E : Set K) (f : Moment → Arr S X X) (P : Set (Arr S X X)) : Prop where
  len_one : len A X = 1
  measurable : MeasurableSet E
  sharp (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in late,
    ∀ (W : World A) (T : Env S W.B), T.Clean W → T.law W ∈ E → 1-ε ≤ T.rk W (f i)
  guard :
    ∃ b : ℕ → K → ℝ,
      (∀ k, Continuous (b k)) ∧ (∀ k z, b k z ∈ Set.Icc 0 1) ∧
      (∀ z, CleanLaw z →
        Tendsto (fun k => b k z) atTop (𝓝 (E.indicator (fun _ => (1:ℝ)) z))) ∧
      (∀ k n, Locked P (b k) n (f (k,n)))

namespace Beacon

variable {P Q R : Set (Arr (Slots Λ ℕ) X X)}
variable {E D : Set (Cube (Slots Λ ℕ) A)} {f g : Moment → Arr (Slots Λ ℕ) X X}

theorem mem (h : Beacon E f P) (i : Moment) : f i ∈ P :=
  (h.guard.choose_spec.2.2.2 i.1 i.2).mem

theorem probe (h : Beacon E f P) : Probe E (fun i => ⟨X,h.len_one,f i⟩) where
  measurable := h.measurable
  sharp ε hε := by
    filter_upwards [h.sharp ε hε] with i hi z hz c
    obtain ⟨W,T,c,rfl⟩ := c
    rw [Env.obs_law _ _ c.norm]
    exact hi W T c hz
  guard := by
    obtain ⟨b,a,c,d,e⟩ := h.guard
    exact ⟨b,a,c,d,fun k n => (e k n).depth⟩

theorem univ (hx : len A X = 1) (m : aid (obj S X) ∈ P) :
    Beacon Set.univ (fun _ => aid (obj S X)) P where
  len_one := hx
  measurable := MeasurableSet.univ
  sharp ε hε := Eventually.of_forall fun _ W T c _ => by
    simpa only [Env.rk_aid,c.norm,hx,mul_one] using (sub_le_self 1 hε.le)
  guard := by
    refine ⟨fun _ _ => 1, fun _ => continuous_const, by simp,
      fun z _ => by rw [Set.indicator_of_mem (Set.mem_univ z)]; exact tendsto_const_nhds, ?_⟩
    intro k n
    induction n with
    | zero => exact .zero _ m (Depth.aid hx _)
    | succ n ih =>
      rw [← Mor.aid_seq (aid _)]
      exact .mul (by simpa) ih ih

theorem make {p : Moment → Test S A} (h : Probe E p)
    (hx : len A X = 1) (i : ℕ ↪ ℕ)
    (F : (j : Moment) → Arr S (p j).obj (p j).obj → Arr S X X)
    (m : ∀ j y, F j y ∈ P)
    (mul : ∀ j y z, F j (y ≫ₐ z) = F j y ≫ₐ F j z)
    (rk : ∀ j (W : World A) (T : Env S W.B) y,
      T.rk W (F j y) = (T.pull (color i)).rk W y) :
    Beacon (project i ⁻¹' E) (fun j => F j (p j).f) P where
  len_one := hx
  measurable := (h.lift i).measurable
  sharp ε hε := by
    filter_upwards [(h.lift i).sharp ε hε] with j hj W T c hT
    specialize hj _ hT ⟨W,T,c,rfl⟩
    rw [Env.obs_law _ _ c.norm] at hj
    rw [rk,← Env.rk_push]
    exact hj
  guard := by
    obtain ⟨b,hc,hr,ht,hd⟩ := h.guard
    exact ⟨fun k => b k ∘ project i,
      fun k => (hc k).comp (continuous_project i), fun k _ => hr k _,
      fun z c => ht _ (c.project i),
      fun k n => Locked.make i _ (m _) (mul _) (rk _) (hd k n)⟩

private theorem high {W : World A} {T : Env S W.B} (hx : len A X = 1) (ht : T.mass = 1)
    {ε : ℝ} {x y : Arr S X X} (h : 1-ε/2 ≤ T.rk W x) (k : 1-ε/2 ≤ T.rk W y) :
    1-ε ≤ T.rk W (x ≫ₐ y) := by
  have a : T.rk W x + T.rk W y ≤ T.rk W (x ≫ₐ y) + 1 := by
    unfold Env.rk
    rw [Env.eval_seq]
    simpa only [Env.len_eval,hx,ht,mul_one] using (len W.B).le_rk_seq_add
      (T.eval W.j x) (T.eval W.j y)
  linarith

theorem seq (h : Beacon E f P) (k : Beacon D g Q)
    (m : ∀ x ∈ P, ∀ y ∈ Q, (x ≫ₐ y) ∈ R)
    (c : ∀ x ∈ P, ∀ y ∈ Q, x ≫ₐ y = y ≫ₐ x) :
    Beacon (E ∩ D) (fun i => f i ≫ₐ g i) R where
  len_one := h.len_one
  measurable := h.measurable.inter k.measurable
  sharp ε hε := by
    filter_upwards [h.sharp _ (half_pos hε),k.sharp _ (half_pos hε)] with i a b W T clean hz
    exact high h.len_one clean.norm (a W T clean hz.1) (b W T clean hz.2)
  guard := by
    obtain ⟨b,hc,hr,ht,hd⟩ := h.guard
    obtain ⟨b',hc',hr',ht',hd'⟩ := k.guard
    refine ⟨fun k z => min (b k z) (b' k z), fun k => (hc k).min (hc' k),
      fun k z => ⟨le_min (hr k z).1 (hr' k z).1,min_le_of_left_le (hr k z).2⟩,
      ?_, fun k n => (hd k n).seq (hd' k n) m c⟩
    intro z clean
    have he : (E ∩ D).indicator (fun _ => (1:ℝ)) z =
        min (E.indicator (fun _ => 1) z) (D.indicator (fun _ => 1) z) := by
      by_cases z ∈ E <;> by_cases z ∈ D <;> simp [Set.indicator, *]
    rw [he]
    exact (ht z clean).min (ht' z clean)

variable {raw : Cube (Slots Λ ℕ) A} {W : World A} {T : Env (Slots Λ ℕ) W.B}

theorem capture (h : Beacon E f P) (s : Spectrum raw)
    (hl : T.law W = raw) (ht : T.mass = 1) :
    Tendsto (fun i => T.rk W (f i)) late (𝓝 (s.μ.real E)) := by
  subst raw; simpa only [Env.obs_law _ _ ht] using s.capture h.probe

theorem both (h : Beacon E f P) (k : Beacon E g Q) (s : Spectrum raw)
    (hl : T.law W = raw) (ht : T.mass = 1) :
    Tendsto (fun z => T.rk W (f z.1 ≫ₐ g z.2)) (late ×ˢ late) (𝓝 (s.μ.real E)) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    have he := half_pos (sub_pos.mpr hx)
    filter_upwards [tendsto_fst.eventually (h.sharp _ (half_pos he)),
      tendsto_snd.eventually (k.sharp _ (half_pos he))] with z a b
    let t : Test S A := ⟨X,h.len_one,f z.1 ≫ₐ g z.2⟩
    have bnd : s.μ.real E - (s.μ.real E - x)/2 ≤ obs t raw := by
      apply s.bound h.measurable he.le
      rintro _ e ⟨V,R,c,rfl⟩
      rw [Env.obs_law _ _ c.norm]
      exact high h.len_one c.norm (a V R c e) (b V R c e)
    have lt : x < obs t (T.law W) := by rw [hl]; linarith only [bnd,hx]
    rwa [Env.obs_law _ _ ht] at lt
  · intro x hx
    filter_upwards [((h.capture s hl ht).comp tendsto_fst).eventually (gt_mem_nhds hx)] with z a
    exact (T.rk_seq_le_left W _ _).trans_lt a

end Beacon

end OAI.Probability.Langlands.Amal
