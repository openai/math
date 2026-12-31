module

public import OAI.NumberTheory.Langlands.GM.Station
public import OAI.NumberTheory.Langlands.GM.Prefix

/-!
# Evaluation transferred to section
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}

namespace Station
open LAG
variable {s : Station G} {w v : Weight G} {D : Subfield ℂ} {x : (Matrix ι ι ℂ)ˣ}


def Eval (s : Station G) (x : Aˣ) (F : Scene G → ℂ) (z : ℂ) : Prop :=
  ∃ f, Regular ℂ f ∧ CyclicOn G f ∧ (∀ r, f (s.point r) = F r) ∧ f x = z

variable {F K : Scene G → ℂ} {z y : ℂ}

namespace Eval

lemma const (z) : s.Eval x (fun _ => z) z :=
  ⟨_, regular_const, fun _ _ _ _ => rfl, fun _ => rfl, rfl⟩

lemma mul (h : s.Eval x F z) (k : s.Eval x K y) : s.Eval x (F * K) (z*y) := by
  obtain ⟨f,hf,cf,ef,rfl⟩ := h
  obtain ⟨g,hg,cg,eg,rfl⟩ := k
  exact ⟨_, hf.mul hg,
    fun _ ha _ hb => congrArg₂ _ (cf _ ha _ hb) (cg _ ha _ hb),
    fun r => congrArg₂ _ (ef r) (eg r), rfl⟩

lemma sub (h : s.Eval x F z) (k : s.Eval x K y) : s.Eval x (F-K) (z-y) := by
  obtain ⟨f,hf,cf,ef,rfl⟩ := h
  obtain ⟨g,hg,cg,eg,rfl⟩ := k
  exact ⟨_, hf.sub hg,
    fun _ ha _ hb => congrArg₂ _ (cf _ ha _ hb) (cg _ ha _ hb),
    fun r => congrArg₂ _ (ef r) (eg r), rfl⟩

lemma smul (c : ℂ) (h : s.Eval x F z) : s.Eval x (c • F) (c*z) := (const c).mul h

lemma zero : s.Eval x 0 0 := const 0

lemma add (h : s.Eval x F z) (k : s.Eval x K y) : s.Eval x (F+K) (z+y) := by
  simpa using h.sub (zero.sub k)

lemma sum {T : Type*} (I : Finset T) (f : T → Scene G → ℂ) (z : T → ℂ)
    (h : ∀ i ∈ I, s.Eval x (f i) (z i)) :
    s.Eval x (∑ i ∈ I, f i) (∑ i ∈ I, z i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (by simp [hj])))

lemma unique (hd : Diadem G) (pl : Placed G) (hx : Band G s.a x)
    (h : s.Eval x F z) (k : s.Eval x F y) : z = y := by
  obtain ⟨f,hf,cf,ef,he⟩ := h.sub k
  exact sub_eq_zero.mp (he.symm.trans (s.inject hd pl cf hf (by simpa using ef) hx))

end Eval

def Good (s : Station G) (x : Aˣ) (D : Subfield ℂ) : AddSubgroup (Scene G → ℂ) where
  carrier := {F | ∃ z ∈ D, s.Eval x F z}
  zero_mem' := ⟨0,D.zero_mem,Eval.zero⟩
  add_mem' := by
    rintro _ _ ⟨z,hz,e⟩ ⟨y,hy,f⟩
    exact ⟨_,D.add_mem hz hy,e.add f⟩
  neg_mem' := by
    rintro _ ⟨z,hz,e⟩
    exact ⟨_,D.neg_mem hz,by simpa using Eval.zero.sub e⟩

lemma good_smul {c} (hc : c ∈ D) (h : F ∈ s.Good x D) : c • F ∈ s.Good x D := by
  obtain ⟨z,hz,e⟩ := h
  exact ⟨_,D.mul_mem hc hz,e.smul c⟩

/-- Triangular witnesses to generate all monomials with evaluation in D. -/
def Springs (s : Station G) (x : Aˣ) (D : Subfield ℂ) : Prop :=
  ∀ w ∈ s.cone, ∃ (f : Aˣ → ℂ) (p : Palette G f),
    Regular ℂ f ∧ CyclicOn G f ∧ f x ∈ D ∧ w ∈ p.s ∧ s.coef p w ≠ 0 ∧
    (∀ v ∈ p.s, s.coef p v ∈ D) ∧
    ∀ v ∈ p.s, v ≠ w → s.coef p v ≠ 0 → high v < high w

lemma eval_formula {f : Aˣ → ℂ} (hd : Diadem G) (hr : Regular ℂ f) (hf : CyclicOn G f)
    (p : Palette G f) :
    s.Eval x (∑ w ∈ p.s, s.coef p w • s.mono w) (f x) :=
  ⟨_,hr,hf,fun r => by simpa using s.formula hd hf p r, rfl⟩

lemma good_mono (hd : Diadem G) (h : s.Springs x D) (hw : w ∈ s.cone) :
    s.mono w ∈ s.Good x D := by
  obtain ⟨r,rank⟩ := high_rank G
  induction w using (measure r).wf.induction with
  | h w ih =>
    obtain ⟨f,p,hr,hf,hx,hwp,hne,hD,hlt⟩ := h w hw
    let m v := s.coef p v • s.mono v
    have hsum : ∑ v ∈ p.s, m v ∈ s.Good x D := ⟨_,hx,eval_formula hd hr hf p⟩
    rw [← Finset.add_sum_erase _ _ hwp] at hsum
    have hm : m w ∈ s.Good x D := by
      apply (s.Good x D).add_mem_cancel_right _ |>.mp hsum
      refine (s.Good x D).sum_mem fun v hv => ?_
      obtain ⟨ne,hvp⟩ := Finset.mem_erase.mp hv
      by_cases e : s.coef p v = 0
      · simp [m,e]
      have hvc := s.coef_mem hd hf hvp e
      exact good_smul (hD v hvp) (ih v (rank v w hvc.2 hw.2 (hlt v hvp ne e)) hvc)
    simpa [m,hne] using good_smul (D.inv_mem (hD w hwp)) hm

lemma scene_values (hd : Diadem G) (pl : Placed G) (hx : Band G s.a x)
    (h : s.Springs x D) :
    ∃ m : Weight G → ℂ, (∀ w ∈ s.cone, m w ∈ D ∧ s.Eval x (s.mono w) (m w)) ∧
      m 0 = 1 ∧ ∀ w ∈ s.cone, ∀ v ∈ s.cone, m (w+v) = m w * m v := by
  have aux : ∀ w ∈ s.cone, ∃ z ∈ D, s.Eval x (s.mono w) z :=
    fun _ hw => good_mono hd h hw
  choose! m hm using aux
  refine ⟨m,hm, Eval.unique hd pl hx (hm _ s.cone.zero_mem).2 ?_, fun w hw v hv =>
    Eval.unique hd pl hx (hm _ (s.cone.add_mem hw hv)).2 ?_⟩
  · rw [show s.mono 0 = fun _ => 1 from funext s.mono_zero]; exact Eval.const 1
  · rw [show s.mono (w+v) = s.mono w * s.mono v from funext (s.mono_add hd hw hv)]
    exact (hm w hw).2.mul (hm v hv).2

lemma eval_point (hd : Diadem G) (pl : Placed G) (hx : Band G s.a x) (r : Scene G)
    (ev : ∀ w ∈ s.cone, s.Eval x (s.mono w) (s.mono w r))
    {f : Aˣ → ℂ} (hr : Regular ℂ f) (hf : CyclicOn G f) :
    f x = f (s.point r) := by
  obtain ⟨p⟩ := exists_palette G hr
  apply Eval.unique hd pl hx (eval_formula hd hr hf p)
  rw [s.formula hd hf p]
  apply Eval.sum
  intro w hw
  by_cases e : s.coef p w = 0
  · rw [e,zero_smul,zero_mul]; exact Eval.zero
  exact (ev w (s.coef_mem hd hf hw e)).smul _
