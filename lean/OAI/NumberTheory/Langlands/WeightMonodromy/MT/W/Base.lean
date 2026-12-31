module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Project
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Ghost
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Energy
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window

/-!
# Thermal-scale laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open ArithmeticGeometry.Langlands

open EN

open Analysis.Langlands.Square

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {m : Mode}

omit [Basis B] in
lemma plain_reduce {P : Plain.SetUp B p} (s : Plain.Law P m)
    {j n} (h : j ≤ n) (A : Sample p n) (C : Sample p j) (r : A → C)
    (hr : ∀ x, C.embed (r x) = Ball.reduce p h (A.embed x)) {f}
    (hf : OFit m A f) (cf : OFit m C f) :
    Pulls (P.w A f) (P.w C f) r := by
  let v : A →+ C := {
    toFun := r
    map_add' := fun _ _ => C.injective (by simp [hr])
    map_zero' := C.injective (by simp [hr]) }
  have e : f =ᵐ[rays] spend m p 0 f := by
    cases m
    · rw [spend,zero_mul]; exact hf.fade0.symm
    · simp [spend]
  rw [(s.glass A).ae_window hf e]
  exact s.pull h A C v 1 (fun _ => by rw [map_one,one_mul]; apply hr) depth_one hf cf

omit [Basis B] in
lemma plain_spend {P : Plain.SetUp B p} (s : Plain.Law P m)
    {n} (A : Sample p n) (c : A) (a : Whole p) (d : ℝ)
    (ha : Ball.proj p n a = A.embed c) (hd : Depth p a d)
    {f} (hf : OFit m A f) :
    Pulls (P.w A (spend m p d f)) (P.w A f) (fun x : A => c * x) :=
  s.pull le_rfl A A (times c) a
    (fun x => by rw [ha,Ball.reduce_self,← map_mul]; rfl) hd hf hf

section
variable [TapAPI B]

lemma plain_mul {P : Plain.SetUp B p} (s : Plain.Law P m) (n)
    (c : ∀ A : Sample p n, Cash (OFit m A) (P.w A)) (A : Sample p n) :
    Multiply B (OFit m A) (P.w A) := by
  refine multiply (s.glass A) fun v => ?_
  obtain ⟨D,h,d⟩ := grow A v
  exact ⟨D,_,_,Sample.incl h,_,_,d,s.glass D,c D,fun _ hf =>
    plain_reduce s le_rfl A D _ (fun _ => (Ball.reduce_self ..).symm) hf (OFit.incl hf h)⟩

lemma stack_mul (l)
    {W : (A : Sample p 1) → Image → Probe B (Stack p l A)}
    (G : ∀ A, Glass B l (WFit m A l) (W A)) (c : ∀ A, Cash (WFit m A l) (W A))
    (i : ∀ {A D} (h : A ≤ D) {f}, WFit m A l f →
      Pulls (W A f) (W D f) (Stack.map p l (Sample.incl h))) (A) :
    Multiply B (WFit m A l) (W A) := by
  refine multiply (G A) fun v => ?_
  obtain ⟨D,h,d⟩ := grow A v
  exact ⟨Stack p l D,_,_,Stack.map p l (Sample.incl h),_,_,d,G D,c D,fun _ => i h⟩

end

lemma cap {A : Sample p 1} {l f} (h : WFit .base A l f) : Cap (node A) l f := by
  simpa [Cap,node,purse,WFit] using h

namespace Hub

variable [EmMetricTheorem] (H : Hub B p)

lemma stack_cash (l) (A : Sample p 1) :
    Cash (WFit .base A l) (H.baseOptic.stack A l) :=
  fun C a b d => cash_base H _ _ C (cap a) (cap b) (cap d)

lemma plain_cash {n} (A : Sample p n) : Cash (OFit .base A) (H.w A) := by
  have hear {f} (hf : Cap (node A) 1 f) (m : Model B) (x : Ω → A) :
      m.Read (H.display (node A) 1 f) (fun j => Stack.teich p 1 (x j)) ↔ m.Read (H.w A f) x := by
    rw [H.read_top hf]; simp [top,q,node]
  intro _ _ _ _ _ _ C a b c m x y hx hy
  refine (hear (one_cap.mpr c) m _).mp ?_
  simp only [Pi.mul_apply,map_mul]
  exact cash_base H (node A) _ C (one_cap.mpr a) (one_cap.mpr b) (one_cap.mpr c) m
    ((hear (one_cap.mpr a) m x).mpr hx) ((hear (one_cap.mpr b) m y).mpr hy)

variable [TapAPI B]

lemma stack_glass (l) (A : Sample p 1) :
    Glass B l (WFit .base A l) (H.baseOptic.stack A l) :=
  (H.display_glass _ _).restrictTo (fun _ => cap)

lemma base_laws : H.baseOptic.Laws where
  glass_plain := H.law.glass
  plain_reduce := plain_reduce H.law.toLaw
  plain_frob := by
    intro n hn A j f hf
    have : CharP (node A).s p := by
      interval_cases n <;> change CharP A p <;> infer_instance
    simpa [iterateFrobenius_def, baseOptic,q,node,fee] using!
      H.plain_frob (A := node A) hf j
  plain_spend := plain_spend H.law.toLaw
  plain_product := plain_mul H.law.toLaw _ H.plain_cash
  glass_stack A l := H.stack_glass l A
  stack_incl h _ _ hf := H.included h (cap hf)
  stack_trunc _ _ _ h _ hf := (H.truncate (cap hf) h).sees
  stack_head _ _ hf := H.pull_top (cap hf)
  stack_shift _ _ _ h _ hf := H.shift h (cap hf)
  stack_thicken A _ _ h _ hf := by
    let : CharP (node A).s p := inferInstanceAs (CharP A p)
    exact H.thick h (cap hf)
  stack_frob A _ j _ hf := by
    let : CharP (node A).s p := inferInstanceAs (CharP A p)
    exact H.frobenius (cap hf) j
  stack_stable _ _ c _ hf := (H.mul_const (cap hf) c).sees
  stack_spend _ _ c a d ha hd _ hf := H.pay (c := c) (cap hf) ⟨a,ha,hd⟩
  stack_product A l := stack_mul l (H.stack_glass l) (H.stack_cash l)
    (fun h _ hf => H.included h (cap hf)) A
  stack_ghost hl hj _ _ r hr _ hf hg := H.ghost_sees hl hj _ _ r hr hf (cap hg)

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
