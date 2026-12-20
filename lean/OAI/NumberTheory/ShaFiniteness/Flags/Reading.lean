module

public import OAI.NumberTheory.ShaFiniteness.Flags.Chamber
public import OAI.NumberTheory.ShaFiniteness.Flags.Balanced

/-!
# Reading flags of balanced readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory
open scoped ENNReal

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {g : Gate} {S : Finset ℕ} {I : Set ℕ}

lemma Reg.presents (q : Reg α) (e : ∀ x, r (g x) = q x) : Presents r g q.bits :=
  fun _ _ => by rw [e, e, q.eq_iff]

lemma Balanced.reading_spec (h : Balanced r) :
    ∃ g S, Presents r g S ∧ reading r = ⟨g, ones S⟩ ∧
      ∀ I, DependsOn r I → (reading r).On I := by
  unfold reading
  split
  next e =>
    obtain ⟨hp,ho⟩ := e.choose_spec.choose_spec
    exact ⟨_, _, hp, rfl, ho⟩
  next e =>
    exfalso
    obtain ⟨B, hB, hmin⟩ := h.isLocal.minimal
    obtain ⟨q,hq⟩ := h.exists_reg hB
    obtain ⟨g, hg, p⟩ := h.exists_gate_on q.balanced hB (q.dep.mono hq)
    exact e ⟨g, q.bits, q.presents p, fun I hi => Chamber.On.mono
      ⟨hg, by simpa using hq⟩ (hmin I hi)⟩

lemma Balanced.reading_on (h : Balanced r) (d : DependsOn r I) : (reading r).On I := by
  obtain ⟨_,_,_,_,p⟩ := h.reading_spec
  exact p _ d

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)

lemma ch_read (h : Balanced r) (d : DependsOn r I) : m.Ch I (m.read r) :=
  m.ch_eval (h.reading_on d)

lemma read_eq (h : Balanced r) (p : Presents r g S) :
    m.read r = m.act g (m.dial (ones S)) := by
  obtain ⟨k,T,q,e,-⟩ := h.reading_spec
  have a : m.act (g⁻¹ * k) (m.dial (ones T)) = m.dial (ones S) := by
    apply m.pos
    intro x y
    rw [q, p]
    simp
  rw [read, e, ← a, act, ← gateAct_mul, mul_inv_cancel_left]
  rfl

lemma act_read (g : Gate) (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s (g x) = s (g y)) :
    m.act g (m.read r) = m.read s := by
  obtain ⟨k,T,p,-⟩ := hr.reading_spec
  have q : Presents s (g * k) T := fun x y => (p x y).trans (h ..)
  rw [m.read_eq hr p, m.read_eq hs q]
  exact (gateAct_mul ..).symm

lemma read_congr (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s x = s y) : m.read r = m.read s :=
  (gateAct_one ..).symm.trans (m.act_read 1 hr hs h)

lemma read_equiv (h : Balanced r) (e : α ≃ β) :
    m.read (fun w => e (r w)) = m.read r :=
  m.read_congr (h.equiv e) h fun _ _ => e.injective.eq_iff

lemma read_gate (h : Balanced r) (g : Gate) :
    m.read (fun w => r (g w)) = m.act g⁻¹ (m.read r) :=
  (m.act_read g⁻¹ h (h.gate g) (by simp)).symm

lemma act_read_eq (h : Balanced r) (g : Gate) :
    m.act g (m.read r) = m.read (fun w => r (g⁻¹ w)) :=
  m.act_read g h (h.gate _) (by simp)

lemma read_reg (q : Reg α) : m.read q = m.dial (ones q.bits) :=
  (m.read_eq q.balanced (g := 1) (q.presents (fun _ => rfl))).trans (gateAct_one ..)

lemma exists_read_reg (h : Balanced r) :
    ∃ g : Gate, ∃ q : Reg α, m.read r = m.act g (m.dial (ones q.bits)) := by
  obtain ⟨q,-⟩ := h.exists_reg (dependsOn_univ _)
  obtain ⟨g,hg⟩ := h.exists_gate q.balanced
  exact ⟨g,q,m.read_eq h (q.presents hg)⟩

@[simp] lemma len_read (r : TapeBits → α) : len (m.read r) = 0 :=
  m.len_eval _

lemma size_read_sq (h : Balanced r) :
    size (m.read r) ^ 2 = rate X * Real.log (Nat.card α) := by
  obtain ⟨_,q,e⟩ := m.exists_read_reg h
  rw [e, size_gateAct, m.size_dial_sq, q.variance]

lemma law_read (h : Balanced r) :
    displ 0 (m.read r) =
      ENNReal.ofReal (rate X) • gaussianReal 0 (Real.log (Nat.card α)).toNNReal := by
  obtain ⟨_,q,e⟩ := m.exists_read_reg h
  rw [e, marginal_gateAct, m.dial_law, q.variance]

lemma read_subsingleton [Subsingleton α] (r : TapeBits → α) : m.read r = 0 := by
  have h := balanced_subsingleton r
  have hc : Nat.card α = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, h.nonempty⟩
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← size, m.size_read_sq h, hc]
  simp

lemma read_rename (h : Balanced r) (e : ℕ ↪ ℕ) :
    m.read (fun w => r (w ∘ e)) = m.eval ((reading r).rename e) := by
  obtain ⟨k,S,p,eq,-⟩ := h.reading_spec
  have q : Presents (fun w => r (w ∘ e)) (Gate.rename e k) (S.map e) := by
    intro x y
    have comp (w) : Gate.rename e k w ∘ e = k (w ∘ e) := funext fun _ =>
      Gate.rename_eval ..
    dsimp only
    rw [comp, comp, ← p, Finset.coe_map]
    exact ⟨fun hx i hi => hx _ ⟨i,hi,rfl⟩, fun hx _ ⟨i,hi,e⟩ => e ▸ hx i hi⟩
  rw [m.read_eq (h.rename e) q, eq, eval, Chamber.gate_rename, Chamber.vec_rename]
  dsimp only
  rw [embDomain_ones]

lemma dist_read_rename (hr : Balanced r) (hs : Balanced s) (e : ℕ ↪ ℕ) :
    dist (m.read (fun w => r (w ∘ e))) (m.read (fun w => s (w ∘ e))) =
      dist (m.read r) (m.read s) := by
  rw [m.read_rename hr, m.read_rename hs, m.dist_eval_rename]
  rfl

lemma read_prod (h : Balanced (fun w => (r w, s w))) :
    m.read (fun w => (r w, s w)) = cadd (m.read r) (m.read s) := by
  obtain ⟨q,-⟩ := h.fst.exists_reg (dependsOn_univ _)
  obtain ⟨p,d⟩ := h.snd.exists_reg_fresh q.bits
  obtain ⟨g,hg⟩ := h.exists_gate (q.prod p d.symm).balanced
  have r' : ∀ w, r (g w) = q w := fun w => congrArg Prod.fst (hg w)
  have s' : ∀ w, s (g w) = p w := fun w => congrArg Prod.snd (hg w)
  have hr : Balanced r := h.fst
  have hs : Balanced s := h.snd
  rw [m.read_eq h ((q.prod p d.symm).presents hg), m.read_eq hr (q.presents r'),
    m.read_eq hs (p.presents s'), Reg.prod_bits, ones_union d.symm,
    m.dial_add]
  exact gateAct_cadd ..

lemma pair_read_zero (h : Balanced (fun w => (r w, s w))) :
    pair (m.read r) (m.read s) = 0 := by
  have hr : Balanced r := h.fst
  have hs : Balanced s := h.snd
  have e := m.size_read_sq h
  rw [m.read_prod h, size_sq_cadd, m.size_read_sq hr, m.size_read_sq hs,
    Nat.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hr.card_pos.ne')
      (Nat.cast_ne_zero.mpr hs.card_pos.ne')] at e
  linarith

lemma pair_read (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    pair (m.read r) (m.read s) = rate X * Real.log (Nat.card β) := by
  obtain ⟨e,he⟩ := hr.eq_of_finer hs h
  let t := fun w => (e (r w)).2
  have eq : (fun w => e (r w)) = (fun w => (s w, t w)) :=
    funext fun w => Prod.ext (he w) rfl
  have k : Balanced (fun w => (s w, t w)) := eq ▸ hr.equiv e
  rw [← m.read_equiv hr e, eq, m.read_prod k, pair_cadd_left, m.pair_read_zero k,
    m.size_read_sq hs, add_zero]

lemma dist_read_sq (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    dist (m.read r) (m.read s) ^ 2 =
      rate X * (Real.log (Nat.card α) - Real.log (Nat.card β)) := by
  rw [dist_sq_eq, m.pair_read hr hs h, m.size_read_sq hr, m.size_read_sq hs]
  ring

end Meter
end OAI.NumberTheory.ShaFiniteness
