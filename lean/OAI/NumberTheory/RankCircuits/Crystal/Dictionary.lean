module
public import OAI.NumberTheory.RankCircuits.Crystal.Pole

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
open Multiset

namespace Sheet
variable {s : Sheet} {A B : s.Basket} {a b : s.Pole} {f g : s.G → ℂ}

def word (s : Sheet) (a : s.Pole) (i j : ℕ) : s.G → ℂ :=
  s.X a ^ i * s.Y a ^ j

inductive Key (A : s.Basket) : (s.G → ℂ) → Prop where
  | one : Key A 1
  | zeta {a b : _} : a ∈ A → b ∈ A → Key A (s.η a - s.η b)
  | mon {a : _} {i j} : replicate (2*i+3*j) a ≤ A → 0 < 2*i+3*j → j ≤ 1 →
      Key A (s.word a i j)

theorem Key.inflate (hf : Key A f) (h : A ≤ B) : Key B f := by
  cases hf with
  | one => exact .one
  | zeta a b => exact .zeta (mem_of_le h a) (mem_of_le h b)
  | mon hab pos j => exact .mon (hab.trans h) pos j

private theorem coin {d : ℕ} (hd : 2 ≤ d) : ∃ i j, 2*i+3*j = d ∧ j ≤ 1 :=
  ⟨d/2 - d%2,d%2, by omega, by omega⟩

variable [Clean s]

theorem word_peak (a : s.Pole) (i j : ℕ) :
    Peak (replicate (2*i+3*j) a) a (s.word a i j) := by
  rw [mul_comm 2, mul_comm 3,replicate_add, ←nsmul_replicate,←nsmul_replicate]
  exact ((Clean.x a).pow i).mul ((Clean.y a).pow j)

theorem Key.mild (hf : Key A f) : Mild A f := by
  cases hf with
  | one => exact mild_one
  | zeta a b => exact mild_zeta_mem a b
  | mon hab _ _ => exact (word_peak ..).mild.inflate hab

theorem mild_hull (hf : Hull s.p (Key A) f) : Mild A f := by
  induction hf with
  | zero => exact mild_zero
  | basic h => exact h.mild
  | add _ _ i j => exact i.add j
  | smul _ h i => exact i.smul h

theorem exists_peak (a : s.Pole) (h : A ≠ 0) :
    ∃ g, Peak (a ::ₘ A) a g ∧ Key (a ::ₘ A) g := by
  classical
  by_cases ha : a ∈ A
  · let D := a ::ₘ A
    obtain ⟨i,j,e,hj⟩ := coin (d:=count a D)
      (by simpa only [D,count_cons_self] using Nat.add_le_add_right (count_pos.mpr ha) 1)
    have le : replicate (2*i+3*j) a ≤ D := le_count_iff_replicate_le.mp e.le
    obtain ⟨C,hC⟩ := exists_add_of_le le
    have pos : 0 < 2*i+3*j := by rw [e]; exact count_pos.mpr (mem_cons_self _ _)
    refine ⟨_,?_,Key.mon le pos hj⟩
    change Peak D a _
    rw [hC] at e ⊢
    exact (word_peak ..).inflate (count_eq_zero.mp (by simpa using e))
  obtain ⟨b,hb⟩ := exists_mem_of_ne_zero h
  refine ⟨_,?_,Key.zeta (mem_cons_self a A) (mem_cons.mpr (.inr hb))⟩
  obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem hb
  simp only [mem_cons,not_or] at ha
  simpa using (Clean.zeta a b ha.1).inflate ha.2

theorem Mild.dictionary (hf : Mild A f) (d : card A < s.M^2) :
    Hull s.p (Key A) f := by
  induction A using Multiset.induction_on generalizing f with
  | empty =>
    rw [show f = f 0 • (1 : s.G → ℂ) from funext fun t =>
      (hf.mer.const t 0).trans (mul_one _).symm]
    exact .smul (.basic .one) (hf.bd 0)
  | @cons a A ih =>
    have step {u} (hu : Mild A u) : Hull s.p (Key (a ::ₘ A)) u :=
      (ih hu (lt_trans (by simp) d)).mono fun hk => hk.inflate (le_cons_self _ _)
    rcases eq_or_ne A 0 with rfl|h
    · exact step ⟨hf.mer.single,hf.bd⟩
    obtain ⟨g,hg,k⟩ := exists_peak a h
    obtain ⟨c,hc,m⟩ := hf.peel hg d
    simpa using (step m).add (.smul (.basic k) hc)

/-- Dictionary at a single pole (the usual monomial basis). -/
theorem Mild.word_hull {d} (hf : Mild (replicate d a) f) (hd : d < s.M^2) :
    Hull s.p (fun u => ∃ i j, 2*i+3*j ≤ d ∧ j ≤ 1 ∧ u = s.word a i j) f := by
  refine (hf.dictionary (by simpa)).trans (fun {u} h => ?_)
  cases h with
  | one => exact .basic ⟨0,0,by simp,by decide,by simp [word]⟩
  | zeta hx hy =>
    rw [eq_of_mem_replicate hx,eq_of_mem_replicate hy,sub_self]; exact .zero
  | @mon b i j le pos hj =>
    have := eq_of_mem_replicate (mem_of_le le (mem_replicate.mpr ⟨pos.ne',rfl⟩))
    subst b
    exact .basic ⟨i,j,(replicate_le_replicate _).mp le,hj,rfl⟩

/-- Simple-pole dictionary. -/
theorem Mild.simple (hf : Mild A f) (hd : card A < s.M^2) (nd : A.Nodup) :
    Hull s.p (fun u => u = 1 ∨ ∃ a ∈ A, ∃ b ∈ A, u = s.η a - s.η b) f := by
  classical
  refine (hf.dictionary hd).mono (fun {u} h => ?_)
  cases h with
  | one => exact .inl rfl
  | zeta a b => exact .inr ⟨_, a,_,b,rfl⟩
  | mon le pos _ =>
    have := (le_count_iff_replicate_le.mpr le).trans (nodup_iff_count_le_one.mp nd _)
    omega

variable {n : ℕ}

theorem Mild.separate (hf : Mild (A+B) f) (aA : a ∈ A) (bB : b ∈ B) (disj : Disjoint A B)
    (d : card (A+B) < s.M^2) :
    ∃ u c, Mild A u ∧ s.p.B 0 c ∧ Mild B (f - u - c • (s.η a - s.η b)) := by
  obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem aA
  clear aA
  induction C using Multiset.induction_on generalizing f with
  | empty =>
    have ab := (Multiset.disjoint_cons_left.mp disj).1
    obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem bB
    rw [mem_cons,not_or] at ab
    have pk : Peak (a ::ₘ b ::ₘ B) a (s.η a - s.η b) := by
      simpa using (Clean.zeta _ _ ab.1).inflate ab.2
    rw [cons_add,zero_add] at hf d
    obtain ⟨c,h,k⟩ := hf.peel pk d
    exact ⟨0,c,mild_zero,h,by simpa⟩
  | @cons x C ih =>
    rw [cons_swap a x] at hf d disj ⊢
    rw [cons_add] at hf d
    obtain ⟨hx,h⟩ := Multiset.disjoint_cons_left.mp disj
    obtain ⟨g,hg,_⟩ := exists_peak x (A:=a ::ₘ C) (by simp)
    have k := hg.inflate hx
    rw [cons_add] at k
    obtain ⟨r,hr,sm⟩ := hf.peel k d
    obtain ⟨u,c,mu,bc,rest⟩ := ih sm h (lt_trans (by simp) d)
    exact ⟨_,c,(hg.mild.smul hr).add (mu.inflate (le_cons_self _ _)),bc,by rwa [←sub_sub]⟩

theorem Approx.separate (hf : Approx n (A+B) f) (aA : a ∈ A) (bB : b ∈ B)
    (disj : Disjoint A B) (d : card (A+B) < s.M^2) :
    ∃ u c, Mild A u ∧ s.p.B 0 c ∧ Approx n B (f - u - c • (s.η a - s.η b)) :=
  let ⟨_,h,v⟩ := hf
  let ⟨_,_,hu,bc,m⟩ := h.separate aA bB disj d
  ⟨_,_,hu,bc,_,m,fun t => ((v t).sub (.refl _)).sub (.refl _)⟩

theorem Approx.chop {C} (hf : Approx n (C+A) f) (hg : Approx n B f)
    (disj : Disjoint C B) (d : card (C+A)+card B < s.M^2) : Approx n A f := by
  induction C using Multiset.induction_on with
  | empty => simpa using hf
  | @cons a C ih =>
    obtain ⟨ha,h⟩ := Multiset.disjoint_cons_left.mp disj
    rw [cons_add] at hf d
    refine ih ?_ h (lt_trans (by simp) d)
    rcases ne_or_eq (C+A) 0 with e|e
    · obtain ⟨g,k,_⟩ := exists_peak a e
      exact hf.peel k hg ha d
    · rw [e] at hf ⊢
      obtain ⟨g,m,v⟩ := hf
      exact ⟨_,⟨m.mer.single,m.bd⟩,v⟩

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
