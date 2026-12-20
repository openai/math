module
public import OAI.NumberTheory.RankCircuits.Crystal.Dictionary

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
open Multiset

namespace Sheet
variable {s : Sheet} {A B : s.Basket} {a b : s.Pole} {f g : s.G → ℂ}

def Pole.shift (a : s.Pole) (g : s.G) : s.Pole where
  val := g.val + a.val
  mem := add_mem (s.inc g.property) a.mem
  outer := by
    intro h; exact a.outer (by simpa using sub_mem h g.property)

@[simp] theorem Pole.shift_val (a : s.Pole) (g) :
    (a.shift g).val = g.val + a.val := rfl

def shift (A : s.Basket) (g) := A.map (Pole.shift · g)

@[simp] theorem shift_zero (A : s.Basket) : shift A 0 = A := by
  have : (Pole.shift · (0 : s.G)) = id := funext fun _ => Pole.ext (zero_add _)
  simp [shift,this]

theorem shift_shift (A : s.Basket) (g h) : shift (shift A h) g = shift A (g+h) := by
  rw [shift,shift,shift,map_map]
  congr 1
  exact funext fun _ => Pole.ext (add_assoc g.val h.val _).symm

@[simp] theorem card_shift (A : s.Basket) (g) : card (shift A g) = card A := by simp [shift]

@[simp] theorem shift_add (A B : s.Basket) (g) :
    shift (A+B) g = shift A g + shift B g := by simp [shift]

theorem mem_shift (ha : a ∈ A) (g) : a.shift g ∈ shift A g :=
  mem_map.mpr ⟨_,ha,rfl⟩

def turnBy (g : s.G) (f : s.G → ℂ) (t : s.G) := f (t+g)
def diff (g : s.G) (f : s.G → ℂ) := turnBy g f - f

theorem turn_eta (g : s.G) (a : s.Pole) : turnBy g (s.η a) = s.η (a.shift g) :=
  funext fun _ => congrArg s.T.zeta (add_assoc _ _ _)

theorem Key.turn (hf : Key A f) (g) : Key (shift A g) (turnBy g f) := by
  cases hf with
  | one => exact Key.one
  | @zeta a b ha hb =>
    change Key _ (turnBy g (s.η a) - turnBy g (s.η b))
    rw [turn_eta,turn_eta]
    exact .zeta (mem_shift ha g) (mem_shift hb g)
  | @mon a i j le pos hj =>
    have : turnBy g (s.word a i j) = s.word (a.shift g) i j := by
      funext t; simp [word,turnBy,X,Y,add_assoc]
    rw [this]
    exact .mon (by simpa [shift] using map_le_map (f:= (Pole.shift · g)) le) pos hj

@[simp] theorem diff_zero (f : s.G → ℂ) : diff 0 f = 0 := by
  funext t; simp [diff,turnBy]

theorem diff_add (g h : s.G) (f) :
    diff (g+h) f = turnBy g (diff h f) + diff g f := by
  funext t; simp [diff,turnBy,add_assoc]

theorem diff_rev (g : s.G) (f) :
    diff g f = -turnBy g (diff (-g) f) :=
  eq_neg_of_add_eq_zero_right (by rw [← diff_add]; simp)

variable {n : ℕ}

private theorem diff_flat (unit : s.p.Tight 0 s.M)
    (flat : ∀ g, Approx n 0 (diff g f)) (g) : s.p.Same n (f g) (f 0) := by
  have h (k : ℕ) : s.p.Same n (k • diff g f 0) (diff (k • g) f 0) := by
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [succ_nsmul,succ_nsmul,diff_add,Pi.add_apply,add_comm (turnBy ..)]
      exact ih.add ((flat g).const _ _)
  have H := h s.M
  rw [Grid.killed,diff_zero,Pi.zero_apply,Fog.Same,sub_zero,nsmul_eq_mul] at H
  unfold Fog.Same
  simpa [unit.ne,diff,turnBy] using H.div₀ unit

variable [Clean s]

theorem Mild.turn (hf : Mild A f) (d : card A < s.M^2) (g) :
    Mild (shift A g) (turnBy g f) :=
  mild_hull ((hf.dictionary d).pull (·+g) (fun h => .basic (h.turn g)))

theorem Approx.turn (hf : Approx n A f) (d : card A < s.M^2) (g) :
    Approx n (shift A g) (turnBy g f) :=
  let ⟨_,h,v⟩ := hf; ⟨_,h.turn d g,fun _ => v _⟩

/-- Once one active difference has lost its unshifted poles, all
differences are constant (modulus n). -/
private theorem cancel
    (d : 4 * card A < s.M^2)
    (sep : ∀ g : s.G, g ≠ 0 → Disjoint A (shift A g))
    (pair : ∀ g, Approx n (A + shift A g) (diff g f))
    {b : s.G} (hb : b ≠ 0) (lost : Approx n (shift A b) (diff b f))
    (g) : Approx n 0 (diff g f) := by
  have single (x : s.G) (hx : x ≠ 0) : Approx n (shift A x) (diff x f) := by
    have step := ((pair (x-b)).turn (by simp only [card_add,card_shift]; omega) b)
    rw [shift_add,shift_shift,add_sub_cancel] at step
    have second := step.add (lost.inflate le_self_add)
    rw [←diff_add, add_sub_cancel] at second
    exact (pair x).chop second (disjoint_add_right.mpr ⟨sep _ hb,sep _ hx⟩)
      (by simp only [card_add,card_shift]; omega)
  rcases eq_or_ne g 0 with rfl|h
  · rw [diff_zero]; exact mild_zero.approx
  have rev := ((single _ (neg_ne_zero.mpr h)).turn (by rw [card_shift]; omega) g).neg
  rw [shift_shift, add_neg_cancel, shift_zero, ← diff_rev] at rev
  exact Approx.chop (C:=A) (by simpa using rev) (single g h) (sep _ h)
    (by simp only [add_zero,card_shift]; omega)

/-- Sparse integration, strict two-cluster form. -/
theorem primitive_pair (unit : s.p.Tight 0 s.M)
    (ha : a ∈ A) (d : 4 * card A < s.M^2)
    (sep : ∀ g : s.G, g ≠ 0 → Disjoint A (shift A g))
    (bf : ∀ t, s.p.B 0 (f t))
    (pair : ∀ g, Approx n (A + shift A g) (diff g f)) :
    ∃ c : ℂ, s.p.B 0 c ∧ Approx n A (f - c • s.η a) := by
  have m : 0 < card A := card_pos.mpr (by rintro rfl; simp at ha)
  have : NeZero s.M := ⟨fun h => by rw [h] at d; simp at d⟩
  have : Nontrivial s.G :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Grid.card]; omega)
  obtain ⟨b,hb⟩ := exists_ne (0:s.G)
  obtain ⟨u,c,hu,bc,rest⟩ := (pair b).separate ha (mem_shift ha b) (sep _ hb)
    (by rw [card_add,card_shift]; omega)
  let w := f + c • s.η a + u
  have id g : diff g w =
      diff g f - u - c • (s.η a - s.η (a.shift g)) + turnBy g u := by
    rw [←turn_eta,smul_sub]
    funext t
    simp only [w,diff,turnBy, Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
    abel
  have pair' g : Approx n (A + shift A g) (diff g w) := by
    rw [id]
    exact (((pair g).sub ((hu.inflate le_self_add).approx)).sub
      (((mild_zeta_mem (mem_add.mpr (.inl ha))
        (mem_add.mpr (.inr (mem_shift ha g)))).smul bc).approx)).add
      (((hu.turn (by omega) g).inflate le_add_self).approx)
  have lost : Approx n (shift A b) (diff b w) := by
    rw [id]; exact rest.add (hu.turn (by omega) b).approx
  have bw : s.p.B 0 (w 0) :=
    ((bf 0).add (bc.lmul (Clean.eta a 0))).add (hu.bd 0)
  have aw : Approx n A w :=
    ⟨_, mild_const bw, diff_flat unit (cancel d sep pair' hb lost)⟩
  refine ⟨-c,bc.neg,?_⟩
  simpa [w] using aw.sub hu.approx

theorem common_zero {G : Type*} [AddMonoid G] {x : G} {n m : ℕ}
    (hx : n • x = 0) (hy : m • x = 0) (co : n.Coprime m) : x = 0 := by
  have h := Nat.eq_one_of_dvd_coprimes co (addOrderOf_dvd_of_nsmul_eq_zero hx)
    (addOrderOf_dvd_of_nsmul_eq_zero hy)
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h)

def triple (A : s.Basket) (g : s.G) :=
  shift A (-g) + (A + shift A g)

theorem primitive
    (unit : s.p.Tight 0 s.M) (co : s.M.Coprime 6)
    (ha : a ∈ A) (d : 6 * card A < s.M^2)
    (sep : ∀ g h : s.G, g ≠ h → Disjoint (shift A g) (shift A h))
    (bf : ∀ t, s.p.B 0 (f t))
    (pair : ∀ g, g ≠ 0 → Approx n (triple A g) (diff g f)) :
    ∃ c : ℂ, s.p.B 0 c ∧ Approx n A (f - c • s.η a) := by
  have sep0 g (h : g ≠ 0) : Disjoint A (shift A g) := by simpa using sep 0 g h.symm
  refine primitive_pair unit ha (by omega) sep0 bf ?_
  intro g
  rcases eq_or_ne g 0 with rfl|h
  · rw [diff_zero]; exact mild_zero.approx
  unfold triple at pair
  have neg := neg_ne_zero.mpr h
  have rev := ((pair (-g) neg).turn (by simp only [card_add,card_shift];omega) g).neg
  simp only [neg_neg,shift_add,shift_shift, add_neg_cancel,shift_zero, ← diff_rev] at rev
  refine (pair g h).chop rev ?_ (by simp only [card_add,card_shift];omega)
  rw [disjoint_add_right,disjoint_add_right]
  refine ⟨sep _ _ (fun e => h ?_),sep _ _ (fun e => h ?_), (sep0 _ neg).symm⟩
  · exact common_zero (Grid.killed g)
      (m:=3) (by rw [show (3:ℕ) • g = g+(g+g) by abel,←e]; simp)
      (co.of_dvd_right (by decide))
  · exact common_zero (Grid.killed g)
      (m:=2) (by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp e)
      (co.of_dvd_right (by decide))

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
