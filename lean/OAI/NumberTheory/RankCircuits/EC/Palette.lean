module
public import OAI.NumberTheory.RankCircuits.EC.Job

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Grid

variable {n : ℕ}

open Classical

def half (t s : Grid n) : Bool :=
  decide (chi n t s ≠ 1)

private lemma half_false (t s : Grid n) : half t s = false ↔ chi n t s = 1 := by
  simp [half]

private lemma half_true (t s : Grid n) : half t s = true ↔ chi n t s ≠ 1 := by
  simp [half]

private def sign (b : Bool) : ℂ := if b then -1 else 1

private lemma chirp {t : Grid n} (h : 2 • t = 0) (s) :
    chi n t s = sign (half t s) := by
  cases e : half t s
  · exact (half_false ..).mp e
  · have : chi n t s ^ 2 = (1:ℂ)^2 := by rw [←Bichar.nsmul_left,h]; simp
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp this).resolve_left ((half_true ..).mp e)

variable [NeZero n]

private lemma half_sum {t q : Grid n} (h : 2 • t = 0) (ne : q+t ≠ 0) (b : Bool) :
    2 * (∑ s : {s // half t s = b}, chi n q s.val) =
      if q = 0 then (n:ℂ)^2 else 0 := by
  calc
    _ = ∑ s, if half t s = b then 2 * chi n q s else 0 := by
      rw [←Finset.sum_subtype (Finset.univ.filter (fun s ↦ half t s = b)) (by simp),
        Finset.mul_sum, Finset.sum_filter]
    _ = ∑ s, (chi n q s + sign b * chi n (q+t) s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Bichar.add_left,chirp h]
      cases b <;> cases half t s <;> simp [sign,two_mul]
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,(perfect n).sum_row,(perfect n).sum_row,
        ite_eq_right ne,mul_zero,add_zero,card,Nat.cast_pow]

private lemma half_card {t : Grid n} (h : 2 • t = 0) (ne : t ≠ 0) (b : Bool) :
    2 * Fintype.card {s // half t s = b} = n^2 := by
  have e := half_sum (q := 0) h (by simpa) b
  simp at e
  exact_mod_cast e

private lemma half_kernel {t s : Grid 2} (ne : t ≠ 0) (h : chi 2 t s = 1) :
    s = 0 ∨ s = t := by
  let K := {s // half t s = false}
  have : Fintype.card K = 2 := by
    have hc : 2 * Fintype.card K = 4 := half_card t.killed ne false
    omega

  let a : K := ⟨0,by simp [half_false]⟩
  let b : K := ⟨t,by simp [half_false]⟩
  let c : K := ⟨s,by simp [half_false,h]⟩
  let e := Fintype.equivFinOfCardEq this
  have d : e b ≠ e a := e.injective.ne fun h ↦ ne (congrArg Subtype.val h)
  have : e c = e a ∨ e c = e b := by omega
  exact this.imp (fun h ↦ congrArg Subtype.val (e.injective h)) (fun h ↦ congrArg Subtype.val (e.injective h))

lemma exists_basis_two : ∃ t u : Grid 2, chi 2 t u ≠ 1 := by
  let : Nontrivial (Grid 2) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [card]; decide)
  obtain ⟨t,ne⟩ := exists_ne (0 : Grid 2)
  refine ⟨t,?_⟩
  by_contra! h
  exact ne ((perfect 2).detect t h)

end Grid

namespace Job

variable {E : Env} (J : Job E)

/-- Label level for MW packets. -/
def paintN := 8*J.d^2

structure Palette where
  a : ℕ
  dvd : a ∣ J.d

namespace Palette

variable {J} (P : Palette J)

def m := 2*P.a

instance : NeZero P.a := ⟨(Nat.pos_of_dvd_of_pos P.dvd J.d_pos).ne'⟩
instance : NeZero P.m := by unfold m; infer_instance

lemma odd : Odd P.a := J.d_odd.of_dvd_nat P.dvd

abbrev Sheet := Grid P.m

def count := 2*P.a^2

instance : NeZero P.count := by unfold count; infer_instance

lemma twice_count : 2 * P.count = P.m^2 := by unfold count m; ring

def inc : Grid 2 →+ P.Sheet := Grid.inc (dvd_mul_right 2 _)

def cut : P.Sheet →+ Grid 2 where
  toFun s := ⟨P.a • s.val, mem_grid.mpr (by rw [←mul_smul]; exact s.prop)⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add ..)

lemma cut_inc (x) : P.cut (P.inc x) = x := by
  refine Subtype.ext ?_
  change P.a • x.val = _
  obtain ⟨k,h⟩ := P.odd
  rw [h,add_smul,mul_comm, mul_smul,x.val_killed]
  simp

lemma chi_inc (x s) : Grid.chi P.m (P.inc x) s = Grid.chi 2 x (P.cut s) := by
  rw [Grid.chi_eq (x := P.inc x) (z := x.up) x.pr_up s.pr_up,
    Grid.chi_eq x.pr_up (w := P.a • s.up) (by rw [map_nsmul,s.pr_up]; rfl),
    Bichar.nsmul_left,←pow_mul]
  congr 1; unfold m; ring

def t : Grid 2 := Grid.exists_basis_two.choose
def u : Grid 2 := Grid.exists_basis_two.choose_spec.choose

lemma sep : Grid.chi 2 t u ≠ 1 := Grid.exists_basis_two.choose_spec.choose_spec
lemma t_ne : t ≠ 0 := fun h ↦ sep (by rw [h]; simp)
lemma u_ne : u ≠ 0 := fun h ↦ sep (by rw [h]; simp)
lemma apart : t ≠ u := fun h ↦ sep (by rw [h]; simp)

def mark (b : Bool) : Grid 2 := if b then u else 0

def half (s : P.Sheet) : Bool := Grid.half (P.inc t) s

abbrev Half (b) := {s // P.half s = b}

abbrev Word := {s // Grid.half (P.inc u) s = false}

private lemma two (x) : 2 • P.inc x = 0 := by rw [←map_nsmul,x.killed,map_zero]

private lemma card {x} (ne : x ≠ 0) (b) :
    Fintype.card {s // Grid.half (P.inc x) s = b} = P.count := by
  rw [←Nat.mul_right_inj (by decide : 2 ≠ 0),P.twice_count]
  exact Grid.half_card (P.two x) (fun e ↦ ne (by rw [←P.cut_inc x,e,map_zero])) b

lemma half_card (b) : Fintype.card (P.Half b) = P.count := P.card t_ne b
lemma word_card : Fintype.card P.Word = P.count := P.card u_ne _

instance (b) : Nonempty (P.Half b) := Fintype.card_pos_iff.mp (by rw [P.half_card]; exact NeZero.pos _)
instance : Nonempty P.Word := Fintype.card_pos_iff.mp (by rw [P.word_card]; exact NeZero.pos _)

lemma orthogonality [DecidableEq P.Word] (b) (q r : P.Word) :
    (∑ s : P.Half b, Grid.chi P.m (r.val - q.val) s.val) =
      if q = r then (P.count:ℂ) else 0 := by
  classical
  have ne : r.val - q.val + P.inc t ≠ 0 := by
    intro h
    have e := congrArg (Grid.chi P.m (P.inc u)) h
    rw [Bichar.add_right,Bichar.sub_right,
      (Grid.half_false ..).mp q.prop,(Grid.half_false ..).mp r.prop,
      chi_inc,P.cut_inc,Grid.chi_swap] at e
    exact sep (by simpa using e)
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  refine (Grid.half_sum (P.two t) ne b).trans ?_
  simp only [sub_eq_zero,Subtype.val_inj,eq_comm (a:=r)]
  split
  · exact_mod_cast P.twice_count.symm
  · rw [mul_zero]

private lemma tag (s) :
    Grid.chi 2 t (mark (P.half s)) = Grid.chi 2 t (P.cut s) := by
  rw [←P.chi_inc,Grid.chirp (P.two t)]
  change _ = Grid.sign (P.half s)
  cases P.half s
  · simp [mark,Grid.sign]
  · simpa [mark,(Grid.half_true ..).mpr sep] using Grid.chirp t.killed u

lemma mark_diff (s r) :
    (mark (P.half s)).val - (mark (P.half r)).val = P.a • (s-r).val ∨
    (mark (P.half s)).val - (mark (P.half r)).val = t.val + P.a • (s-r).val := by
  rcases Grid.half_kernel (s := mark (P.half s) - mark (P.half r) - P.cut (s-r)) t_ne
    (by rw [Bichar.sub_right,Bichar.sub_right,P.tag,P.tag,map_sub,Bichar.sub_right]
        exact div_self (by simp))
    with e|e
  · exact .inl (congrArg Subtype.val (sub_eq_zero.mp e))
  · exact .inr (congrArg Subtype.val (sub_eq_iff_eq_add.mp e))

end Palette
end Job
end OAI.NumberTheory.RankCircuits.EC
