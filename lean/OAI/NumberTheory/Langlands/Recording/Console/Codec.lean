module

public import OAI.NumberTheory.Langlands.Recording.Console.Split

/-! Selecting a fiber relation, with rank-optimal correction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {C : Ac.{0}} [Abel C] {X V : C}

/-- A partial section: image in R; first coordinate honored whenever feasible. -/
structure Codec (f : Mor V X) (R : Sb V) (s : Mor X V) : Prop where
  range : s.range ≤ R
  valid : R.incl ≫ₐ f ≫ₐ s ≫ₐ f = R.incl ≫ₐ f

variable [Measured C]

private theorem loss {Y : C} (R T : Sb V)
    (a : Mor X V) (h : a.range ≤ R) (b : Mor V Y) (z : T.incl ≫ₐ b = 0) :
    (len C).rk (a ≫ₐ b) ≤ gap R T := by
  have e : a ≫ₐ b = R.lift a h ≫ₐ
      (R.incl ≫ₐ T.proj) ≫ₐ T.desc b (Mor.le_ker_iff.mpr z) := by
    rw [Mor.seq_assoc,T.proj_desc, ← Mor.seq_assoc,R.lift_incl]
  rw [e,Sb.gap_eq_rk]
  exact ((len C).rk_seq_le_right ..).trans ((len C).rk_seq_le_left ..)

variable [Tensor C] [Flex C]

private theorem inverse (f : Mor V X) : ∃ k, f ≫ₐ k ≫ₐ f = f := by
  obtain ⟨k,g,_⟩ := solve f.range.incl_monic f.factor_epic (aid _) 0
  refine ⟨k,?_⟩
  calc
    _ = f.factor ≫ₐ (f.range.incl ≫ₐ k ≫ₐ f.factor) ≫ₐ f.range.incl := by
      simp only [Mor.seq_assoc,Mor.factor_incl]
      rw [← Mor.seq_assoc f.factor,Mor.factor_incl]
    _ = _ := by rw [g,Mor.aid_seq,Mor.factor_incl]

theorem Codec.correct {f : Mor V X} {R : Sb V} {s} (h : Codec f R s) (T : Sb V) :
    ∃ u, Codec f T u ∧ (len C).rk (s - u) ≤ dist R T := by
  obtain ⟨r,h₀⟩ := Flex.retract _ T.incl_monic
  let e := T.incl ≫ₐ f
  obtain ⟨k,hk⟩ := inverse e
  let w := s ≫ₐ r
  let spill := s - w ≫ₐ T.incl
  let d := aid X - s ≫ₐ f
  let add := spill ≫ₐ f + k ≫ₐ e ≫ₐ d
  let u := (w + add ≫ₐ k) ≫ₐ T.incl
  have eq : e ≫ₐ add = e - e ≫ₐ w ≫ₐ e := by
    have j : e ≫ₐ k ≫ₐ e ≫ₐ d = e ≫ₐ d := by
      simpa only [Mor.seq_assoc] using congrArg (· ≫ₐ d) hk
    unfold add
    rw [Mor.seq_add,j]
    unfold spill d
    simp only [Mor.sub_seq,Mor.seq_sub,Mor.seq_assoc,Mor.seq_aid]
    change (e ≫ₐ s ≫ₐ f - e ≫ₐ w ≫ₐ e) + _ = _
    abel
  have v : T.incl ≫ₐ f ≫ₐ u ≫ₐ f = e := by
    rw [← Mor.seq_assoc]
    change e ≫ₐ ((w + add ≫ₐ k) ≫ₐ T.incl) ≫ₐ f = e
    rw [Mor.seq_assoc (w+_)]
    change e ≫ₐ (w + add ≫ₐ k) ≫ₐ e = _
    rw [Mor.add_seq,Mor.seq_add,Mor.seq_assoc add, ← Mor.seq_assoc e add,eq,Mor.sub_seq]
    simp [hk]
  refine ⟨u,⟨(Mor.range_seq_le ..).trans (le_of_eq (Sb.range_incl T)),v⟩,?_⟩
  have p : (len C).rk spill ≤ gap R T := by
    have b : T.incl ≫ₐ (aid V - r ≫ₐ T.incl) = 0 := by
      rw [Mor.seq_sub, ← Mor.seq_assoc,h₀]; simp
    simpa only [spill,w,Mor.seq_sub,Mor.seq_aid,Mor.seq_assoc] using
      loss R T s h.range _ b
  have q : (len C).rk (e ≫ₐ d) ≤ gap T R := by
    have b : R.incl ≫ₐ f ≫ₐ d = 0 := by simp [d,Mor.seq_sub,h.valid]
    unfold e; rw [Mor.seq_assoc]
    exact loss T R _ (le_of_eq (Sb.range_incl T)) _ b
  have du : s - u =
      spill ≫ₐ (aid V - f ≫ₐ k ≫ₐ T.incl) -
      k ≫ₐ (e ≫ₐ d) ≫ₐ k ≫ₐ T.incl := by
    unfold u add
    rw [Mor.seq_sub spill,Mor.seq_aid]
    simp only [Mor.add_seq,Mor.seq_assoc]
    unfold spill
    abel
  rw [du]
  exact ((len C).rk_sub_le ..).trans (add_le_add (((len C).rk_seq_le_left ..).trans p)
    (((len C).rk_seq_le_right ..).trans (((len C).rk_seq_le_left ..).trans q)))

end OAI.NumberTheory.Langlands.Recording.Console
