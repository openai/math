module

public import OAI.NumberTheory.Langlands.Hyper.Mark

/-!
# Bihomogeneous decomposition of a free extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k] [CharZero k]
  {A : Type} [Ring A] [Algebra k A] {a : Signed k A}
  {U : Type*} [AddCommGroup U] [Module k U] {g : Grade k U}

/-- Cochain scaling (zero differential). -/
abbrev Signed.twirl (a : Signed k A) (t : kˣ) : a.dga.Hom a.dga where
  toAlgHom := a.spin t
  degree := a.degree_scale t
  commute' _ := (map_zero (a.spin t)).symm

namespace Attach

variable (r : Attach a.dga g)

/-- Internal scaling; generator grade one larger than cochain degree. -/
abbrev twirl (t : kˣ) : r.Mark where
  c i := (t:k)^(i+1)
  f := a.twirl t
  eq x := by
    induction x using g.induction with
    | homog i x hx =>
      rw [hx.mark,map_smul]; exact ((r.degree.homog hx) t).symm
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

end Attach

namespace Free

variable (a g)

/-- Words homogeneous for cochain degree and internal grade, respectively. -/
inductive BiWord : ℤ → ℤ → Free a g → Prop
  | base {n x} (hx : a.Homog n x) : BiWord n n (base a g x)
  | gen {n x} (hx : g.Homog n x) : BiWord n (n+1) (gen a g x)
  | mul {n i m j x y} (hx : BiWord n i x) (hy : BiWord m j y) :
      BiWord (n+m) (i+j) (x*y)

variable {a g}

variable {n i : ℤ} {x : Free a g}

omit [CharZero k] in
lemma Word.bi {x} (hx : Word a g n x) : ∃ i, BiWord a g n i (q a g x) := by
  induction hx with
  | left hx => exact ⟨_, .base hx⟩
  | right hx => exact ⟨_, .gen hx⟩
  | mul _ _ hx hy =>
    rw [map_mul]
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    exact ⟨_, hx.mul hy⟩

omit [CharZero k] in
lemma BiWord.le (hx : BiWord a g n i x) : n ≤ i := by
  induction hx <;> omega

lemma BiWord.homog (hx : BiWord a g n i x) : (signed a g).Homog n x := by
  induction hx with
  | base hx => exact (incl a g).homog hx
  | gen hx => exact (degree_gen a g).pres hx
  | mul _ _ hx hy => exact (signed a g).homog_mul hx hy

lemma BiWord.base_aug (hx : BiWord a g n i x) (e : n = i) :
    Free.base a g (aug a g x) = x := by
  induction hx with
  | base hx => rw [aug_base]
  | gen => omega
  | mul hx hy ih jh =>
    have := hx.le
    have := hy.le
    rw [map_mul,map_mul,ih (by omega),jh (by omega)]

variable (r : Attach a.dga g)

lemma BiWord.act (hx : BiWord a g n i x) (t) :
    (r.twirl t).act x = (t:k)^i • x := by
  induction hx with
  | base hx =>
    rw [Attach.Mark.act_base,← map_smul]
    exact congrArg (Free.base _ _) (hx t)
  | gen hx => rw [Attach.Mark.act_gen,hx.mark,map_smul]
  | mul _ _ hx hy =>
    rw [map_mul,hx,hy,smul_mul_assoc,mul_smul_comm,zpow_add₀ t.ne_zero,mul_smul]

end Free

namespace Attach

variable (r : Attach a.dga g)

def internal : Grade k r.ExtAlg where
  scale t := (r.twirl t).act.toAlgHom.toLinearMap
  spanning P hom add x := by
    induction Free.comb a g x with
    | word hx => obtain ⟨i,hx⟩ := hx.bi; exact hom i _ (hx.act r)
    | add _ _ hx hy => exact add _ _ hx hy

variable {n i : ℤ}

lemma internal_base {x} (hx : a.Homog i x) :
    r.internal.Homog i (Free.base _ _ x) := (Free.BiWord.base hx).act r

lemma internal_gen {x} (hx : g.Homog i x) :
    r.internal.Homog (i+1) (Free.gen _ _ x) := (Free.BiWord.gen hx).act r

lemma internal_bi {x} (hx : Free.BiWord a g n i x) : r.internal.Homog i x :=
  hx.act r

lemma of_internal {x} (hx : r.internal.Homog i x) (P : r.ExtAlg → Prop)
    (word : ∀ n y, Free.BiWord a g n i y → P y)
    (add : ∀ y z, P y → P z → P (y+z)) : P x := by
  rw [← hx.proj_self]
  clear hx
  induction Free.comb a g x with
  | word hx =>
    obtain ⟨j,hx⟩ := hx.bi
    rw [(r.internal_bi hx).proj_eq]
    split
    · subst j; exact word _ _ hx
    · simpa using word _ _ (.base (a.homog_zero _))
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

lemma of_both {x} (hx : r.internal.Homog i x) (hc : r.dga.Homog n x)
    (P : r.ExtAlg → Prop) (word : ∀ y, Free.BiWord a g n i y → P y) (zero : P 0)
    (add : ∀ y z, P y → P z → P (y+z)) : P x := by
  rw [← hc.proj_self]
  refine r.of_internal hx (fun y => P (r.dga.proj n y)) ?_
    (fun _ _ h k => by rw [map_add]; exact add _ _ h k)
  intro j y h
  rw [show r.dga.proj n y = _ from h.homog.proj_eq n]
  split
  · subst j; exact word _ h
  · exact zero

lemma upper {x} (hx : r.internal.Homog i x) (hc : r.dga.Homog n x)
    (e : i < n) : x = 0 :=
  r.of_both hx hc (· = 0) (fun _ h => (e.not_ge h.le).elim) rfl
    (fun _ _ h k => by rw [h,k,add_zero])

lemma last {x} (hx : r.internal.Homog i x) (hc : r.dga.Homog i x) :
    Free.base _ _ (Free.aug a g x) = x :=
  r.of_both hx hc (fun y => Free.base _ _ (Free.aug a g y) = y)
    (fun _ h => h.base_aug rfl) (by simp) (fun _ _ h k => by rw [map_add,map_add,h,k])

variable {B : Type} [Ring B] [Algebra k B] {b : Signed k B}
  {V : Type*} [AddCommGroup V] [Module k V] {h : Grade k V}
  (s : Attach b.dga h) (f : a.dga.Hom b.dga)
  (u : U →ₗ[k] V) (hu : g.Degree h 0 u) (du : ∀ x, s.d (u x) = f (r.d x))

lemma map_internal : r.internal.Degree s.internal 0
    (r.map s f u hu du).toAlgHom.toLinearMap := by
  refine Grade.degree_zero_iff.mpr fun t x => ?_
  change (s.twirl t).act ((r.map s f u hu du) x) =
    r.map s f u hu du ((r.twirl t).act x)
  induction x using Free.induction a g with
  | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,map_mul,hx,hy]
  | base x =>
    rw [map_base,Mark.act_base,Mark.act_base,map_base]
    exact congrArg (Free.base _ _) (f.scale t x)
  | gen =>
    rw [map_gen,Mark.act_gen,Mark.act_gen,map_gen,hu.mark]

end Attach
end OAI.NumberTheory.Langlands.Hyper
