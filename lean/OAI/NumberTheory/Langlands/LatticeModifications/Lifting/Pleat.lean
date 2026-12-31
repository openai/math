module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormGenerate
public import OAI.NumberTheory.Langlands.NFlag.SbFlag
public import OAI.NumberTheory.Langlands.Shell

/-!
# Modification at a place according to a generic flag

There is no need for a split flag or even for a rationality hypothesis on
the flag. Use form generation directly. We recover the correct levels on
*clear* flags by testing against maps to and from pure forms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith

namespace Pleat

variable {R : Arith} {X Y Z : R.G} {n : ℕ} (v : R.Place)
  (L : Form X) (F : NFlag n (Sb X))

abbrev rays :=
  {u : Form.Dart X // ∃ i : ℕ, i ≤ n ∧ Toll v u.fee L u.map i ∧ u.map.range ≤ F.ge i}

def Good (M : Form X) : Prop :=
  Form.DartSpans L (fun u : rays v L F => u.val) M

variable [R.Complete]

theorem exists_good : ∃ M, Good v L F M :=
  Form.exists_spans (Toll.aid_iff.mp (Toll.id (Nat.cast_nonneg n))) (by
    rintro ⟨u,i,h,hh,_⟩
    exact hh.mono (Nat.cast_le.mpr h))

/-- Modify a form by a generic flag. Generate in each level i by arrows to that
level integral into L(i). No rationality of the level itself needed. -/
def modify := (exists_good v L F).choose

theorem good : Form.DartSpans L (fun u : rays v L F => u.val) (modify v L F) :=
  (exists_good v L F).choose_spec

theorem lower : L ≤ modify v L F := (good v L F).floor

theorem upper : modify v L F ≤ L.shift v n :=
  (good v L F).le (Toll.aid_iff.mp (Toll.id (Nat.cast_nonneg n))) (by
    rintro ⟨u,i,h,hh,_⟩
    exact hh.mono (Nat.cast_le.mpr h))

theorem kin : Kin v L (modify v L F) :=
  ⟨⟨0,Toll.zero.mpr ((Form.le_iff ..).mp (lower _ _ _))⟩, _, Toll.aid_iff.mpr (upper _ _ _)⟩

variable {v L F} {M : Form Y} {N : Form Z} {g : Mor X Y} {a : ℝ}

theorem lands {f : Mor Y X} {j : ℕ} (hj : j ≤ n)
    (t : Toll v M L f (j+a)) (e : f.range ≤ F.ge j) :
    Toll v M (modify v L F) f a := by
  have h : Toll v (M.shift v (-a)) L f j := t.shift (by linarith)
  have z := Form.Integral.shift v ((good v L F).mem ⟨⟨Y,M.shift v (-a),f⟩,j,hj,h,e⟩) (le_refl a)
  change ((M.shift _ _).shift _ _).Integral _ f at z
  rwa [Form.shift_shift, neg_add_cancel, Form.shift_zero] at z

theorem test (h : ∀ {Z} (N : Form Z) (f : Mor Z X) (i : ℕ),
    i ≤ n → Toll v N L f i → f.range ≤ F.ge i →
    Toll v N M (f ≫ₐ g) a) :
    Toll v (modify v L F) M g a := by
  apply (good ..).test
  · simpa only [Mor.aid_seq,Toll] using h L (aid X) 0 (by simp)
      (Toll.id (by simp)) (by simp)
  · rintro ⟨u,i,hi,t,e⟩
    exact h _ _ i hi t e

theorem jump {F' : NFlag n (Sb Y)} {c : ℕ}
    (t : Toll v L M g a) (h : NFlag.Loss g F F' c) :
    Toll v (modify v L F) (modify v M F') g (c+a) := by
  apply test
  intro Z N f i hi u e
  apply lands (j := i-c) ((Nat.sub_le ..).trans hi)
  · refine (u.seq t).mono ?_
    have z : (i : ℝ) ≤ ((i-c : ℕ) : ℝ)+c := by exact_mod_cast (show i ≤ i-c+c by omega)
    linarith
  · by_cases hc : c ≤ i
    · have m := Mor.sends_iff_push.mp (h (i-c))
      rw [Nat.sub_add_cancel hc] at m
      rw [Mor.range_seq]
      exact (g.push_mono e).trans m
    · rw [Nat.sub_eq_zero_of_le (by omega), F'.at_zero]; exact le_top

variable [Compatible R]

/-- Presentation of a clear level: inclusions and quotient arrows
to neutral forms. -/
structure Clear (L : Form X) (p : Sb X) : Prop where
  src : ∃ (Y : R.G) (M : Form Y) (i : Mor Y X), dawn M 0 = ⊤ ∧ M.Integral L i ∧ i.range = p
  tgt : ∃ (Y : R.G) (M : Form Y) (q : Mor X Y), dawn M 1 = ⊥ ∧ L.Integral M q ∧ q.ker = p

theorem clear_level (hv : v.weight = 1) (i : ℕ) (hi : i ≤ n)
    (t : Clear L (F.ge i)) :
    dawn (modify v L F) i = F.ge i := by
  apply le_antisymm
  · by_cases h : i = 0
    · rw [h,F.at_zero]; exact le_top
    obtain ⟨Y,Q,q,hQ,hq,e⟩ := t.tgt
    have h : Toll v (modify v L F) Q q (i-1) := by
      apply test
      intro Z N f j _ u r
      by_cases lo : j < i
      · refine (u.seq (Toll.zero.mpr hq)).mono ?_
        have : (j:ℝ)+1 ≤ i := by exact_mod_cast lo
        linarith
      · rw [Mor.range_le_ker_iff.mp ((r.trans (F.anti (by omega))).trans e.ge)]
        exact Form.integral_zero ..
    have z := (Mor.sends_iff_pull).mp (h.dawn_sends hv i)
    rwa [sub_sub_cancel,hQ,Mor.pull_bot,e] at z

  · obtain ⟨Y,Q,q,hQ,hq,e⟩ := t.src
    have h : Toll v Q (modify v L F) q (-i) :=
      lands hi (by simpa only [add_neg_cancel] using Toll.zero.mpr hq) e.le
    have z := Mor.sends_iff_push.mp (h.dawn_sends hv 0)
    rwa [hQ,Mor.push_top,e,zero_sub,neg_neg] at z

structure Spread (L : Form X) : Prop where
  low : dawn L 0 = ⊤
  high : dawn L 1 = ⊥

variable (F) (hv : v.weight = 1) (s : Spread L)

/-- Flag recovered from modification. -/
def fan : NFlag n (Sb X) where
  ge i := dawn (modify v L F) i
  anti _ _ h := dawn_anti _ (Nat.cast_le.mpr h)
  at_zero := by
    rw [Nat.cast_zero]
    exact top_unique (s.low.ge.trans (dawn_le (lower _ _ _) _))
  at_end := by
    apply bot_unique
    refine (dawn_le (upper _ _ _) _).trans ?_
    rw [dawn_shift hv]
    convert s.high.le using 2
    push_cast; ring

theorem fan_clear (h : ∀ i, Clear L (F.ge i)) :
    fan F hv s = F := by
  have ext : ∀ {G H : NFlag n (Sb X)}, G.ge = H.ge → G = H := by
    rintro ⟨⟩ ⟨⟩ h
    cases h; rfl
  refine ext (funext fun i => ?_)
  by_cases hi : i ≤ n
  · exact clear_level hv i hi (h i)
  · rw [NFlag.ge_eq_bot _ (by omega),NFlag.ge_eq_bot _ (by omega)]

theorem fan_loss {F' : NFlag n (Sb Y)} (s' : Spread M)
    {c k : ℕ} (t : Toll v L M g a) (h : NFlag.Loss g F F' c) (e : c+a ≤ k) :
    NFlag.Loss g (fan F hv s) (fan F' hv s') k := by
  intro i
  have m := ((jump t h).mono e).dawn_sends hv (i+k : ℕ)
  rw [show ((i+k:ℕ) : ℝ) - k = i by simp] at m
  exact m

/-- Independence of recovery under a clear comparison with loss c on
generic flags. -/
theorem fan_compare {H : NFlag n (Sb X)} (h : ∀ i, Clear L (H.ge i))
    {c : ℕ} (f : NFlag.Loss (aid X) F H c) (g : NFlag.Loss (aid X) H F c) :
    NFlag.Loss (aid X) (fan F hv s) H c ∧
    NFlag.Loss (aid X) H (fan F hv s) c := by
  rw [← fan_clear H hv s h]
  exact ⟨fan_loss _ _ _ _ (Toll.id le_rfl) f (by simp),
    fan_loss _ _ _ _ (Toll.id le_rfl) g (by simp)⟩

end Pleat

namespace Pleat

variable {R : Arith} [Compatible R] {C : Ac.{0}} [Abel C] (e : AF C R.G)

/-- A source of clear flags: an exact functor on neutral forms. -/
structure Bare where
  H (X) : Form (e X)
  move {X Y} (f : Mor X Y) : (H X).Integral (H Y) (e.map f)
  spread (X) : Spread (H X)
  exact : e.Exact

theorem Bare.clear (w : Bare e) {X} (p : Sb X) :
    Clear (w.H X) (e.sub p) where
  src := ⟨_, _, _, (w.spread _).low, w.move p.incl, rfl⟩
  tgt := ⟨_, _, _, (w.spread _).high, w.move p.proj,
    by rw [← w.exact.leftExact.sub_ker, p.ker_proj]⟩

end Pleat
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
