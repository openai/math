module

public import OAI.NumberTheory.RankCircuits.Spectral.Weft
public import OAI.NumberTheory.RankCircuits.EC.Localize

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC

variable {E : Env} {J : Job E}

def Weft.neg (w : Weft J) : Weft J where
  a := -w.a
  b := -w.b
  c := -w.c
  d := -w.d
  ha := w.ha.neg
  hb := w.hb.neg
  hc := w.hc.neg
  hd := w.hd.neg
  eqn := by rw [← neg_add, ← neg_add, map_neg, map_neg, w.eqn]
  disj₁ := by rw [map_neg, map_neg]; exact neg_injective.ne w.disj₁
  disj₂ := by rw [map_neg, map_neg]; exact neg_injective.ne w.disj₂

theorem Fresh.smul_ne {a : Z} (h : Fresh J a) {n : ℕ} (hn : n ∣ J.d) :
    n • pr a ≠ 0 :=
  fun hz => h.2 (grid_le_main J (grid_mono hn (mem_grid.mpr hz)))

theorem Weft.localizes (w : Weft J) (ne : pr w.a ≠ pr w.b) {n} [NeZero n] (hn : n ∣ J.d) :
    E.T.Localizes 4 (fun x : Grid n => w.pencil.val x) := by
  exact E.T.localizes_pair ne (w.ha.smul_ne hn) (w.hb.smul_ne hn) w.pencil.num_sec

variable (J : Job E)

lemma fresh_multiple_ne {n m : ℤ} (hne : n-m ≠ 0) (h : (n-m).natAbs ≤ 100) :
    pr (n • J.b.up) ≠ pr (m • J.b.up) := by
  rw [Ne, ← sub_eq_zero, ← map_sub, ← sub_smul]
  simpa using (fresh_multiple J _ hne h).smul_ne (one_dvd _)

def primary : Weft J where
  a := (-4:ℤ) • J.b.up
  b := (2:ℤ) • J.b.up
  c := (-3:ℤ) • J.b.up
  d := (1:ℤ) • J.b.up
  ha := fresh_multiple J _ (by decide) (by decide)
  hb := fresh_multiple J _ (by decide) (by decide)
  hc := fresh_multiple J _ (by decide) (by decide)
  hd := fresh_multiple J _ (by decide) (by decide)
  eqn := by rw [← add_smul, ← add_smul]; rfl
  disj₁ := fresh_multiple_ne J (by decide) (by decide)
  disj₂ := fresh_multiple_ne J (by decide) (by decide)

def basicWeft : Bool → Weft J
  | true => primary J
  | false => (primary J).neg

/-- Canonical pair of test letters. Labels −2b (true) and 2b (false). -/
def basic (s : Bool) : Test J := (basicWeft J s).test

lemma basic_label (s : Bool) :
    (basic J s).label = (if s then -2 else (2:ℤ)) • J.b.up := by
  cases s
  · change -((-4:ℤ) • _) + -((2:ℤ) • _) = _
    rw [← neg_add, ← add_smul, ← neg_smul]
    rfl
  · change (-4:ℤ) • _ + (2:ℤ) • _ = _
    rw [← add_smul]
    rfl

lemma basic_label_ne :
    pr (basic J true).label ≠ pr (basic J false).label := by
  rw [basic_label, basic_label]
  exact fresh_multiple_ne J (by decide) (by decide)

lemma basic_label_neg :
    (basic J false).label = -(basic J true).label := by
  rw [basic_label, basic_label, ← neg_smul]
  rfl

lemma basic_localizes (s : Bool) {n} [NeZero n] (hn : n ∣ J.d) :
    E.T.Localizes 4 (fun x : Grid n => (basic J s).toPencil.val x) := by
  apply (basicWeft J s).localizes _ hn
  have h : pr (primary J).a ≠ pr (primary J).b :=
    fresh_multiple_ne (n := -4) (m := 2) J (by decide) (by decide)
  cases s
  · change pr (-_) ≠ pr (-_)
    rw [map_neg, map_neg]
    exact neg_injective.ne h
  · exact h

instance : Nonempty (Test J) := ⟨basic J true⟩

end OAI.NumberTheory.RankCircuits.Spectral
