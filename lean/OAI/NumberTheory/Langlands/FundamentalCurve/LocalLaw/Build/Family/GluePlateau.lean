module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Market
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.GlueCalls

/-!
# Reading glue calls along a long axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

namespace Family

variable (F : Family D) (w z : Vec I) (i : I) (M : ℝ)

/-- The pair of clipped words, horizontally differenced, realizes this function. -/
def Pair (p q : List (Label D I)) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Box.inside w z i M, ∀ s ∈ Box.inside w z i M,
    gap ((F.box w).clip z p M t) ((F.box w).clip z q M s) = F.token w z i * f (t-s)

def single {M} (m : Im M) (a) := m.expect (fun x => put a x)

theorem pair_nil (hM : 0 ≤ M) {p} {m : Im M} {μ : Measure ℝ}
    (h : (F.box w).ClipLaw z i M p μ) (k : Mimics m μ) :
    F.Pair w z i M p [] (single m) := by
  intro t ht s hs
  have b : (F.box w).clip z [] M s = (F.box w).level z s := by
    rw [Box.clip,Box.tests_nil,RMap.one_img]
    exact sup_eq_left.mpr ((F.cost w z).mono (sub_le_self _ hM))
  rw [b,h.call _ ht _ hs]
  exact congrArg _ (k _ (continuous_put continuous_const continuous_id))

def On (p : List (Label D I)) (S : Set I) : Prop :=
  ∀ x ∈ p, x.i ∈ S ∧ x.j ∈ S ∧ x.i ≠ x.j

theorem pairs (hM : 0 ≤ M) {p q : List (Label D I)} {S T : Set I}
    (d : S ∩ T ⊆ {i}) (hp : On p S) (hq : On q T) :
    ∃ m n : Im M,
      F.Pair w z i M p [] (single m) ∧
      F.Pair w z i M q [] (single n) ∧
      F.Pair w z i M p q (double m n) := by
  obtain ⟨μ,ν,h,k,e⟩ := F.good.glue _ w.pos z z.pos i M hM _ _ d _ _ hp hq
  have := h.prob; have := k.prob
  obtain ⟨m,h'⟩ := mimic hM μ h.ae
  obtain ⟨n,k'⟩ := mimic hM ν k.ae
  refine ⟨m,n,F.pair_nil _ _ _ _ hM h h', F.pair_nil _ _ _ _ hM k k',?_⟩
  intro t ht s hs
  rw [e _ ht _ hs,← h'.double_eq k']
  rfl

def peek (p) :=
  (F.acts w p).img (F.cost w z) (roll (-M) (F.cost w z))

theorem peek_cut (p) (t) : (F.peek w z M p).cut t = (F.box w).clip z p M t := by
  rw [peek,acts,Ground.cut_img,Flag.cut_roll, ← sub_eq_add_neg]
  rfl

variable {F w z i M} {p q : List (Label D I)}

theorem Pair.error {f} (h : F.Pair w z i M p q f) (hM : 0 ≤ M) (a)
    {m} (hm : m = M+|a|) (g : w.fringe z i m < 1) :
    |gap (roll a (F.peek w z M p)) (F.peek w z M q) - f a| ≤
      w.fringe z i m * (m - -m) := by
  obtain ⟨lo,hi⟩ := abs_le.mp (le_refl |a|)
  refine plateau g le_rfl (by simp) (by linarith) ?_ ?_ ?_
  · have e : F.peek w z M p ≤ F.cost w z := (Clip.img_le ..).trans
      (sup_le le_rfl (by simpa using roll_mono (neg_nonpos.mpr hM) (F.cost w z)))
    exact ((roll a).monotone e).trans (roll_mono (by linarith) _)
  · exact (roll_mono (by linarith : -m ≤ -M) _).trans (Clip.le_img ..)
  · intro t ht
    have u : t+a ∈ Box.inside w z i M := Vec.inside ht _ _ (by linarith) (by linarith)
    have v : t ∈ Box.inside w z i M := by
      simpa using Vec.inside ht 0 M (by linarith) (by linarith)
    rw [Flag.cut_roll,peek_cut,peek_cut,h _ u _ v,add_sub_cancel_left]

open UL

variable {N : Type} {u : Ultrafilter N} {W : N → Vec I}
  {E : Edges D I} {C : Chart (F.center W z u) E.mean}

def OpenWord (C : Chart (F.center W z u) E.mean) (M : ℝ) (p : List (Label D I))
    (s : E.space → ℝ) :=
  Reads C (p.map (F.ask W z u)).prod s ∧ ∀ x, s x ≤ M

theorem OpenWord.of_zero (hM : 0 ≤ M) : OpenWord C M [] 0 :=
  ⟨Reads.one,fun _ => hM⟩

variable {s t : E.space → ℝ}

theorem OpenWord.peek (h : OpenWord C M p s) :
    ∃ x, Obs x (fun n => F.peek (W n) z M p) ∧ C.reads x (-s) := by
  have r := h.1
  unfold ask at r
  rw [← clip_list (fun n => F.act (W n))] at r
  simp_rw [← F.acts_prod] at r
  refine ⟨_, (obs_base u _).img ((obs_base u _).rolls _) _, ?_⟩
  have k := r.img C.base (C.shift C.base (-M))
  rw [zero_sub,sup_eq_left.mpr (fun x => by simpa using neg_le_neg (h.2 x))] at k
  exact k

theorem limit_pair (left : OpenWord C M p s) (right : OpenWord C M q t)
    (hM : 0 ≤ M) (l : Long u W z i) {f : N → ℝ → ℝ}
    (h : ∀ n, F.Pair (W n) z i M p q (f n)) (a : ℝ) :
    Tendsto (fun n => f n a) u (𝓝 (E.mean.expect (fun x => put a (s x-t x)))) := by
  obtain ⟨x,hx,r⟩ := left.peek
  obtain ⟨y,hy,k⟩ := right.peek
  have g := (hx.rolls a).gaps hy
  have e : gap (roll a x) y = E.mean.expect (fun x => put a (s x-t x)) := by
    rw [C.gap_eq (C.shift r a) k]
    apply Mean.congr
    intro; unfold put; simp; congr 1; ring
  rw [← e]
  let m := M+|a|
  have v := (l.fringe m).mul_const (m - -m)
  rw [zero_mul] at v
  suffices Tendsto (fun n => gap (roll a (F.peek (W n) z M p)) (F.peek (W n) z M q) - f n a)
      u (𝓝 0) by simpa using g.sub this
  refine squeeze_zero_norm' ?_ v
  filter_upwards [l.margin m] with n hn
  exact (h n).error hM a rfl hn

theorem limit_nil (left : OpenWord C M p s)
    (hM : 0 ≤ M) (l : Long u W z i) {m : N → Im M}
    (h : ∀ n, F.Pair (W n) z i M p [] (single (m n)))
    {r} (v : Tendsto m u (𝓝 r)) :
    PayEq E.mean s r Subtype.val := by
  intro a
  have w := limit_pair left (.of_zero hM) hM l h a
  simp only [Pi.zero_apply,sub_zero] at w
  exact tendsto_nhds_unique w ((Mean.continuous_expect _).continuousAt.tendsto.comp v)

theorem word_glue (left : OpenWord C M p s) (right : OpenWord C M q t)
    (hM : 0 ≤ M) (l : Long u W z i) {S T : Set I}
    (d : S ∩ T ⊆ {i}) (hp : On p S) (hq : On q T) (a) :
    E.mean.expect (fun x => put a (s x-t x)) =
      E.mean.expect (fun x => E.mean.expect (fun y => put a (s x-t y))) := by
  choose m n h k j using fun r => F.pairs (W r) z i M hM d hp hq
  obtain ⟨_,v⟩ := exists_lim u m
  obtain ⟨_,w⟩ := exists_lim u n
  rw [pair_pay left.1.continuous continuous_subtype_val right.1.continuous continuous_subtype_val
    (limit_nil left hM l h v) (limit_nil right hM l k w)]
  exact tendsto_nhds_unique (limit_pair left right hM l j a)
    ((continuous_double a).continuousAt.tendsto.comp (v.prodMk_nhds w))

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
