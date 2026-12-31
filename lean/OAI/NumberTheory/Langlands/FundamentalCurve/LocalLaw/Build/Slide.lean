module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.BoxPad

/-!
# Two covering properties and padding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

structure Slide {A : Ground} (g : RMap A.L) (x y : Flag A) (c cap : ℝ) : Prop where
  cover (t) (h : t+c < cap) : x.cut t ≤ g.img (x.cut (t+c))
  kernel (t) : g.pre ⊥ ⊓ y.cut t ≤ x.cut (t+c)

def Near {A : Ground} (a b : Flag A) (δ : ℝ) :=
  roll (-δ) a ≤ b ∧ b ≤ a

variable {A B C : Ground} {g : RMap A.L} {x y : Flag A} {c cap : ℝ}

theorem Near.lo {x y : Flag A} {δ} (h : Near x y δ) {s t} (e : s+δ ≤ t) :
    x.cut s ≤ y.cut t := by
  have k := Flag.le_iff.mp h.1 t
  rw [Flag.cut_roll] at k
  exact (x.mono (by linarith)).trans k

theorem Slide.close
    (approx : ∀ δ, 0 < δ → ∃ a b, Near x a δ ∧ Near y b δ ∧ Slide g a b c cap) :
    Slide g x y c cap where
  cover t h := (x.regular.img g).at_le fun s hs => by
    obtain ⟨u,tu,q⟩ := exists_between (lt_min h hs)
    obtain ⟨k,m⟩ := lt_min_iff.mp q
    obtain ⟨a,_,l,_,r⟩ := approx _ (sub_pos.mpr tu)
    apply (l.lo (by linarith : t + _ ≤ u-c)).trans
    apply (r.cover _ (by linarith)).trans
    exact g.img_mono ((Flag.le_iff.mp l.2 _).trans (x.mono (by linarith)))
  kernel t := x.regular.at_le fun s hs => by
    obtain ⟨_,_,l,m,r⟩ := approx _ (sub_pos.mpr hs)
    exact (inf_le_inf le_rfl (m.lo (by linarith : t + _ ≤ s-c))).trans
      ((r.kernel _).trans (by rw [sub_add_cancel]; exact Flag.le_iff.mp l.2 s))

theorem Slide.pad {s : Stair A B C} {k : RMap C.L} (h : Slide g x y c cap)
    (link : s.Link g k)
    (a : ℕ → ℝ) (ma : Monotone a) (nn : ∀ i, 0 ≤ a i) :
    Slide k ((s.pad a ma).map x) ((s.pad a ma).map y) c cap := by
  have anti (z : Flag A) (t) : Antitone (fun i => z.cut (t + -a i)) :=
    fun _ _ e => z.mono (by linarith [ma e])
  constructor
  · intro t ht
    simp only [Stair.pad, Stair.cut, Flag.cut_roll, link.stack_img (anti x (t+c))]
    refine s.stack_mono fun i _ => ?_
    rw [add_right_comm t c]
    exact h.cover _ (by linarith [nn i])
  · intro t
    simp only [Stair.pad, Stair.cut, Flag.cut_roll]
    rw [← link.kernel,← s.stack_inf antitone_const (anti y t)]
    exact s.stack_mono (fun i _ => by rw [add_right_comm t c]; exact h.kernel _)

namespace Family

abbrev Glide (F : Family D) (p : Label D I) (w z r : Vec I) (c cap : ℝ) :=
  Slide ((F.box w).test p) (F.cost w z) (F.cost w r) c cap

theorem glide_pad {J} [Fintype J] {F : Family D} (e : I ↪ J)
    (p : Label D I) (w z r : Vec J)
    (hr : ∀ j ∉ range e, r j = z j)
    (h : F.Glide p (w.along e) (z.along e) (r.along e) c cap) :
    F.Glide (p.map e) w z r c cap := by
  classical
  let f : ((range e)ᶜ : Set J) ↪ J := Function.Embedding.subtype _
  let P := F.joint (w.along e) (w.along f) w e f (bij_complement e) (fun _ => rfl) (fun _ => rfl)
  apply Slide.close
  intro δ d
  let m := mesh (w.along f) (z.along f) δ d
  let b (u : Vec J) := (P.pad m 1 zero_le_one).map (F.cost (w.along e) (u.along e))
  have n (u : Vec J) (e' : ∀ j ∉ range e, u j = z j) : Near (F.cost w u) (b u) δ := by
    have k := P.approx m 1 zero_le_one (u.along e) u (fun _ => rfl)
      (fun j => by rw [one_mul]; exact e' _ j.property)
    rw [mul_one] at k
    exact k
  exact ⟨_,_,n z (by intros; rfl), n r hr,
    Slide.pad h (P.link m p) _ _ (fun i => mul_nonneg (m.nonneg i) zero_le_one)⟩

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
