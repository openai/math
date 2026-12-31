module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.BoxCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Pad

/-!
# Adding passive axes

Unlike the width-asymptotic arguments, mesh approximation here can go to
zero in one fixed box. In particular ordinary-price pay is *exactly*
consistent under cylinder embeddings even at finite width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {J K : Type} [Fintype J] [Fintype K]

/-- A joint padding. -/
structure Joint (F : Family D) (u : Vec I) (v : Vec J) (w : Vec K)
    (e : I ↪ K) (f : J ↪ K) where
  pair : IndepPair (F.box u).L (F.box v).L (F.box w).L
  bij : Function.Bijective (Sum.elim e f)
  width (j) : w (f j) = v j
  left : (F.box u).Pads (F.box w) e pair.left
  right : (F.box v).Pads (F.box w) f pair.right

def Family.joint (F : Family D) (u : Vec I) (v : Vec J) (w : Vec K)
    (e : I ↪ K) (f : J ↪ K) (h : Function.Bijective (Sum.elim e f))
    (he : ∀ i, w (e i) = u i) (hf : ∀ j, w (f j) = v j) :
    Joint F u v w e f :=
  let p := F.good.pad _ u.pos _ v.pos _ w.pos e f h he hf
  ⟨p.choose,h,hf,p.choose_spec.1,p.choose_spec.2⟩


structure Mesh (v : Vec J) where
  y : Vec J
  δ : ℝ
  pos : 0 < δ
  n : ℕ
  cover : y.linear v ≤ n * δ

def mesh (v y : Vec J) (δ : ℝ) (h : 0 < δ) : Mesh v :=
  ⟨y,δ,h,⌈y.linear v / δ⌉₊, (div_le_iff₀ h).mp (Nat.le_ceil _)⟩

variable {F : Family D} {u : Vec I} {v : Vec J} {w : Vec K} {e : I ↪ K} {f : J ↪ K}

namespace Mesh

variable (m : Mesh v)

def age (j : ℕ) := j * m.δ

theorem mono : Monotone m.age :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) m.pos.le

theorem nonneg (j) : 0 ≤ m.age j := mul_nonneg (Nat.cast_nonneg _) m.pos.le

theorem approx {x} (hx : x ∈ Icc (-v.val) 0) :
    ∃ j, j ≤ m.n ∧ -m.age j ≤ m.y.linear x ∧ m.age j ≤ -m.y.linear x + m.δ := by
  obtain ⟨h,k⟩ := m.y.range hx
  refine ⟨⌈-m.y.linear x / m.δ⌉₊, Nat.ceil_le.mpr
    ((div_le_iff₀ m.pos).mpr (by linarith [m.cover])), ?_, ?_⟩
  · have b := (div_le_iff₀ m.pos).mp (Nat.le_ceil (-m.y.linear x / m.δ))
    unfold age
    linarith only [b]
  · have b := Nat.ceil_lt_add_one (div_nonneg (neg_nonneg.mpr k) m.pos.le)
    have d := mul_le_mul_of_nonneg_right b.le m.pos.le
    rwa [add_mul,div_mul_cancel₀ _ m.pos.ne',one_mul] at d

end Mesh


namespace Joint

variable (P : Joint F u v w e f) (m : Mesh v)

def stair : Stair (F.field u) (F.field v) (F.field w) where
  pair := P.pair
  shelf i := (F.cost v m.y).cut (m.age i)
  n := m.n
  mono := (F.cost v m.y).mono.comp m.mono
  top := by
    apply top_unique
    rw [F.cut]
    change (⊤ : (F.box v).L) ≤ _
    rw [← (F.box v).cube.cut_univ]
    apply cut_le _ .univ (m.y.upper _)
    filter_upwards [(F.box v).ae_mem] with x hx _ using (neg_le_neg m.cover).trans (m.y.range hx).1

theorem link (l : Label D I) :
    (P.stair m).Link ((F.box u).test l) ((F.box w).test (l.map e)) :=
  ⟨P.left.img l,P.left.pre l⟩

def pad (c : ℝ) (h : 0 ≤ c) :=
  (P.stair m).pad (fun i => m.age i * c)
    (fun _ _ k => mul_le_mul_of_nonneg_right (m.mono k) h)

theorem links (c : ℝ) (h : 0 ≤ c) (l) :
    (P.pad m c h).Links (F.act u l) (F.act w (l.map e)) :=
  (P.link m l).links _


theorem list (c : ℝ) (h : 0 ≤ c) (l : List (Label D I)) :
    (P.pad m c h).Links (F.acts u l) (F.acts w (l.map (Label.map e))) := by
  rw [F.acts_prod,F.acts_prod]
  induction l with
  | nil => exact .one
  | cons p _ ih => exact (P.links m c h p).mul ih

/-- Assemble cube cuts. -/
theorem cube (s : ℕ → Set (I → ℝ)) (hs : ∀ i, UpperEvent (s i)) :
    let t := ⋃ i ∈ Finset.range (m.n+1),
      {x | x ∘ e ∈ s i} ∩ {x | x ∘ f ∈ m.y.sub (m.age i)}
    UpperEvent t ∧
      (P.stair m).stack (fun i => (F.box u).cube.cut (s i)) = (F.box w).cube.cut t := by
  have h i : UpperEvent {x | x ∘ e ∈ s i} :=
    (hs i).preimage (f := fun x => x ∘ e) (Measurable.of_eval (fun _ => measurable_pi_apply _))
      (fun _ _ a j => a (e j))
  have k i : UpperEvent {x | x ∘ f ∈ m.y.sub (m.age i)} :=
    (m.y.upper _).preimage (f := fun x => x ∘ f)
      (Measurable.of_eval (fun _ => measurable_pi_apply _)) (fun _ _ a j => a (f j))
  obtain ⟨a,b⟩ := cut_union (F.box w).cube (Finset.range (m.n+1)) _ (fun i => (h i).inter (k i))
  refine ⟨a, Eq.trans ?_ b.symm⟩
  unfold Stair.stack Stair.part
  refine Finset.sup_congr rfl fun i _ => Eq.trans ?_ ((F.box w).cube.cut_inter (h i) (k i)).symm
  exact congrArg₂ (· ⊓ ·) (P.left.cube (hs i)) (P.right.cube (m.y.upper _))

/-- Passive prices a common multiple of the meshed system. -/
theorem approx (c : ℝ) (hc : 0 ≤ c) (z : Vec I) (r : Vec K)
    (he : ∀ i, r (e i) = z i) (hf : ∀ j, r (f j) = c * m.y j) :
    roll (-(m.δ*c)) (F.cost w r) ≤ (P.pad m c hc).map (F.cost u z) ∧
      (P.pad m c hc).map (F.cost u z) ≤ F.cost w r := by
  have lin x : r.linear x = z.linear (x ∘ e) + c * m.y.linear (x ∘ f) := by
    unfold Vec.linear
    rw [← P.bij.sum_comp, Fintype.sum_sum_type,Finset.mul_sum]
    simp [he,hf,mul_assoc]
  rw [Flag.le_iff,Flag.le_iff, ← forall_and]
  intro t
  simp only [pad, Stair.pad, Stair.cut, Flag.cut_roll,F.cut]
  obtain ⟨a,b⟩ := P.cube m _ (fun i => z.upper (t + -(m.age i * c)))
  rw [b]
  constructor

  · apply cut_le _ (r.upper _) a
    filter_upwards [(F.box w).ae_mem] with x hx
    have hv : x ∘ f ∈ Icc (-v.val) 0 :=
      ⟨fun j => by simpa [P.width j] using hx.1 (f j), fun j => hx.2 (f j)⟩
    obtain ⟨i,hi,g,k⟩ := m.approx hv
    simp only [Vec.sub,mem_iUnion,mem_inter_iff,mem_ofPred,lin]
    exact fun h => ⟨i, by simpa, by linarith only [h,mul_le_mul_of_nonneg_left k hc], g⟩
  · apply Grid.cut_mono _ a (r.upper t)
    intro x
    simp only [Vec.sub,mem_iUnion,mem_inter_iff,mem_ofPred,lin]
    rintro ⟨i,-,g,k⟩
    linarith only [g,mul_le_mul_of_nonneg_left k hc]

end Joint

theorem pay_approx {L : Type} [Lattice L] [Ranked L] [Window L]
    {F : Clip L} (h : F.Stationary) {ε} {x y : L}
    (lo : roll (-ε) x ≤ y) (hi : y ≤ x) (c) :
    |F.pay x c - F.pay y c| ≤ ε := by
  simp only [Clip.pay,gap_of_le (F.le_img ..)]
  have a := rk_mono lo
  have b := rk_mono hi
  have d := rk_mono (F.img_mono ((roll c).monotone hi) hi)
  have e := rk_mono (F.img_mono ((roll c).monotone lo) lo)
  rw [rk_roll] at a
  rw [roll_roll,add_comm,← roll_roll,h.img_roll,rk_roll] at e
  rw [abs_le]
  constructor <;> linarith


omit [Fintype I] [Fintype K] in
theorem bij_complement (e : I ↪ K) :
    Function.Bijective (Sum.elim e (Subtype.val : ((range e)ᶜ : Set K) → K)) := by
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg _ (e.injective h)
    · exact (j.property ⟨_,h⟩).elim
    · exact (i.property ⟨_,h.symm⟩).elim
    · exact congrArg _ (Subtype.ext h)
  · intro k
    by_cases hk : k ∈ range e
    · obtain ⟨i,rfl⟩ := hk; exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr ⟨k,hk⟩, rfl⟩

theorem Family.pad_pay (F : Family D) (u z : Vec I) (w r : Vec K) (e : I ↪ K)
    (hu : ∀ i, w (e i) = u i) (hz : ∀ i, r (e i) = z i)
    (l : List (Label D I)) (c) :
    F.pay w r (l.map (Label.map e)) c = F.pay u z l c := by
  classical
  let f : ((range e)ᶜ : Set K) ↪ K := ⟨Subtype.val, Subtype.val_injective⟩
  let v := w.along f
  let P := F.joint u v w e f (bij_complement e) hu (fun _ => rfl)
  rw [← sub_eq_zero, ← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add, pay,pay]
  let m := mesh v (r.along f) ε hε
  rw [← (P.list m 1 zero_le_one l).pay]

  obtain ⟨lo,hi⟩ := P.approx m 1 zero_le_one z r hz fun _ => (one_mul _).symm
  rw [mul_one] at lo
  exact pay_approx ((F.field w).stationary _) lo hi _

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
