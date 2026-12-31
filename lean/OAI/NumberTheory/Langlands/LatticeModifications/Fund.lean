module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seek
import OAI.NumberTheory.Langlands.LatticeModifications.Sense

/-!
# Funding a campaign from pairwise leads

We can solve the arithmetic point jet task on a whole campaign
provided we can solve a rather one-sided problem for each pair:
a sieve strong at both and cheap (fixed allowed excess) at one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter

variable {B : Backdrop} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {I : Type} {T : I → WireSys B.N} {w : I → Sigils}
  {U : UFrame I}

lemma Mission.Run.Works.sup {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
    {r : Run T o l y} (h : r.Works U) {x x' : ∀ i, B.Cuts S (T i) (w i)} {z z' : r.Actual w}
    (hx : r.Takes U x z) (hx' : r.Takes U x' z') :
    r.Takes U (x ⊔ x') (fun j => z j ⊔ z' j) := by
  filter_upwards [hx,hx',h] with _ x y h using h.sup x y

namespace Seek.Session

abbrev Full (s : Session S T w) (U : UFrame I) :=
  s.job.Full (s.run.during U) s.yaw

namespace Live

variable {s : Session S T w} (h : s.Live U)
variable {x x' : Answer S T w} {η θ : ℝ}
include h


lemma strong_mono (e : x ≤ x') (p : s.strong U x) :
    s.strong U x' := by
  have swap := h.works.sup (h.works.takes x) (h.works.takes x')
  rw [sup_eq_right.mpr e] at swap
  refine (h.strong_iff swap).mpr (p.like h.yaw ?_)
  intro ε he
  filter_upwards [h.now.pos] with i hi using
    (gap_nonpos.mpr le_sup_left).trans (mul_pos he hi.1).le

lemma sup (f : s.Full U) (p : s.strong U x) (q : s.small U x η)
    (p' : s.strong U x') (q' : s.small U x' θ) :
    s.small U (x ⊔ x') (η + θ) := by
  apply (h.small_iff (h.works.sup (h.works.takes x) (h.works.takes x'))).mpr
  intro ε he
  filter_upwards [p.deep.near p'.deep f q _ (half_pos he), q' _ (half_pos he)]
    with i hi hi'
  rw [gap_eq] at hi
  exact (sub_le_iff_le_add.mp hi).trans ((add_le_add le_rfl hi').trans_eq (by ring))

end Live

/-- One-sided two-mission fee. -/
def Leads (s : Session S T w) (U : UFrame I) (t : Session S T w) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x, s.strong U x ∧ s.small U x η ∧ t.strong U x


theorem funded {ι : Type} [Finite ι] {r : ι → Session S T w}
    (l : ∀ i, (r i).Live U) (f : ∀ i, (r i).Full U)
    (h : ∀ i j, (r i).Leads U (r j)) :
    Funded U r where
  live := l
  sensor η he i := by
    classical
    have lead (A : Finset ι) : ∃ x, (r i).strong U x ∧ (r i).small U x η ∧
        ∀ j ∈ A, (r j).strong U x := by
      induction A using Finset.induction_on generalizing η with
      | empty =>
        obtain ⟨x,p,q,_⟩ := h i i η he
        exact ⟨x,p,q,by simp⟩
      | @insert j A _ ih =>
        obtain ⟨x,p,q,k⟩ := ih _ (half_pos he)
        obtain ⟨y,a,b,c⟩ := h i j _ (half_pos he)
        refine ⟨x ⊔ y, (l i).strong_mono le_sup_left p,
          (add_halves η) ▸ (l i).sup (f i) p q a b, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl|hm
        · exact (l _).strong_mono le_sup_right c
        exact (l _).strong_mono le_sup_left (k m hm)
    let := Fintype.ofFinite ι
    obtain ⟨x,-,a,b⟩ := lead Finset.univ
    exact ⟨x,fun j => b j (Finset.mem_univ _), a⟩

end Seek.Session
end OAI.NumberTheory.Langlands.LatticeModifications

