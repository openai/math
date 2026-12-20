module

public import OAI.NumberTheory.ShaFiniteness.Flags.Reading
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra
public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface

/-!
# Adding packets under a price

The pairing adds exactly, by independence on blocks and tensorization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Ops
open Set hiding pair_comm
namespace TensorModel

variable {ι : Type} (I : ι → Set ℕ)

private def mask (J : Finset ι) : Set ℕ := ⋃ i ∈ J, I i

variable (hd : Pairwise (fun i j => Disjoint (I i) (I j)))

include hd in
private lemma disj {J : Finset ι} {i} (hi : i ∉ J) : Disjoint (I i) (mask I J) := by
  simp only [mask, disjoint_iUnion_right]
  exact fun _ hj => hd (ne_of_mem_of_not_mem hj hi).symm

section
variable {A : ι → Type} (r : ∀ i, TapeBits → A i)

private def joint (J : Finset ι) (x : TapeBits) (i : J) := r i x

private structure LocalFamily : Prop where
  bal : ∀ i, Balanced (r i)
  dep : ∀ i, DependsOn (r i) (I i)

namespace LocalFamily
variable {I r}

private lemma js (h : LocalFamily I r) (J) :
    DependsOn (joint r J) (mask I J) :=
  fun _ _ a => funext fun i => h.dep i (fun _ hk =>
    a _ (mem_iUnion₂.mpr ⟨i,i.prop,hk⟩))

include hd

private lemma jb (h : LocalFamily I r) (J) : Balanced (joint r J) :=
  Balanced.pi (fun i => h.bal i.val) (fun i => h.dep i.val)
    (fun _ _ ne => hd (fun e => ne (Subtype.ext e)))


variable [FlagTheory.{1}] {L : Type 1} [RankLat L] (m : Meter (F L))

private lemma add [DecidableEq ι] (h : LocalFamily I r)
    {i} {J : Finset ι} (hi : i ∉ J) :
    m.read (joint r (insert i J)) = cadd (m.read (r i)) (m.read (joint r J)) := by
  have both := (h.bal i).prod (h.jb hd J) (h.dep i) (h.js _) (disj I hd hi)
  rw [← m.read_prod both]
  apply m.read_congr (h.jb hd _) both
  intro x y
  simp only [funext_iff, Subtype.forall, joint, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · intro e
    exact ⟨e _ (.inl rfl), fun _ hj => e _ (.inr hj)⟩
  · rintro ⟨a,b⟩ j (rfl|hj)
    · exact a
    · exact b _ hj

private lemma all [Fintype ι] (h : LocalFamily I r) :
    m.read (fun x i => r i x) = m.read (joint r Finset.univ) := by
  apply m.read_congr (Balanced.pi h.bal h.dep hd) (h.jb hd _)
  intro x y
  simp [funext_iff, joint, Subtype.forall]

end LocalFamily
end


variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} {s : Site w B}
  (T : TensorModel s)

include hd

theorem pair_phi_joint [Fintype ι] {A C : ι → Type}
    (r : V → ∀ i, TapeBits → A i) (q : ∀ i, TapeBits → C i)
    (rb : ∀ v i, Balanced (r v i)) (rd : ∀ v i, DependsOn (r v i) (I i))
    (qb : ∀ i, Balanced (q i)) (qd : ∀ i, DependsOn (q i) (I i)) :
    pair (T.phi (fun v => s.meter.read (fun x i => r v i x)))
        (s.meter.read (fun x i => q i x)) =
      ∑ i, pair (T.phi (fun v => s.meter.read (r v i))) (s.meter.read (q i)) := by
  classical
  have hr (v) : LocalFamily I (r v) := ⟨rb v, rd v⟩
  have hq : LocalFamily I q := ⟨qb,qd⟩
  simp_rw [fun v => (hr v).all hd s.meter, hq.all hd s.meter]
  generalize (Finset.univ : Finset ι) = J
  induction J using Finset.induction_on with
  | empty => rw [s.meter.read_subsingleton (joint q ∅), pair_zero_right, Finset.sum_empty]
  | @insert i J hi ih =>
    simp_rw [fun v => (hr v).add hd s.meter hi, hq.add hd s.meter hi]

    have h := disj I hd hi
    have f v := s.meter.ch_read (rb v i) (rd v i)
    have g v := s.meter.ch_read ((hr v).jb hd J) ((hr v).js _)
    have a := T.ch_on (s.meter.ch_read (qb i) (qd i))
    have b := T.ch_on (s.meter.ch_read (hq.jb hd J) (hq.js _))
    rw [T.phi_add h f g, T.block.pair_rect h (T.phi_on f) (T.phi_on g) a b, ih, Finset.sum_insert hi]
    simp

end TensorModel
end OAI.NumberTheory.ShaFiniteness
