module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TuneCell
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Retuning markers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type}

namespace Station

def ByAddress (s : Station I) :=
  ∀ A B, s.trim A →
    (∀ᶠ i in s.U.f, ∀ t ∈ B i, ∃ r ∈ A i, t.addr = r.addr) → s.trim B

theorem byAddress_spare (s : Station I) (e : s.trim = RoleSpare s.U) :
    s.ByAddress := by
  intro _ _ a w
  rw [e] at a ⊢
  obtain ⟨_,f,g⟩ := a
  refine ⟨_,f,?_⟩
  filter_upwards [g,w] with _ g w t tB
  obtain ⟨_,r,u⟩ := w _ tB
  rw [u]
  exact g _ r

structure Retune (s : Station I) : Prop where
  tuned : ∀ᶠ i in s.U.f, (s.K i).Tuned s.F
  inflating : Inflating s.U s.K
  nonempty : s.F.Nonempty
  trim : s.ByAddress

variable {s : Station I}

private def Copy (A : Tokens) (m : Marker) (B : Tokens) (K : Kit) (F : Face) : Prop :=
  B.Plain ∧ B ⊆ K.tokens ∧ B.Fits F ∧ K.Marked B m ∧
    (∀ t ∈ B, t.addr = m.addr) ∧ B.width = A.width


/-- Exact rewrite in the marker's cell. -/
theorem Retune.replace (r : s.Retune) {A m x} (p : Mark s x A m) :
    ∃ B, OrdMark s x B m ∧ ∀ᶠ i in s.U.f,
      (∀ t ∈ B i, t.addr = (m i).addr) ∧ (B i).width = (A i).width := by
  have ne : ∀ᶠ i in s.U.f, (m i).word.Nonempty := by
    filter_upwards [p.marked] with i z
    have : (m i).slots.Nonempty := by rw [z.2]; exact s.F.slots_nonempty r.nonempty
    exact this.image _
  have b : ∀ᶠ i in s.U.f, ∀ c ∈ s.F, (A i).width c ≤ (m i).addr.n := by
    refine (eventually_all_finset _).mpr fun c _ => ?_
    obtain ⟨k,a⟩ := exists_nat_gt (x c + s.pad + 1)
    filter_upwards [p.width.upper c 1 one_pos,p.marked,p.allowed.valid,r.inflating k,ne]
      with i u z v h n
    obtain ⟨_,w⟩ := n
    rw [←Marker.addr_of_mem w]
    exact (u.trans a.le).trans (Nat.cast_le.mpr (h _ (v (z.1.subset w))))
  let B i : Tokens := Classical.epsilon fun B => Copy (A i) (m i) B (s.K i) s.F
  have cp : ∀ᶠ i in s.U.f, Copy (A i) (m i) (B i) (s.K i) s.F := by
    filter_upwards [p.allowed.valid,p.allowed.fits,p.marked,p.width.le,p.width.current,r.tuned,b,ne]
      with i k f z w u t b n
    have bd c : (A i).width c ≤ (m i).addr.n := by
      by_cases h : c ∈ s.F
      · exact b c h
      · rw [u _ h]; exact Nat.cast_nonneg _
    obtain ⟨_,l,j,g,q,e,h⟩ := t.reprint k z.1 n (p.white.nonneg.trans w) u bd
    apply Classical.epsilon_spec (p:=fun B => Copy (A i) (m i) B (s.K i) s.F)
    exact ⟨_,j.plain.union (m i).plain,Finset.union_subset l (z.1.subset.trans k),
      g.union (f.mono z.1.subset),e.marked,(fun _ w =>
        (Finset.mem_union.mp w).elim (q _) Marker.addr_of_mem),
      by rw [Tokens.width_union e.disjoint,h,Marker.width,add_zero]⟩
  have d := cp.mono fun _ h => h.2.2.2.2
  refine ⟨_,⟨⟨p.white,?_,⟨cp.mono fun _ h => h.2.1,cp.mono fun _ h => h.2.2.1⟩,?_,p.gate,?_⟩,
    cp.mono fun _ h => h.1⟩,d⟩
  · refine ⟨p.width.supports,?_,?_,?_⟩
    · filter_upwards [d,p.width.current] with _ h w; rwa [h.2]
    · filter_upwards [d,p.width.le] with _ h w; rwa [h.2]
    · intro _ _ e
      filter_upwards [d,p.width.upper _ _ e] with _ h w
      rw [h.2]
      exact w
  · filter_upwards [p.marked,cp] with _ z h using ⟨h.2.2.2.1,z.2⟩
  refine r.trim _ _ p.trim ?_
  filter_upwards [ne,d,p.marked] with _ ⟨_,w⟩ h z _ k
  exact ⟨_,z.1.subset w,(h.1 _ k).trans (Marker.addr_of_mem w).symm⟩

end Station

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
