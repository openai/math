module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FairFundAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.PrefixSchedule

/-!
# Saddle construction

Arrange a target word with room to spare: just under the target
marker, place a bank of n markers, with a supply A ahead of
these to make the slow words. On the seed part use fresh tokens
and achieve prescribed widths exactly. The frozen part can
involve arbitrary signed contributions. No plentitude of roles is
needed since we have transverse freshness in batches.

Notation for words (overlaps vertical in the display):

    A    B            frozen
    ━━━━━━━━━━━━━━━━━━━━━━━   Z
         ━━━━━━━━━━━━━━━━━━   C
    ━━━━━━━━━                 W (for each j)
             ━━━━━━━━━━━━━━   Y

Here B includes the bank, W only the j-th marker of that bank
plus A.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm

open Supply PIT Filter

variable {I : Type} {M : Machine I}

structure Saddle (b : Farm M) (n : ℕ) where
  A : I → Tokens
  B : I → Tokens
  template : I → Marker

namespace Saddle

variable {b : Farm M} {n : ℕ} (s : Saddle b n)

def bank (i : I) : Bank := ⟨n,s.template i⟩
def g : Grain M.N := ⟨fun i => s.A i ∪ s.B i, b.x - b.frozen.width, b.P⟩
def a (j : Fin n) : Grain M.N :=
  ⟨fun i => s.B i \ (s.bank i).word j, b.c - b.frozen.width, b.P⟩

def C (i) := s.B i ∪ b.frozen.w i
def W (i) (j : Fin n) := s.A i ∪ (s.bank i).word j
def Z (i) := s.A i ∪ s.C i
def Y (i) (j : Fin n) := s.C i \ (s.bank i).word j

structure Placed (i : I) : Prop where
  fresh : Disjoint (s.A i ∪ s.B i) (b.frozen.w i ∪ b.reserve i)
  separation : Disjoint (s.A i) (s.B i)
  before : (b.st.K i).Before (s.A i) (s.bank i).union
  slowBank : (s.bank i).union ⊆ s.B i
  rate : (s.template i).For b.F
  gated : b.st.Gate (s.template i)
  widthA : (s.A i).width = b.x - b.c
  widthB : (s.B i).width = b.c - b.frozen.width

structure Ripe : Prop where
  fair : b.Fair
  usage : Usage b.U b.st.K b.F b.roles s.g.w
  placed : ∀ᶠ i in b.U.f, s.Placed i

variable {s} {i : I}

namespace Placed

lemma frozen (h : s.Placed i) : Disjoint (s.g.w i) (b.frozen.w i) :=
  h.fresh.mono_right Finset.subset_union_left

lemma spareB (h : s.Placed i) : Disjoint (s.B i) (b.frozen.w i) :=
  h.frozen.mono_left Finset.subset_union_right

lemma gap (h : s.Placed i) : Disjoint (s.A i) (s.C i) :=
  Finset.disjoint_union_right.mpr ⟨h.separation,h.frozen.mono_left Finset.subset_union_left⟩

lemma wordB (h : s.Placed i) (j : Fin n) : (s.bank i).word j ⊆ s.B i :=
  ((s.bank i).subset j).trans h.slowBank

lemma wordC (h : s.Placed i) (j : Fin n) : (s.bank i).word j ⊆ s.C i :=
  (h.wordB j).trans Finset.subset_union_left

lemma slot (h : s.Placed i) (j : Fin n) : ((s.bank i).mark j).For b.F :=
  h.rate.copy j.val

lemma split (h : s.Placed i) (j : Fin n) :
    s.W i j ∪ (s.a j).w i = s.g.w i ∧ Disjoint (s.W i j) ((s.a j).w i) := by
  simp only [W,a,g]
  rw [Finset.union_assoc, Finset.union_sdiff_of_subset (h.wordB j)]
  exact ⟨rfl, Finset.disjoint_union_left.mpr
    ⟨h.separation.mono_right Finset.sdiff_subset,disjoint_sdiff_self_right⟩⟩

lemma subW (h : s.Placed i) (j : Fin n) : s.W i j ⊆ s.g.w i :=
  Finset.union_subset_union (by rfl) (h.wordB j)

lemma widthW (h : s.Placed i) (j : Fin n) : (s.W i j).width = b.x - b.c := by
  erw [W, Tokens.width_union (h.separation.mono_right (h.wordB j)),
    Bank.word, Marker.width, add_zero, h.widthA]

lemma stamp (h : s.Placed i) (j : Fin n) :
    (b.st.K i).Marked (s.W i j) ((s.bank i).mark j) :=
  (h.before.mono (by rfl) ((s.bank i).subset j)).marked

lemma finalY (h : s.Placed i) (j : Fin n) :
    (s.a j).w i ∪ b.frozen.w i = s.Y i j := by
  unfold a Y C
  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint
    (h.spareB.symm.mono_right (h.wordB j))]

end Placed

lemma finalZ (s : Saddle b n) (i) :
    s.g.w i ∪ b.frozen.w i = s.Z i := Finset.union_assoc ..

lemma small (s : Saddle b n) (i) (j : Fin n) : (s.a j).w i ⊆ s.g.w i :=
  Finset.sdiff_subset.trans Finset.subset_union_right

lemma Ripe.target (h : s.Ripe) : b.Seed s.g b.x where
  usage := h.usage
  width := rfl
  aux := rfl
  year := h.placed.mono fun i p => by
    simp only [g, Grain.year]
    rw [Tokens.width_union p.separation, p.widthA, p.widthB, sub_add_sub_cancel]
  fresh := h.placed.mono fun _ p => p.fresh

lemma Ripe.source (h : s.Ripe) (j) : b.Seed (s.a j) b.c where
  usage := h.usage.mono (.of_forall fun i => s.small i j)
  width := rfl
  aux := rfl
  year := h.placed.mono fun i p => by
    simp only [a, Grain.year]
    erw [Tokens.width_sdiff (p.wordB j), p.widthB, Bank.word, Marker.width, sub_zero]
  fresh := h.placed.mono fun i p => p.fresh.mono_left (s.small i j)

def unit (s : Saddle b n) (i) (j : Fin n) :=
  (b.st.s i).unit ((s.bank i).mark j)

lemma unit_pos (s : Saddle b n) (i) (j : Fin n) : 0 < s.unit i j := (b.st.s i).unit_pos _

def slow (s : Saddle b n) (j : Fin n) : Grain M.N :=
  ⟨fun i => s.W i j, b.x - b.c, fun i =>
    ((M.bench i).has_rank (1/s.unit i j) (one_div_nonneg.mpr (s.unit_pos i j).le)).choose⟩

lemma slow_rank (s : Saddle b n) (j : Fin n) (i) :
    (M.bench i).rank ((s.slow j).aux i) = 1 / s.unit i j :=
  ((M.bench i).has_rank _ (one_div_nonneg.mpr (s.unit_pos i j).le)).choose_spec

lemma Ripe.slow (h : s.Ripe) (j : Fin n) : b.Slow (s.slow j) 1 where
  usage := h.usage.mono (h.placed.mono fun _ p => p.subW j)
  width := rfl
  year := h.placed.mono fun _ p => p.widthW j
  fresh := h.placed.mono fun _ p => p.fresh.mono_left (p.subW j)
  stamped := by
    refine ⟨fun i => (s.bank i).mark j, ?_,
      h.placed.mono fun _ p => ⟨p.slot j,p.gated,p.stamp j⟩⟩
    apply tendsto_const_nhds.congr' (.of_forall fun i => ?_)
    rw [slow_rank, unit, mul_div_cancel₀ _ ((b.st.s i).unit_pos _).ne']


private lemma draw {l} (h : b.Fair) (lead : Leading b.U b.st.K b.F l)
    (n : ℕ) {A} (uses : BatchSpare b.U A)
    (valid : ∀ᶠ i in b.U.f, A i ⊆ (b.st.K i).tokens) :
    ∃ m : I → Marker,
      let T i := (Bank.mk n (m i)).union
      Usage b.U b.st.K b.F b.roles T ∧
      ∀ᶠ i in b.U.f, (b.st.K i).Before (A i) (T i) ∧ (m i).For b.F ∧ b.st.Gate (m i) := by
  let batch i := (A i).nextBatch + b.st.batch
  have p : Pocket b.U l batch :=
    (lead.nextBatch uses valid).add_const lead.growing _
  obtain ⟨role,q,mem⟩ := h.has_role.supply lead.growing
  obtain ⟨use,cell⟩ := (lead.drawer p q mem).bank
  let T i := (l i).bank b.F (batch i) (role i)
  have sub : ∀ᶠ i in b.U.f, (Bank.mk n (T i).template).union ⊆ (T i).union :=
    (lead.growing.eventually (eventually_ge_atTop n)).mono fun _ size =>
      Bank.union_subset_of_le _ size
  refine ⟨fun i => (T i).template, use.mono sub, ?_⟩
  have before := lead.later valid
    (p.le.mono fun _ k => ⟨Nat.le_add_right _ _,k⟩) q.le
  filter_upwards [before,cell,sub] with i e c d
  exact ⟨e.mono (by rfl) (d.trans c), Lane.marker_for _ _ _ _,fun _ => Nat.le_add_left _ _⟩

theorem exists_ripe (h : b.Fair) (n : ℕ) : ∃ s : Saddle b n, s.Ripe := by
  obtain ⟨l,hl⟩ := h.aboard.stock.has_heading
  have lead := hl.leading
  let Z i := (b.frozen.w i \ (b.mark i).word) ∪ b.reserve i
  have us : Spare b.U Z := h.frozenSpare.union h.reserve_spare
  have ok : ∀ᶠ i in b.U.f, Z i ⊆ (b.st.K i).tokens := by
    filter_upwards [h.frozenAllowed.valid,h.reserve_valid] with _ v r
    exact Finset.union_subset (Finset.sdiff_subset.trans v) r
  obtain ⟨A,u,f⟩ := lead.refill h.has_role us.batchSpare ok
    (Wallet.const lead.growing h.delta.1)
  have ok' := (ok.and u.valid).mono fun _ o => Finset.union_subset o.1 o.2
  obtain ⟨C,v,r⟩ := lead.refill h.has_role (us.union u.spare).batchSpare ok'
    (Wallet.const lead.growing (h.weather.1.sub h.frozenWidth.supports))
  obtain ⟨m,w,c⟩ := draw h lead n ((us.union u.spare).union v.spare).batchSpare
    ((ok'.and v.valid).mono fun _ o => Finset.union_subset o.1 o.2)
  let T i := (Bank.mk n (m i)).union
  let s : Saddle b n := ⟨A, fun i => C i ∪ T i,m⟩
  have use : Usage b.U b.st.K b.F b.roles s.g.w := u.union (v.union w)
  refine ⟨s,h,use,?_⟩
  filter_upwards [f,r,c,h.finalMark.later _ use.spare use.valid] with i a e k d
  have cut : Disjoint (C i) (T i) := k.1.disjoint.mono_left Finset.subset_union_right
  have earlier : (b.st.K i).Before (A i) (T i) :=
    k.1.mono (Finset.subset_union_right.trans Finset.subset_union_left) (by rfl)
  refine ⟨?_, ?_, earlier, Finset.subset_union_right,k.2.1,k.2.2,a.2.2,?_⟩
  · have zb : (b.st.K i).Before (Z i) (s.g.w i) :=
      a.1.union_right ((e.1.mono Finset.subset_union_left (by rfl)).union_right
        (k.1.mono (Finset.subset_union_left.trans Finset.subset_union_left) (by rfl)))
    have dis := Finset.disjoint_union_right.mpr ⟨zb.disjoint.symm,d.disjoint⟩
    refine dis.mono_right (Finset.union_subset ?_
      (Finset.subset_union_right.trans Finset.subset_union_left))
    intro x hx
    by_cases p : x ∈ (b.mark i).word
    · exact Finset.mem_union_right _ p
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,p⟩))
  · exact Finset.disjoint_union_right.mpr
      ⟨e.1.disjoint.mono_left Finset.subset_union_right,earlier.disjoint⟩
  · exact (Tokens.width_union cut).trans (by dsimp [T]; rw [Bank.width, add_zero,e.2.2])

end Saddle
end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
