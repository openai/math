module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.SnowGlobe

/-!
# Guarded prefix schedule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

/-- The prefix schedule and site inventory. -/
structure Glacier (H : Hedge M) (r : Run A q) where
  face : H.st.F.Nonempty
  sub : A ⊆ H.st.F
  slots : A.slots = H.st.F.slots
  G : I → Tokens
  Z : I → Tokens
  T : ℕ → I → Tokens
  sched : PrefixSchedule H.st.U H.st.K A H.roles G (c r) Z T
  s : Site H
  full : s.Full (floor r) G Z
  room (x) : s.inv x → ∀ i : A, -r.floor i < x.width i

namespace Glacier

variable (g : Glacier H r)

structure Trial (d : Gap r n) (k : ℕ) (i : I) (P : Tokens) (m : Marker) : Prop where
  stamp : m.For A
  bot : g.T n i ⊆ P
  top : P ⊆ g.T (n+1) i
  bank : Bank.union ⟨k,m⟩ ⊆ g.T (n+1) i
  width : P.width = z d
  plain : Tokens.Plain (g.T (n+1) i \ P)
  before : (H.st.K i).Before (g.G i ∪ P) (Bank.union ⟨k,m⟩)

structure Draw (d : Gap r n) (k : ℕ) where
  P : I → Tokens
  template : I → Marker
  ok : ∀ᶠ i in H.st.U.f, g.Trial d k i (P i) (template i)

def draw (d : Gap r n) (k : ℕ) : g.Draw d k := Classical.choice (by
  obtain ⟨P,m,h⟩ := g.sched.trial n (z d) (A.supports_extend _) (z_min d) (z_max d) k
  exact ⟨P,m,h.mono fun _ ⟨a,b,c,e,f,k,l⟩ => ⟨a,b,c,e,f,k,l⟩⟩)

variable (d : Gap r n) {k : ℕ}

def bank (k : ℕ) (i : I) : Bank := ⟨k,(g.draw d k).template i⟩

abbrev mark (j : Fin k) (i : I) := (g.bank d k i).mark j

abbrev slip (j : Fin k) (i : I) :=
  (g.draw d k).P i ∪ (g.mark d j i).word

variable (j : Fin k)

lemma mark_sub (i) : (g.mark d j i).word ⊆ (g.bank d k i).union :=
  fun _ h => Bank.mem_union.mpr ⟨j,h⟩

lemma slip_le : ∀ᶠ i in H.st.U.f, g.slip d j i ⊆ g.T (n+1) i :=
  (g.draw d k).ok.mono fun _ h =>
    Finset.union_subset h.top ((g.mark_sub d j _).trans h.bank)

lemma slip_Z : ∀ᶠ i in H.st.U.f, g.slip d j i ⊆ g.Z i :=
  ((g.slip_le d j).and (g.sched.subset _)).mono fun _ h => h.1.trans h.2

lemma slip_w : ∀ᶠ i in H.st.U.f, (g.slip d j i).width = z d := by
  filter_upwards [(g.draw d k).ok] with i h
  have b := h.before.mono Finset.subset_union_right (g.mark_sub d j i)
  rw [slip, Tokens.width_union b.disjoint, Marker.width, add_zero, h.width]

/-- The cell available from a trial at the start of the interval. -/
def chip : Grain M.N :=
  ⟨fun i => g.Z i \ g.slip d j i, - z d, fun _ => tUnit _⟩

lemma chip_w : ∀ᶠ i in H.st.U.f, (g.chip d j).year i = - z d := by
  filter_upwards [g.slip_Z d j, g.slip_w d j, g.sched.width_zero] with i b w u
  exact (Tokens.width_sdiff b).trans (by rw [w,u,zero_sub])

lemma chip_grown : (faceAt H A).Grown (g.chip d j) := by
  have u : A.supports (-z d) := (A.supports_extend _).neg
  exact ⟨g.sched.usage.mono (.of_forall fun _ => Finset.sdiff_subset),
    ⟨u,(g.chip_w d j).mono (fun _ h => (congrArg A.supports h).mpr u),
      (g.chip_w d j).mono (fun _ h => h.ge),
      tendsto_const_nhds.congr' ((g.chip_w d j).mono fun _ h => h.symm)⟩,
    1,.of_forall fun _ => (Bench.rank_unit _).le⟩

def Cell (n : ℕ) (x : Grain M.N) : Prop :=
  ∃ (d : Gap r n) (k : ℕ) (j : Fin k), x = g.chip d j

def wide (x : Grain M.N) : Prop :=
  g.s.inv x ∨ ∃ n, g.Cell n x

lemma good : g.wide ≤ H.Grown := by
  rintro x (h|⟨n,d,_,j,rfl⟩)
  · exact g.s.good x h
  · exact faceAt_le H g.sub _ (g.chip_grown d j)

lemma incl : g.s.inv ≤ g.wide := fun _ => Or.inl

lemma Cell.grown {x : Grain M.N} (h : g.Cell n x) :
    (faceAt H A).Grown x ∧ x.width ∈ Set.Icc (-ceiling r) (-floor r) := by
  obtain ⟨d,_,j,rfl⟩ := h
  exact ⟨g.chip_grown d j,
    neg_le_neg ((z_max d).trans (c_ceiling _ _)),
    neg_le_neg ((floor_c _ _).trans (z_min d))⟩

end Glacier

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
