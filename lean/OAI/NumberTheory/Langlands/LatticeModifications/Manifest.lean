module

public import OAI.NumberTheory.Langlands.LatticeModifications.SamplingBooth

/-!
Countable billing manifests, recording a serving sampler's trials at physical label patches.
We need the countable rather than finite version since the label space need not be compact.
Local finiteness here means that finitely many patches suffice to cover any bounded set;
it ensures that ultrafilters on physical labels can select one patch.

See `dispatch_of_canvas` and `Dispatch.respond`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter Topology MulOpposite Sampling

/-- Label patch and its assigned footprint. -/
structure Packet (D F : Type) where
  foot : F
  sel : Set D

/-- One bill: a trial site and a patch. -/
structure Bill (X D F : Type) extends Packet D F where
  x : X

/-- Countable list. -/
structure Manifest (α : Type) where
  Id : Type
  [countable : Countable Id]
  atId : Id → α

attribute [instance] Manifest.countable

abbrev DispatchList (X D F : Type) := Manifest (Bill X D F)

/-- Uniform bound on finite subsums (usually of nonnegative costs). -/
def Budget {ι : Type*} (f : ι → ℝ) (cap : ℝ) :=
  ∀ s : Finset ι, ∑ i ∈ s, f i ≤ cap

/-- Budget excluding the good items. -/
def Exceptions {ι : Type*} (f : ι → ℝ) (good : ι → Prop) (cap : ℝ) :=
  ∀ s : Finset ι, (∀ i ∈ s, ¬ good i) → ∑ i ∈ s, f i ≤ cap

variable {X J D F : Type}

instance {α : Type} : CoeFun (Manifest α) (fun L => L.Id → α) := ⟨Manifest.atId⟩

variable [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] {P : Plaques J D}

/-- Local transversal. The same patch may be used for every site at this root. -/
def Charts (bounded : Set D → Prop) (r : PlaqueRoot P) (L : Manifest (Packet D F)) :=
  ∀ t, bounded t → ∃ p : Finset L.Id,
    ∀ z ∈ t ∩ r.S, ∃ k ∈ r.K, ∃ b ∈ p, op k • z ∈ (L b).sel

variable (B : Booth P X)

/-- A trial situated over safe patches. -/
def Safe (c : ℝ) (s : Set D) (x : X) :=
  ∀ z ∈ s, B.safe (P.diagram z) x c

/--
Capability from label geometry: transversal coverage for any finite set of trial sites,
using a common family of patches. `ok` conditions hold for every bill. The total
area of exceptions to `good` may be arbitrarily small.
-/
def Canvas (bounded : Set D → Prop) (wt : PlaqueRoot P → ℝ) (area : F → ℝ)
    (ok good : Bill X D F → Prop) (c : ℝ) :=
  ∀ r : PlaqueRoot P, ∀ s : Finset X, (∀ x ∈ s, Safe B c r.S x) →
  ∀ ε > 0, ∃ L : Manifest (Packet D F),
    (∀ b, (L b).sel ⊆ r.S ∧ (L b).sel.Nonempty) ∧
    (∀ b, ∀ x ∈ s, ok ⟨L b, x⟩) ∧ Charts bounded r L ∧
    Budget (fun b => area (L b).foot) (wt r + ε) ∧
    ∀ x ∈ s, Exceptions (fun b => area (L b).foot) (fun b => good ⟨L b, x⟩) ε

theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Patrol.Hits.coset {L : Patrol P X}
    {a : P.Stone} {p : J → X → Prop} (h : L.Hits a p) :
    ∃ r, ∃ g ∈ (L.plaque r).occ a, ∀ k ∈ (L.plaque r).K,
      g*k ∈ (L.plaque r).occ a ∧ ∃ x ∈ L.trial r, p (g*k) x := by
  by_contra! nope
  obtain ⟨r,g,bad,hg,x,hx,px⟩ := h
    (fun r => {g | g ∈ (L.plaque r).occ a → ∀ x ∈ L.trial r, ¬ p g x}) nope
  exact bad hg x hx px

variable [SMul J X]

/-- A low secant. -/
def Low (B : Booth P X) (c d j high : ℝ) (tape : X → ℝ) (x : X) :=
  let h t := sInf (tape '' B.ball x t)
  h d < high ∧ h d - h c < j * (d - c)

/-- Local billing: at one root, with trials all billed, we can charge
one of those trials for every choice of representative of a certain
occurrence coset. The root (and trials, patches) need not be chosen
uniformly in the challenge. Thus not requiring a single finite patrol. -/
structure Dispatch (bounded : Set D → Prop) (ξ c d j : ℝ) (M : DispatchList X D F) : Prop where
  slot : ∀ a high tape, B.tape a high tape →
   (⨅ x, tape x) + ξ ≤ high → (∃ x, tape x + ξ < high) →
    ∃ (r : PlaqueRoot P) (s : Finset X) (patches : Manifest (Packet D F)),
      Charts bounded r patches ∧
      (∀ b, ∀ x ∈ s, ∃ i, M i = ⟨patches b, x⟩) ∧
      ∃ g ∈ r.occ a, ∀ k ∈ r.K,
        ∃ x ∈ s, B.safe a ((g*k) • x) c ∧ Low B c d j high tape ((g*k) • x)

structure InOrder (bounded : Set D → Prop) (area : F → ℝ)
    (ok good : Bill X D F → Prop) (r : ℕ) (cap bad ξ c d j : ℝ)
    (M : DispatchList X D F) : Prop where
  dispatch : Dispatch B bounded ξ c d j M
  safe i : Safe B c (M i).sel (M i).x
  sel i : (M i).sel.Nonempty
  ok' i : ok (M i)
  cost : Budget (fun i => area (M i).foot) (cap / j ^ r)
  exceptions : Exceptions (fun i => area (M i).foot) (fun i => good (M i)) bad

/-- Label sequences and deck alignments. -/
structure Passage {I : Type*} (U : Ultrafilter I) (z : I → D)
    (b : Bill X D F) (g : J) (γ : I → J) : Prop where
  tends : Tendsto γ U (𝓝 g)
  sel : ∀ᶠ i in (↑U : Filter I), op (γ i) • z i ∈ b.sel

variable {B} {bounded : Set D → Prop} {ξ c d j : ℝ} {M : DispatchList X D F}

/-- Tightness and convergence of labels. -/
structure Following {I : Type*} (bounded : Set D → Prop) (U : Ultrafilter I)
    (z : I → D) (a : P.Stone) : Prop where
  tight (g : J) : ∃ t, bounded t ∧ ∀ᶠ i in (↑U : Filter I), op g • z i ∈ t
  lim : Tendsto (P.diagram ∘ z) U (𝓝 a)

theorem dispatch_of_served {L : Patrol P X}
    (sv : B.Served ξ c d j L)
    (get : ∀ r, ∃ patches : Manifest (Packet D F),
      Charts bounded (L.plaque r) patches ∧
      ∀ b, ∀ x ∈ L.trial r, ∃ i, M i = ⟨patches b, x⟩) :
    Dispatch B bounded ξ c d j M := by
  constructor
  intro a high tape eligible lo low
  have hits := sv.finds a high tape eligible low
  unfold Patrol.Finds at hits
  obtain ⟨r,g,hg,coset⟩ := hits.coset
  obtain ⟨patches,chart,bill⟩ := get r
  refine ⟨_, _, patches, chart, bill, g,hg, ?_⟩
  intro k hk
  obtain ⟨occ,x,hx,l⟩ := coset k hk
  exact ⟨x,hx,sv.safe _ _ _ hx _ occ,l.1.trans_le lo,l.2⟩

/-- Respond to a low tape by identifying a billed trial, deck alignment, and low secant. -/
theorem Dispatch.respond [IsTopologicalGroup J] (dis : Dispatch B bounded ξ c d j M)
    {I : Type*} {U : Ultrafilter I} {z : I → D} {a : P.Stone}
    (follow : Following bounded U z a)
    {high : ℝ} {tape : X → ℝ} (eligible : B.tape a high tape)
    (lo : (⨅ x, tape x) + ξ ≤ high)
    (low : ∃ x, tape x + ξ < high) :
    ∃ b, ∃ g : J, ∃ γ, Passage U z (M b) g γ ∧ B.safe a (g • (M b).x) c ∧
      Low B c d j high tape (g • (M b).x) := by
  obtain ⟨r,s,L,chart,bill,g,hg,coset⟩ := dis.slot a high tape eligible lo low
  obtain ⟨k,hk,p,γ,tends,sel⟩ := r.meets_lift follow.lim
    (fun p i k => op k • z i ∈ (L p).sel) (by
      intro g
      obtain ⟨t,tb,bt⟩ := follow.tight g
      obtain ⟨u,hu⟩ := chart t tb
      exact ⟨u, bt.mono (by
        intro i hi hr
        obtain ⟨k,hk,b,hb,h⟩ := hu _ ⟨hi,hr⟩
        exact ⟨b,hb,k,hk,by simpa [mul_smul] using h⟩)⟩)
    g hg
  obtain ⟨x,hx,safe,l⟩ := coset k hk
  obtain ⟨b,hb⟩ := bill p x hx
  refine ⟨b,g*k,γ,?_⟩
  rw [hb]
  exact ⟨⟨tends,sel⟩,safe,l⟩

section
variable {α : Type*} [Fintype α] {σ : α → Type*} {f : Sigma σ → ℝ}
  {good : Sigma σ → Prop} (g : α → ℝ) {c : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
theorem Exceptions.sigma (sum : ∑ i, g i ≤ c)
    (h : ∀ i, Exceptions (fun x => f ⟨i,x⟩) (fun x => good ⟨i,x⟩) (g i)) :
    Exceptions f good c := by
  classical
  intro s hs
  let t (i : α) := s.preimage (Sigma.mk i) (by intro x hx y hy e; simpa using e)
  have he : s = Finset.univ.sigma t := by ext; simp [t]
  rw [he, Finset.sum_sigma]
  exact (Finset.sum_le_sum fun i _ => h i _ fun _ mx =>
    hs _ (Finset.mem_preimage.mp mx)).trans sum

theorem Budget.sigma (sum : ∑ i, g i ≤ c)
    (h : ∀ i, Budget (fun x => f ⟨i,x⟩) (g i)) : Budget f c :=
  fun s => Exceptions.sigma (good := fun _ => False)
    g sum (fun i z _ => h i z) s (fun _ _ => id)
end

variable {wt : PlaqueRoot P → ℝ} {area : F → ℝ} {ok good : Bill X D F → Prop}

/-- Retain patrol membership for all bills. -/
theorem dispatch_patrol (one : ∀ x : X, (1 : J) • x = x)
    (canvas : Canvas B bounded wt area ok good c) {cap bad : ℝ} {r : ℕ}
    {L : Patrol P X} (sv : B.Served ξ c d j L) (hj : 0 < j)
    (cost : j ^ r * L.total wt < cap) (hb : 0 < bad) :
    ∃ M, InOrder B bounded area ok good r cap bad ξ c d j M ∧
      ∀ i, ∃ r, (M i).x ∈ L.trial r := by
  classical
  obtain ⟨t,pt,s1,s2⟩ : ∃ t > 0,
      L.total (fun r => wt r + t) ≤ cap / j ^ r ∧ L.total (fun _ => t) ≤ bad := by
    have cont : Continuous fun t => L.total (fun r => wt r + t) := by
      unfold Patrol.total; fun_prop
    have cont' : Continuous fun t => L.total (fun _ => t) := by
      unfold Patrol.total; fun_prop
    apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
    refine Eventually.and self_mem_nhdsWithin ((cont.continuousWithinAt.eventually
      (ge_mem_nhds ?_)).and (cont'.continuousWithinAt.eventually (ge_mem_nhds ?_)))
    · simpa [lt_div_iff₀' (pow_pos hj r)] using cost
    · simpa [Patrol.total] using hb
  have safe r x (hx : x ∈ L.trial r) : Safe B c (L.plaque r).S x := by
    intro z hz
    simpa only [one] using sv.safe _ _ _ hx 1
      ((PlaqueRoot.mem_occ_diagram _ 1 z).mpr (by simpa))
  choose l sel reg chart all bads using
    fun r => canvas (L.plaque r) (L.trial r) (safe r) t pt
  let M : DispatchList X D F := {
    Id := Σ i : L.Root, Σ _ : L.trial i, (l i).Id
    atId := fun ⟨i,x,b⟩ => ⟨l i b,x⟩ }
  refine ⟨M, ?_, fun ⟨i,x,_⟩ => ⟨i,x.2⟩⟩
  refine ⟨dispatch_of_served sv (fun i =>
    ⟨l i, chart i, fun b x hx => ⟨⟨i,⟨x,hx⟩,b⟩, rfl⟩⟩),
    fun ⟨i,x,b⟩ z h => safe i _ x.2 z ((sel i b).1 h),
    fun ⟨i,_,b⟩ => (sel i b).2, fun ⟨i,x,b⟩ => reg i b x x.2, ?_, ?_⟩
  · apply Budget.sigma _ s1
    intro i
    exact Budget.sigma (fun _ => wt (L.plaque i) + t) (by simp [mul_add]) (fun _ => all i)
  · apply Exceptions.sigma _ s2
    intro i
    exact Exceptions.sigma (fun _ => t) (by simp) (fun x => bads i x x.2)

theorem dispatch_of_canvas (one : ∀ x : X, (1 : J) • x = x)
    (canvas : Canvas B bounded wt area ok good c) {I ε cap bad : ℝ} {r : ℕ}
    (sold : B.Sold wt r I ξ ε c d j) (hj : 0 < j)
    (cost : (1 + ε) * I < cap) (hb : 0 < bad) :
    ∃ M, InOrder B bounded area ok good r cap bad ξ c d j M := by
  obtain ⟨_,ws,sv⟩ := sold
  exact (dispatch_patrol one canvas sv hj (ws.trans_lt cost) hb).imp fun _ => And.left
