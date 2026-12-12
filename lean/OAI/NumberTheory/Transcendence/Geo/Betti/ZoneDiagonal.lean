module

public import OAI.NumberTheory.Transcendence.Geo.Betti.DiagonalClass
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneSupport
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneCross

/-!
# Sliding across the diagonal

Support of the diagonal class allows moving ordinary classes
and compactly supported classes across it. This gives two identities
in cohomology of (ordinary × compact) and (compact × compact).
-/

@[expose] public section
noncomputable section

open Set Function Topology

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic Zone

variable {R : Type} [CommRing R] {i k l : ℤ} {X : Type} [TopologicalSpace X]

local notation "L" => (ContinuousMap.fst : C(X × X, X))
local notation "P" => (ContinuousMap.snd : C(X × X, X))

namespace Zone

lemma slide (hX : BettiRegular X) {r : Zone X} {s t : Zone (X × X)}
    (a : pre L r * s ≤ t) (b : pre P r * s ≤ t)
    (diag : (diagonal X)ᶜ ⊆ s.bd)
    (h : i+k=l) (x : H R r i) (y : H R s k) :
    cupZH a h (pullZH L le_rfl x) y = cupZH b h (pullZH P le_rfl x) y := by
  let d : C(X, X × X) := ⟨fun x => (x,x),by fun_prop⟩
  let w : Zone (X × X) := ⟨d '' r.dom,d '' r.bd,image_mono r.sub⟩
  have l : pre L r ≤ w :=
    ⟨image_subset_iff.mpr (fun _ hz => hz),image_subset_iff.mpr (fun _ hz => hz)⟩
  have p : pre P r ≤ w :=
    ⟨image_subset_iff.mpr (fun _ hz => hz),image_subset_iff.mpr (fun _ hz => hz)⟩
  have dw : pre d w ≤ r :=
    ⟨subset_preimage_image ..,subset_preimage_image ..⟩
  have e : relaxH l (pullZH L le_rfl x) = relaxH p (pullZH P le_rfl x) := by
    apply (pullZH_bij dw (qiso_pullZ_emb d dw (isEmbedding_graph continuous_id)
      Subset.rfl Subset.rfl (hX.prod hX) hX) i).1
    rw [relax_pullZH,relax_pullZH,pullZH_comp,pullZH_comp]
    rfl
  have push {V : Set X} {z : X × X} (hz : z.1 ∈ V) :
      z ∈ d '' V ∨ z ∈ s.bd :=
    (em (z.1=z.2)).imp (fun e => ⟨_,hz,Prod.ext rfl e⟩) (fun h => diag h)
  have bd : (pre L r * s).bd ⊆ (w * s).bd :=
    fun _ hz => hz.elim push Or.inr
  have le : w * s ≤ pre L r * s := by
    refine ⟨?_,bd⟩
    rintro z (hz|⟨hz,m⟩)
    · exact Or.inl (bd hz)
    · exact (push hz).elim (fun n => Or.inr ⟨n,m⟩) (fun n => .inl (.inr n))
  have eq := congrArg (fun z => cupZH (le.trans a) h z y) e
  simpa only [cup_relaxH_left] using eq

end Zone

namespace Zone
def τ (X : Type) [TopologicalSpace X] : C(X × X, X × X) := ⟨Prod.swap,continuous_swap⟩
end Zone

namespace CompactPair

variable {U D : Type} [TopologicalSpace U] [TopologicalSpace D] [Plots U]
  {b : C(D, X)} {j : C(U, X)} {d : ℕ}
  (p : CompactPair b j d)
include p

local notation "O" => ord (range j)
local notation "V" => rel (range b)
local notation "M" => mix (range j) (range b)
local notation "N" => rel (comb (range b) (range b))
local notation "n" => 2 * (d : ℤ)
local notation "T" => suppAt (diagonal X) (Set.prod (range j) (range j))
local notation "Δ" => supp (diagonal U)
local notation "J" => j.prodMap j

lemma pre_diag : pre J T ≤ Δ :=
  ⟨fun _ _ => Or.inr ⟨mem_range_self _,mem_range_self _⟩,
    fun _ h e => h (p.openEmbedding.injective e)⟩


omit [TopologicalSpace D] [Plots U] p in
lemma pre_swap : pre (τ X) T ≤ T :=
  ⟨fun _ h => h.imp (fun h e => h (Eq.symm e)) And.symm,
    fun _ h e => h (Eq.symm e)⟩

section
variable (R)

def diagRead : H R T i →ₗ[R] subH R (diagonal U)ᶜ i :=
  readSub ∘ₗ pullZH J p.pre_diag

lemma diagRead_bij (i : ℤ) : Bijective (p.diagRead (i := i) R) := by
  have := p.regular.metrizable
  refine (bijective_readSub (.sub_open p.pure_diagonal.closed.isOpen_compl) i).comp
    (pullZH_bij p.pre_diag ?_ i)
  have hj : IsOpenEmbedding J := p.openEmbedding.prodMap p.openEmbedding
  refine qiso_excise_open J p.pre_diag ?_ (Or.inl
    ⟨hj.isOpenMap _ isOpen_univ,isClosed_diagonal.isOpen_compl⟩) hj ?_
  · rintro _ ⟨⟨z,_,rfl⟩,h⟩
    exact ⟨z,fun e => h (congrArg j e),rfl⟩
  · rintro ⟨_,_⟩ (h|⟨⟨x,hx⟩,⟨y,hy⟩⟩)
    · exact Or.inr h
    · exact Or.inl ⟨(x,y),trivial,Prod.ext hx hy⟩

def deltaLift (p : CompactPair b j d) : H R T n :=
  ((p.diagRead_bij R n).2 (theta R d (diagonal U))).choose

lemma read_deltaLift : p.diagRead R (p.deltaLift R) = theta R d (diagonal U) :=
  ((p.diagRead_bij R n).2 _).choose_spec

lemma deltaLift_swap [ThetaPurity] :
    pullZH (τ X) (pre_swap (j := j)) (p.deltaLift R) = p.deltaLift R := by
  have s := p.pure_diagonal
  have tr : Transverse d (diagonal U) (diagonal U) (τ U) :=
    s.normal.transverse_swap (Set.ext fun _ => eq_comm)
  apply (p.diagRead_bij R n).1
  suffices p.diagRead R (pullZH _ (pre_swap (j := j)) (p.deltaLift R)) =
      subPull R _ tr.compl _ (p.diagRead R (p.deltaLift R)) by
    rw [this,p.read_deltaLift R,s.subPull_theta R s tr]
  rw [diagRead,LinearMap.comp_apply,LinearMap.comp_apply,subPull_readSub,pullZH_comp,pullZH_comp]
  rfl

end

lemma diag_le : T ≤ M := by
  constructor
  · rintro ⟨x,y⟩ (hx : x ∈ range j)
    by_cases h : x=y
    · subst y; exact Or.inr ⟨hx,hx⟩
    · exact Or.inl h
  · rintro ⟨x,y⟩ h (e : x=y)
    subst y; exact disjoint_left.mp p.disjoint h.2 h.1

variable (R) in
def delta (p : CompactPair b j d) : H R M n :=
  relaxH p.diag_le (p.deltaLift R)

lemma openPair : RegularPair j (range j) :=
  ⟨p.regular,p.regular_open,p.openEmbedding.isEmbedding,rfl⟩

lemma boundaryPair : RegularPair b (range b) :=
  ⟨p.regular,p.regular_bd,p.embedding,rfl⟩

def zmix : H R M i →ₗ[R] relCohom R ((ContinuousMap.id U).prodMap b) i :=
  p.openPair.readMix p.boundaryPair

variable (R) in
lemma zmix_delta : p.zmix (p.delta R) = diagonalClass R b j d := by
  apply p.eq_diagonalClass
  let g := j.prodMap (.id X)
  have dom : ∀ z, g z ∈ (T).dom := fun z => p.diag_le.1 (mem_range_self z.1)
  have bd : ∀ z : ↥((graphSet j)ᶜ), g z ∈ (T).bd := fun z => z.property
  let u := subVal (graphSet j)ᶜ
  let v := subVal (diagonal U)ᶜ
  let a := (ContinuousMap.id U).prodMap j
  let q := (ContinuousMap.id U).prodMap b
  let x := p.deltaLift R
  refine ⟨p.graph_avoid, p.graph_mapsTo, readRel T u g dom bd x, ?_, ?_⟩
  · have h := relPullH_readRel (r := T) (u := u) v a
      (subMap a p.graph_mapsTo) rfl g dom bd x
    have e := readRel_pullZH J p.pre_diag v (ContinuousMap.id (U × U))
      (fun _ => trivial) (fun z => z.2) x
    exact h.trans (e.symm.trans (p.read_deltaLift R))
  · have h := relPullH_readRel (r := T) (u := u) q (ContinuousMap.id (U × X))
      (toSub q p.graph_avoid) rfl g dom bd x
    exact h.trans (readRel_relax (u := q) p.diag_le g
      (fun z => p.openPair.model.mem z.1)
      (fun z => ⟨p.openPair.model.mem z.1, p.boundaryPair.model.mem z.2⟩) x).symm

omit [Plots U] p in
lemma lm : pre L O * M ≤ M :=
  ⟨fun _ h => Or.inr ⟨h,h⟩,subset_union_right⟩

lemma rm : pre P O * M ≤ M := by
  refine ⟨fun z h => ?_,subset_union_right⟩
  exact (em (z.2 ∈ range b)).imp (fun m => Or.inr ⟨h,m⟩) (fun m => ⟨p.cover m,h⟩)

lemma lc : pre L V * M ≤ N := by
  constructor
  · exact fun z _ => (em (z.1 ∈ range b)).imp Or.inl (fun m => ⟨trivial,p.cover m⟩)
  · intro z h
    by_cases hz : z.1 ∈ range b
    · exact Or.inl hz
    exact Or.inr ⟨p.cover hz, h.resolve_left hz⟩

omit [TopologicalSpace U] [Plots U] p in
lemma flipN : pre (τ X) N ≤ N :=
  ⟨subset_univ _,fun _ h => Or.symm h⟩

/-- Slide ordinary classes from first coordinate to second. -/
lemma slide_ord (h : i+n=l) (x : H R O i) :
    cupZH (lm (b := b) (j := j)) h (pullZH L le_rfl x) (p.delta R) =
      cupZH p.rm h (pullZH P le_rfl x) (p.delta R) := by
  rw [delta,cup_relaxH_right,cup_relaxH_right]
  exact slide p.regular _ _ Subset.rfl h _ _

lemma rc : pre P V * T ≤ N := by
  have d : pre (τ X) (pre P V * T) ≤ N :=
    (mul_le_mul_right ((pre_swap (j := j)).trans p.diag_le) _).trans p.lc
  exact (pre_mono (τ X) d).trans (flipN (b := b))

/-- After multiplying the diagonal by a compactly-supported class in
the first variable the result is symmetric. -/
lemma slide_rel [ThetaPurity] (h : i+n=l) (x : H R V i) :
    cupZH p.lc h (pullZH L le_rfl x) (p.delta R) =
      pullZH _ (flipN (b := b)) (cupZH p.lc h (pullZH L le_rfl x) (p.delta R)) := by
  rw [delta,cup_relaxH_right,
    pullZH_cup _ p.rc (τ X) (show pre _ (pre L V) ≤ pre P V from le_rfl)
      (pre_swap (j := j)) (flipN (b := b)),
    p.deltaLift_swap R,pullZH_comp]
  exact slide p.regular _ p.rc Subset.rfl h _ _

end CompactPair
end OAI.NumberTheory.Transcendence.Betti
