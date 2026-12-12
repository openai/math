module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Inclusions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SeamChange

/-!
# Doubling

If the surface has boundary (unsewn edges), we can view it inside a
closed surface: the double, sewing all remaining edges. Precisely,
the two copies cover, are isometrically embedded for reference
distances, meet exactly on the boundary, each inclusion has open
image off the boundary, and any bound on valences can at worst double.

Other doubling constructions used for gluing are `stack` (disjoint union
of two meshes) and `split` (edgewise retracing; isolated face doubles).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh

open Set Filter Topology
open scoped NNReal

variable {ι : Type} {M N : Mesh ι} {X : Type*}

/-- Edge in layer `b`. -/
def layer (e : Edge ι) (b : Bool) : Edge (ι × Bool) := ((e.1,b),e.2)

lemma layer_surj (a : Edge (ι × Bool)) : ∃ e b, a = layer e b :=
  ⟨(a.1.1,a.2),a.1.2,rfl⟩

open Classical in
/-- Double along the rim. -/
def double (M : Mesh ι) : Mesh (ι × Bool) where
  neg i := M.neg i.1 ^^ i.2
  rim := ∅
  twin a := layer (M.twin (a.1.1,a.2)) (if (a.1.1,a.2) ∈ M.rim then !a.1.2 else a.1.2)
  invol a := by simp [layer]; split <;> simp
  fixed _ h := h.elim

lemma neg_double (M : Mesh ι) (i) : M.double.neg i = (M.neg i.1 ^^ i.2) := rfl

lemma closed_double (M : Mesh ι) : M.double.Closed := rfl

lemma twin_double {e} (he : e ∉ M.rim) (b) :
    M.double.twin (layer e b) = layer (M.twin e) b := by
  simp [double,layer,he]

lemma twin_double_rim {e} (he : e ∈ M.rim) (b) :
    M.double.twin (layer e b) = layer e (!b) := by
  simp [double,layer,he,M.fixed he]

/-- Parameter paired to `t` (non-oriented coordinates). -/
def swap (M : Mesh ι) (e : Edge ι) (t : ℝ) : ℝ :=
  if M.neg e.1 = M.neg (M.twin e).1 then 1-t else t

lemma fits_iff_edge {f : ι → ℂ → X} :
    M.Fits f ↔ ∀ e, e ∉ M.rim → ∀ t ∈ Icc (0:ℝ) 1,
      f e.1 (edge e.2 t) = f (M.twin e).1 (edge (M.twin e).2 (M.swap e t)) := by
  constructor <;> intro h e he t ht
  · have := h he
    cases hn : M.neg e.1
    · specialize this t ht
      cases hm : M.neg (M.twin e).1 <;> simpa [swap,side,hn,hm]
    specialize this (1-t) (one_sub_mem ht)
    cases hm : M.neg (M.twin e).1 <;> simpa [swap,side,hn,hm]
  · cases hn : M.neg e.1
    · cases hm : M.neg (M.twin e).1 <;> simpa [swap,side,hn,hm] using h e he t ht
    cases hm : M.neg (M.twin e).1 <;> simpa [swap,side,hn,hm] using h e he _ (one_sub_mem ht)

lemma swap_double {e} (he : e ∉ M.rim) (b t) :
    M.double.swap (layer e b) t = M.swap e t := by
  simp only [swap,twin_double he,neg_double]
  simp only [layer]
  cases b <;> simp

lemma swap_double_rim {e} (he : e ∈ M.rim) (b t) :
    M.double.swap (layer e b) t = t := by
  simp only [swap,twin_double_rim he,neg_double]
  simp only [layer]
  cases b <;> simp

lemma fits_double {f : ι × Bool → ℂ → X} :
    M.double.Fits f ↔ (∀ b, M.Fits fun i => f (i,b)) ∧
      (∀ e ∈ M.rim, ∀ t ∈ Icc (0:ℝ) 1, f (e.1,false) (edge e.2 t) = f (e.1,true) (edge e.2 t)) := by
  simp only [fits_iff_edge]
  constructor
  · intro h
    constructor
    · intro b e he t ht
      specialize h (layer e b) (M.closed_double.notMem _) t ht
      rw [twin_double he, swap_double he] at h
      exact h
    · intro e he t ht
      specialize h (layer e false) (M.closed_double.notMem _) t ht
      rw [twin_double_rim he, swap_double_rim he] at h
      exact h
  · rintro ⟨h₁,h₂⟩ a _ t ht
    obtain ⟨e,b,rfl⟩ := layer_surj a
    by_cases he : e ∈ M.rim
    · rw [twin_double_rim he, swap_double_rim he]
      cases b
      · exact h₂ e he t ht
      · exact (h₂ e he t ht).symm
    · rw [twin_double he, swap_double he]
      exact h₁ b e he t ht

lemma Fits.double {f : ι → ℂ → X} (h : M.Fits f) : M.double.Fits (f ∘ Prod.fst) :=
  fits_double.mpr ⟨fun _ => h, fun _ _ _ _ => rfl⟩

lemma fits_rel (M : Mesh ι) (a) : M.Fits fun i z => M.Rel a (i,z) := by
  intro e he t ht
  exact propext ⟨fun r => r.trans (.side he ht),fun r => r.trans (.symm (.side he ht))⟩

lemma Rel.of_double {a b} (h : M.double.Rel a b) :
    M.Rel (a.1.1,a.2) (b.1.1,b.2) :=
  Eq.mp ((M.fits_rel _).double.rel h) (.refl _)

lemma Bounded.double [Finite ι] {n} (h : M.Bounded n) : M.double.Bounded (n * 2) := by
  intro a
  let s := {e : Edge ι | M.Rel (a.1.1,a.2) (e.1, corner e.2)}
  have : (s ×ˢ (univ : Set Bool)).ncard ≤ n * 2 := by
    rw [Set.ncard_prod,ncard_univ]
    exact Nat.mul_le_mul (h _) (by simp)
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun e => ((e.1.1,e.2),e.1.2)) ?_ ?_) this
  · intro e he
    exact ⟨Rel.of_double he,trivial⟩
  · rintro ⟨⟨i,b⟩,j⟩ _ ⟨⟨k,c⟩,l⟩ _ he
    injection he
    simp_all

lemma Threads.trail {κ : Type} {S T : Type*} {f : ι → κ} {p : ι → ℂ → S} {q : κ → ℂ → T}
    {F : S → T} (h : Threads f p q F) {x y r} (t : Trail p x y r) :
    Trail q (F x) (F y) r := by
  induction t with
  | refl => exact .refl _
  | step i hz hw => rw [h.eq i hz,h.eq i hw]; exact .step _ hz hw
  | trans _ _ ih ik => exact .trans ih ik

lemma Threads.tread_le {κ : Type} {S T : Type*} {f : ι → κ} {p : ι → ℂ → S} {q : κ → ℂ → T}
    {F : S → T} (h : Threads f p q F) (r x y) :
    tread q r (F x) (F y) ≤ tread p r x y :=
  le_tread (MetricMesh.tread_le ..) fun _ t => (h.trail t).tread_le r

/-- Geometry of the double. -/
lemma Presents.double [Finite ι]
    {S T : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [T2Space T]
    {p : ι → ℂ → S} {q : ι × Bool → ℂ → T}
    (hp : M.Presents p) (hq : M.double.Presents q) :
    ∃ F : Bool → S → T,
      (∀ y, ∃ b x, F b x = y) ∧
      (∀ x, F false x = F true x ↔ x ∈ seam p M.rim) ∧
      (∀ b c x y, F b x = F c y → x = y) ∧
      ∀ b,
        Threads (fun i => (i,b)) p q (F b) ∧
        IsEmbedding (F b) ∧
        IsOpen ((F b) '' (seam p M.rim)ᶜ) ∧
        ∀ r x y, tread q r (F b x) (F b y) = tread p r x y := by
  choose F hF using fun b => hp.desc ((fits_double.mp hq.fits).1 b)
  obtain ⟨G,hG⟩ := hq.desc hp.fits.double
  change ∀ b, Threads (fun i => (i,b)) p q (F b) at hF
  change Threads Prod.fst q p G at hG
  have left (b x) : G (F b x) = x := by
    obtain ⟨i,z,hz,rfl⟩ := hp.surj x
    rw [(hF b).eq i hz]
    exact hG.eq (i,b) hz
  have inj (b c x y) (e : F b x = F c y) : x = y := by
    simpa [left] using congrArg G e
  have surj (y) : ∃ b x, F b x = y := by
    obtain ⟨⟨i,b⟩,z,hz,rfl⟩ := hq.surj y
    exact ⟨_,_,(hF b).eq i hz⟩
  have meet (x) : F false x = F true x ↔ x ∈ seam p M.rim := by
    constructor
    · -- separated by an indicator test
      let f (a : ι × Bool) (z) := a.2 = true ∨ p a.1 z ∈ seam p M.rim
      have fits : M.double.Fits f := by
        refine fits_double.mpr ⟨fun b => hp.fits.comp (fun x => b = true ∨ x ∈ seam p M.rim),?_⟩
        exact fun e he t ht => eq_iff_iff.mpr (iff_of_true (.inr ⟨e,he,t,ht,rfl⟩) (.inl rfl))
      obtain ⟨i,z,hz,rfl⟩ := hp.surj x
      rw [(hF false).eq i hz, (hF true).eq i hz]
      intro e
      simpa [f] using fits.rel (hq.inj hz hz e)
    · rintro ⟨e,he,t,ht,rfl⟩
      rw [(hF false).eq e.1 (edge_mem _ ht), (hF true).eq e.1 (edge_mem _ ht)]
      exact (fits_double.mp hq.fits).2 e he t ht
  have := hp.compact
  have cont b := (hF b).continuous hp hq
  refine ⟨F,surj,meet,inj,fun b => ⟨hF b,?_,?_,?_⟩⟩
  · exact ((cont b).isClosedEmbedding (fun _ _ => inj b b _ _)).isEmbedding
  · have k (x) : F (!b) x = F b x ↔ x ∈ seam p M.rim := by
      cases b
      · exact eq_comm.trans (meet x)
      · exact meet x
    have : F b '' (seam p M.rim)ᶜ = (range (F (!b)))ᶜ := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩ ⟨z,e⟩
        obtain rfl := inj _ _ _ _ e
        exact hx ((k _).mp e)
      · obtain ⟨c,x,rfl⟩ := surj y
        intro hy
        rcases (show c = b ∨ c = !b from by cases b <;> cases c <;> simp) with rfl|rfl
        · exact ⟨x,fun hx => hy ⟨x,(k _).mpr hx⟩,rfl⟩
        · exact (hy ⟨x,rfl⟩).elim
    rw [this]
    exact (isCompact_range (cont _)).isClosed.isOpen_compl
  · intro r x y
    refine le_antisymm ((hF b).tread_le ..) ?_
    simpa [left] using hG.tread_le r (F b x) (F b y)

/-! ## Disjoint unions and retracing -/

/-- Disjoint union of two meshes with common face index type. -/
def stack (M N : Mesh ι) : Mesh (ι × Bool) where
  neg i := (cond i.2 N M).neg i.1
  rim := {a | (a.1.1,a.2) ∈ (cond a.1.2 N M).rim}
  twin a := layer ((cond a.1.2 N M).twin (a.1.1,a.2)) a.1.2
  invol a := by simp [layer]
  fixed a ha := by rw [(cond a.1.2 N M).fixed ha]; rfl

lemma component_stack (M N : Mesh ι) (b) :
    (cond b N M).Component (M.stack N) (fun i => (i,b)) where
  neg _ := rfl
  twin _ := rfl
  rim _ := Iff.rfl
  inj _ _ e := (Prod.mk.inj e).1

lemma component_false (M N : Mesh ι) : M.Component (M.stack N) (fun i => (i,false)) :=
  M.component_stack N false

lemma component_true (M N : Mesh ι) : N.Component (M.stack N) (fun i => (i,true)) :=
  M.component_stack N true

lemma Closed.stack (h : M.Closed) (k : N.Closed) : (M.stack N).Closed := by
  apply eq_empty_of_forall_notMem
  rintro ⟨⟨i,_|_⟩,j⟩
  · exact h.notMem (i,j)
  · exact k.notMem (i,j)

lemma fits_stack {f : ι × Bool → ℂ → X} :
    (M.stack N).Fits f ↔ (M.Fits fun i => f (i,false)) ∧ (N.Fits fun i => f (i,true)) := by
  refine ⟨fun h => ⟨(M.component_false N).fits h, (M.component_true N).fits h⟩,?_⟩
  rintro ⟨h,k⟩ ⟨⟨i,_|_⟩,j⟩ ha
  · exact h (e := (i,j)) ha
  · exact k (e := (i,j)) ha

lemma Fits.stack {f : ι → ℂ → X} (h : M.Fits f) (k : N.Fits f) :
    (M.stack N).Fits (f ∘ Prod.fst) :=
  fits_stack.mpr ⟨h,k⟩

/-- No sewings at all. -/
def loose (neg : ι → Bool) : Mesh ι := ⟨neg,id,univ,fun _ => rfl,fun _ _ => rfl⟩

lemma fits_loose (neg) (f : ι → ℂ → X) : (loose neg).Fits f :=
  fun _ h => (h trivial).elim

/-- Pair faces with their duplicates, like a collection of isolated pillows. -/
def split (M : Mesh ι) : Mesh (ι × Bool) := (loose M.neg).double

lemma closed_split (M : Mesh ι) : M.split.Closed := rfl

lemma fits_split (M : Mesh ι) (f : ι → ℂ → X) : M.split.Fits (f ∘ Prod.fst) :=
  (fits_loose _ _).double

lemma neg_split (M : Mesh ι) (i) : M.split.neg i = (M.neg i.1 ^^ i.2) := rfl

lemma neg_stack_eq_split (h : N.neg = M.rev.neg) :
    (M.stack N).neg = M.split.neg := by
  funext ⟨i,b⟩
  cases b <;> simp [stack,neg_split,h]

lemma twin_split (M : Mesh ι) (e b) : M.split.twin (layer e b) = layer e (!b) :=
  twin_double_rim (M := loose M.neg) trivial b

/-- Double of one triangle; `ε` indicates negative orientation of face `false`. -/
def pair (ε : Bool) : Mesh Bool where
  neg b := ε ^^ b
  rim := ∅
  twin e := (!e.1,e.2)
  invol _ := by simp
  fixed _ h := h.elim

lemma closed_pair (ε) : (pair ε).Closed := rfl

lemma neg_pair (ε b) : (pair ε).neg b = (ε ^^ b) := rfl

lemma fits_pair (ε) (f : ℂ → X) : (pair ε).Fits (fun _ => f) := by
  apply fits_iff_edge.mpr
  rintro ⟨_|_,j⟩ _ t _ <;> simp [swap,pair]

lemma component_split (M : Mesh ι) (i) : (pair (M.neg i)).Component M.split (Prod.mk i) where
  neg _ := rfl
  twin e := twin_split M (i,e.2) e.1
  rim _ := iff_of_false (M.closed_split.notMem _) ((closed_pair _).notMem _)
  inj _ _ e := (Prod.mk.inj e).2

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh
