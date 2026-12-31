module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sample.Gate

/-!
# Dial labels
-/

/-!
## Labels by Borel event projections
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sample
open PrimeSpectrum

variable {M : Type} [TopologicalSpace M]

abbrev Event (s : Set M) := @MeasurableSet _ (borel M) s

theorem openEvent {s : Set M} (h : IsOpen s) : Event s := by
  borelize M; exact h.measurableSet

theorem closedEvent {s : Set M} (h : IsClosed s) : Event s := by
  borelize M; exact h.measurableSet

/-- Event label, compactly supported. Countable additivity is rank convergence
of increasing unions. We express it topologically. No Borel space instance is
needed on the target. -/
structure Dial (R : Type) [Ring R] [TopologicalSpace R]
    (M : Type) [TopologicalSpace M] where
  ev {s : Set M} : Event s → R
  univ : ev MeasurableSet.univ = 1
  compl {s} (h : Event s) : ev h.compl = 1 - ev h
  inter {s t} (h : Event s) (k : Event t) : ev (h.inter k) = ev h * ev k
  union_limit {s : ℕ → Set M} (h : ∀ i, Event (s i)) (mono : Monotone s) :
    Tendsto (fun i => ev (h i)) atTop (𝓝 (ev (MeasurableSet.iUnion h)))
  bounded : ∃ (C : Set M) (h : Event C), IsCompact C ∧ ev h = 1


namespace Dial

variable {N : Type} [TopologicalSpace N] {s t : Set M}

section
variable {R S : Type} [Ring R] [Ring S] [TopologicalSpace R] [TopologicalSpace S] (d : Dial R M)

theorem ext {d e : Dial R M} (h : ∀ {s} (hs : Event s), d.ev hs = e.ev hs) : d = e := by
  cases d; cases e; congr
  funext s hs
  exact h _

theorem cong (eq : s = t) {hs ht} : d.ev (s := s) hs = d.ev (s := t) ht := by
  cases eq; rfl

theorem idem (h : Event s) : IsIdempotentElem (d.ev h) :=
  (d.inter h h).symm.trans (d.cong (inter_self _))

theorem comm (h : Event s) (k : Event t) : Commute (d.ev h) (d.ev k) :=
  (d.inter h k).symm.trans ((d.cong (inter_comm ..)).trans (d.inter k h))

theorem empty : d.ev (closedEvent isClosed_empty) = 0 :=
  (d.cong compl_univ.symm).trans ((d.compl MeasurableSet.univ).trans (by rw [d.univ,sub_self]))

theorem mono (h : Event s) (k : Event t) (le : s ⊆ t) :
    d.ev h * d.ev k = d.ev h :=
  (d.inter h k).symm.trans (d.cong (inter_eq_self_of_subset_left le))

theorem full (h : Event s) (eq : d.ev h = 1) (k : Event t) (le : s ⊆ t) :
    d.ev k = 1 := by simpa [eq] using d.mono h k le

def In (B : Set R) : Prop := ∀ {s} (h : Event s), d.ev h ∈ B


def map (f : R →+* S) (hf : Continuous f) : Dial S M where
  ev h := f (d.ev h)
  univ := by rw [d.univ,map_one]
  compl _ := by rw [d.compl,map_sub,map_one]
  inter _ _ := by rw [d.inter,map_mul]
  union_limit h m := (hf.tendsto _).comp (d.union_limit h m)
  bounded := by
    obtain ⟨C,h,c,e⟩ := d.bounded
    exact ⟨C,h,c,by rw [e,map_one]⟩

@[simp] theorem map_ev (f : R →+* S) (hf) (h : Event s) :
    (d.map f hf).ev h = f (d.ev h) := rfl

def into (B : Subring R) (hd : d.In B) : Dial B M where
  ev h := ⟨d.ev h, hd h⟩
  univ := Subtype.ext d.univ
  compl h := Subtype.ext (d.compl h)
  inter h k := Subtype.ext (d.inter h k)
  union_limit h m := tendsto_subtype_rng.mpr (d.union_limit h m)
  bounded := by
    obtain ⟨C,h,c,e⟩ := d.bounded
    exact ⟨C,h,c,Subtype.ext e⟩

theorem into_ev (B : Subring R) (hd) (h : Event s) : ((d.into B hd).ev h : R) = d.ev h := rfl

theorem pre {f : M → N} (hf : Continuous f) {s} (hs : Event s) : Event (f ⁻¹' s) := by
  borelize M N
  exact hf.measurable hs


def post [T2Space N] {f : M → N} (hf : Continuous f) : Dial R N where
  ev h := d.ev (pre hf h)
  univ := d.univ
  compl h := d.compl (pre hf h)
  inter h k := d.inter (pre hf h) (pre hf k)
  union_limit {s} h m := by
    have eq := d.cong (preimage_iUnion (f := f) (s := s))
      (hs := pre hf (MeasurableSet.iUnion h))
      (ht := MeasurableSet.iUnion (fun i => pre hf (h i)))
    rw [eq]
    exact d.union_limit _ (fun _ _ le => preimage_mono (m le))
  bounded := by
    obtain ⟨C,h,c,e⟩ := d.bounded
    exact ⟨_,closedEvent (c.image hf).isClosed,c.image hf,
      d.full h e _ (subset_preimage_image ..)⟩

@[simp] theorem post_ev [T2Space N] {f : M → N} (hf : Continuous f) {s} (hs : Event s) :
    (d.post hf).ev hs = d.ev (pre hf hs) := rfl

end

theorem event_induction (P : ∀ {s : Set M}, Event s → Prop)
    (op : ∀ {s} (h : IsOpen s), P (openEvent h))
    (cm : ∀ {s} (h : Event s), P h → P h.compl)
    (both : ∀ {s t} (h : Event s) (k : Event t), P h → P k → P (h.inter k))
    (incr : ∀ {s : ℕ → Set M} (h : ∀ i, Event (s i)), Monotone s → (∀ i, P (h i)) →
      P (MeasurableSet.iUnion h))
    (hs : Event s) : P hs := by
  have cong {s t} {hs : Event s} (ht : Event t) (eq : t = s) (h : P hs) : P ht := by cases eq; exact h
  refine MeasurableSpace.generateFrom_induction {s | IsOpen s} (@P) (fun _ h _ => op h)
    (op isOpen_empty) (@cm) ?_ s hs
  intro u h hu
  change ∀ i, Event (u i) at h
  have acc (i) : ∃ k : Event (accumulate u i), P k := by
    induction i with
    | zero =>
      rw [show accumulate u 0 = u 0 by simp [Set.accumulate]]
      exact ⟨_, hu _⟩
    | succ i ih =>
      rw [accumulate_succ]
      obtain ⟨k,p⟩ := ih
      refine ⟨k.union (h _), ?_⟩
      exact cong _ (by rw [Set.compl_inter,compl_compl,compl_compl]) (cm _ (both _ _ (cm _ p) (cm _ (hu (i+1)))))
  choose k pk using acc
  exact cong _ iUnion_accumulate.symm (incr k monotone_accumulate pk)


theorem ext_open {R : Type} [Ring R] [TopologicalSpace R] [T2Space R] {d e : Dial R M}
    (h : ∀ {s} (hs : IsOpen s), d.ev (openEvent hs) = e.ev (openEvent hs)) : d = e := by
  refine ext (event_induction (fun hs => d.ev hs = e.ev hs) h
    (fun _ ih => by rw [d.compl,e.compl,ih]; assumption)
    (fun _ _ ih ik => by rw [d.inter,e.inter,ih,ik] <;> assumption)
    (fun h m eq => tendsto_nhds_unique_of_eventuallyEq
      (d.union_limit h m) (e.union_limit h m) (.of_forall eq)))

variable {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
variable (d : Dial R M)

/-- Read a label at a prime of a commutative context. -/
def Reads (p : PrimeSpectrum R) (x : M) : Prop :=
  ∀ {s} (h : Event s), p ∈ basicOpen (d.ev h) → x ∈ closure s

theorem has_read (p : PrimeSpectrum R) : ∃ x, d.Reads p x := by
  let I := {s : Set M // ∃ h, p ∈ basicOpen (d.ev (s := s) h)}
  let U (i : I) := (closure i.val)ᶜ
  by_contra! hn
  obtain ⟨C,h,c,e⟩ := d.bounded
  have : Nonempty I := ⟨⟨C,h,by rw [e]; exact p.isPrime.one_notMem⟩⟩

  obtain ⟨⟨s,k,hp⟩,sub⟩ := c.elim_directed_cover U (fun _ => isClosed_closure.isOpen_compl)
    (by
      intro x _
      by_contra no
      exact hn x (fun hs hps => by
        by_contra hxs
        exact no (mem_iUnion.mpr ⟨⟨_,hs,hps⟩,hxs⟩)))
    (by
      rintro ⟨s,h,ps⟩ ⟨t,k,pt⟩
      exact ⟨⟨_,h.inter k, by rw [d.inter h k,basicOpen_mul]; exact ⟨ps,pt⟩⟩,
        compl_subset_compl.mpr (closure_mono inter_subset_left),
        compl_subset_compl.mpr (closure_mono inter_subset_right)⟩)
  have f := d.full h e k.compl (fun x hx xs => sub hx (subset_closure xs))
  have z : d.ev k = 0 := by simpa [d.compl k] using f
  exact hp (by rw [z]; exact Ideal.zero_mem _)

def read (p : PrimeSpectrum R) : M := (d.has_read p).choose

theorem reads (p) : d.Reads p (d.read p) := (d.has_read p).choose_spec

theorem Reads.hit {d : Dial R M} {p x} (r : d.Reads p x) (h : IsOpen s) (hx : x ∈ s) :
    p ∈ basicOpen (d.ev (openEvent h)) := by
  intro hn
  have hh := r (openEvent h).compl (by
    rw [d.compl (openEvent h)]
    intro k
    exact p.isPrime.one_notMem (by simpa using p.asIdeal.add_mem k hn))
  rw [h.isClosed_compl.closure_eq] at hh
  exact hh hx


theorem read_hit {p} (h : IsOpen s) (hx : d.read p ∈ s) :
    p ∈ basicOpen (d.ev (openEvent h)) := Reads.hit (d.reads p) h hx

theorem Reads.eq_read [T2Space M] {d : Dial R M} {p x} (r : d.Reads p x) :
    x = d.read p := by
  by_contra hn
  obtain ⟨U,V,ou,ov,xu,yv,h⟩ := t2_separation hn
  have c := d.reads p _ (r.hit ou xu)
  obtain ⟨z,zv,zu⟩ := mem_closure_iff.mp c V ov yv
  exact disjoint_left.mp h zu zv

@[fun_prop] theorem continuous_read [RegularSpace M] : Continuous d.read := by
  refine continuous_def.mpr fun s h => isOpen_iff_forall_mem_open.mpr fun p hp => ?_
  obtain ⟨C,ch,cc,cs⟩ := exists_mem_nhds_isClosed_subset (h.mem_nhds hp)
  have b := d.read_hit isOpen_interior (mem_interior_iff_mem_nhds.mpr ch)
  exact ⟨_,fun q hq => cs (closure_minimal interior_subset cc (d.reads q _ hq)),
    (basicOpen _).isOpen,b⟩

@[simp] theorem map_read [T2Space M] (f : R →+* S) (hf) (p) :
    (d.map f hf).read p = d.read (comap f p) :=
  Reads.eq_read (fun h hp => (d.map f hf).reads p h hp)

@[simp] theorem post_read [T2Space N] {f : M → N} (hf : Continuous f) (p) :
    (d.post hf).read p = f (d.read p) :=
  (Reads.eq_read (fun h hp =>
    closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage hf) (d.reads p (pre hf h) hp))).symm


theorem dark_ev {p} (h : Event s) (no : p ∉ basicOpen (d.ev h)) :
    Dark p (d.ev h) :=
  ⟨1 - d.ev h,fun hn => p.isPrime.one_notMem (by
    have : d.ev h ∈ p.asIdeal := not_not.mp no
    simpa using p.asIdeal.add_mem hn this),
   by rw [mul_sub,mul_one,(d.idem h).eq,sub_self]⟩

open Classical in
theorem kill {a : R} (h : Event s) (zero : ∀ p, d.read p ∈ closure s → Dark p a) :
    a * d.ev h = 0 :=
  mul_zero_of_dark fun p => if hp : p ∈ basicOpen (d.ev h) then
    Or.inl (zero p (d.reads p h hp)) else Or.inr (d.dark_ev h hp)

variable [PerfectlyNormalSpace M] [T2Space R] [ContinuousMul R]

/-- Also for an open, it suffices to know vanishing on those readings themselves. -/
theorem kill_open {a : R} (h : IsOpen s) (zero : ∀ p, d.read p ∈ s → Dark p a) :
    a * d.ev (openEvent h) = 0 := by
  obtain ⟨u,ou,eq⟩ := h.isClosed_compl.isGδ.eq_iInter_nat
  let v := accumulate (fun i => (u i)ᶜ)
  have cv i : IsClosed (v i) := by
    induction i with
    | zero => simpa [v,Set.accumulate] using (ou 0).isClosed_compl
    | succ i ih =>
      unfold v
      rw [accumulate_succ]
      exact ih.union (ou _).isClosed_compl

  have sv : s = ⋃ i, v i := by
    unfold v
    rw [iUnion_accumulate, ← compl_iInter, ← eq, compl_compl]
  have b := d.union_limit (fun i => closedEvent (cv i)) monotone_accumulate
  rw [d.cong sv.symm (ht := openEvent h)] at b
  refine tendsto_nhds_unique_of_eventuallyEq (b.const_mul _) tendsto_const_nhds (.of_forall fun i =>
    d.kill _ (fun p hp => zero p ?_))
  rw [(cv i).closure_eq] at hp
  exact sv ▸ mem_iUnion.mpr ⟨_,hp⟩

private theorem agree (e : Dial R M) (eq : d.read = e.read) (h : IsOpen s) :
    d.ev (openEvent h) * e.ev (openEvent h) = d.ev (openEvent h) := by
  have k := d.kill_open h (a := 1 - e.ev (openEvent h)) (by
    intro p hp
    rw [eq] at hp
    exact ⟨_, e.read_hit h hp, by rw [sub_mul,one_mul,(e.idem _).eq,sub_self]⟩)
  rw [sub_mul,one_mul] at k
  exact (mul_comm ..).trans (sub_eq_zero.mp k).symm

/-- Readings determine labels. -/
theorem ext_read {d e : Dial R M} (eq : ∀ p, d.read p = e.read p) : d = e :=
  ext_open fun h => (d.agree e (funext eq) h).symm.trans
    ((mul_comm ..).trans (e.agree d (funext eq).symm h))

end Dial

end OAI.NumberTheory.Langlands.FundamentalCurve.Sample

end
end

/-!
## Continuous observations are exactly dial labels on complete contexts
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sample
open PrimeSpectrum

variable {R : Type} [CommRing R]
variable {M : Type} [TopologicalSpace M] {s t : Set M}

private theorem lit_baire {a : R} (ha : IsIdempotentElem a) {C} (hc : IsClosed C)
    (h : ∀ᵇ x, x ∈ lit a → x ∈ C) : lit a ⊆ C := by
  have cs : IsClosed {x | x ∈ lit a → x ∈ C} := by
    simp only [imp_iff_not_or]
    exact ((lit_spec ha).1.compl.isClosed.union hc)
  exact fun x => cs.closure_subset (dense_of_mem_residual h x)

private theorem lit_eq_baire {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ᵇ x, x ∈ lit a ↔ x ∈ lit b) : a = b :=
  lit_ext ha hb ((lit_baire ha (lit_spec hb).1.isClosed (h.mono fun _ => Iff.mp)).antisymm
    (lit_baire hb (lit_spec ha).1.isClosed (h.mono fun _ => Iff.mpr)))

private theorem baire_lit [ExtremallyDisconnected (Face R)] {g : Face R → M} (c : Continuous g)
    (h : Event s) :
    ∃ a : R, IsIdempotentElem a ∧ ∀ᵇ x, x ∈ lit a ↔ g x ∈ s := by
  borelize (Face R) M
  obtain ⟨U,o,e⟩ := (c.measurable h).baireMeasurableSet.residualEq_isOpen
  obtain ⟨a,id,eq⟩ := lit_exists
    ⟨isClosed_closure, ExtremallyDisconnected.open_closure _ o⟩
  exact ⟨a,id, eventuallyEqSet_iff.mp (show lit a =ᵇ g ⁻¹' s by
    rw [eq]; exact (closure_residualEq o.isLocallyClosed).trans e.symm)⟩

variable [MetricSpace R] [IsTopologicalRing R] [Debit R] [CompleteSpace R]

/-- On a complete context, all observations in a metrizable (even Hausdorff)
space are represented by dials. -/
theorem tune_exists [T2Space M] {f : PrimeSpectrum R → M} (hf : Continuous f) :
    ∃ d : Dial R M, d.read = f := by
  obtain ⟨g,c,e⟩ := face_lift hf
  have := face_ed (R := R)
  choose ev id law using show ∀ ⦃s⦄ (_ : Event s), ∃ a : R, IsIdempotentElem a ∧
    ∀ᵇ x, x ∈ lit a ↔ g x ∈ s from fun _ h => baire_lit c h
  have mono {s t} (h : Event s) (k : Event t) (le : s ⊆ t) : lit (ev h) ⊆ lit (ev k) := by
    apply lit_baire (id h) (lit_spec (id k)).1.isClosed
    filter_upwards [law h, law k] with x hs ht using fun hx => ht.mpr (le (hs.mp hx))
  have full {s} (h : Event s) (le : range g ⊆ s) : ev h = 1 := by
    refine lit_eq_baire (id h) .one ?_
    rw [lit_one]
    exact (law h).mono fun x hx => hx.trans (iff_of_true (le (mem_range_self _)) trivial)

  let d : Dial R M :=
    { ev := @ev
      univ := full _ (subset_univ _)
      compl h := lit_eq_baire (id _) (id h).one_sub (by
        rw [lit_sub (id h)]
        filter_upwards [law h.compl,law h] with _ u v using u.trans (not_congr v.symm))
      inter h k := lit_eq_baire (id _) ((id h).mul (id k)) (by
        rw [lit_mul (id h) (id k)]
        filter_upwards [law (h.inter k),law h,law k] with _ u v w
          using u.trans (and_congr v.symm w.symm))
      bounded :=
        ⟨_,closedEvent (isCompact_range c).isClosed,isCompact_range c, full _ (Subset.refl _)⟩
      union_limit {s} h m := by
        refine absorbing_lub (fun i => id (h i)) (id _)
          (fun i => (eventually_ge_atTop i).mono fun j le =>
            (lit_le (id _) (id _)).mp (mono _ _ (m le)))
          (fun i => mono _ _ (subset_iUnion _ _))
          (fun b hb up => lit_baire (id _) (lit_spec hb).1.isClosed ?_)
        filter_upwards [law (MeasurableSet.iUnion h),
          eventually_countable_forall.mpr (fun i => law (h i))] with x u v hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp (u.mp hx)
        exact up i ((v i).mpr hi) }
  refine ⟨d, funext fun p => (Dial.Reads.eq_read ?_).symm⟩
  intro s h hp
  rw [← e]
  exact lit_baire (id h) (isClosed_closure.preimage c)
    ((law h).mono fun _ hx hy => subset_closure (hx.mp hy))
    (((lit_spec (id h)).2 p).mpr hp)


def tune [T2Space M] (f : PrimeSpectrum R → M) (hf : Continuous f) : Dial R M :=
  (tune_exists hf).choose

@[simp] theorem tune_read [T2Space M] (f : PrimeSpectrum R → M) (hf) :
    (tune f hf).read = f :=
  (tune_exists hf).choose_spec

end OAI.NumberTheory.Langlands.FundamentalCurve.Sample

end
end
