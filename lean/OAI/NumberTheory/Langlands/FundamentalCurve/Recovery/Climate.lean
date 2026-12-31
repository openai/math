module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sample.Dial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold

/-!
# Climate for sample calculus

The basic operator setup for splitting torsors on unary stages (abstract).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Shadow Sample PrimeSpectrum
open Set Filter Topology
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W}
variable {N : Type} {m : N → Model k P}

/-- Action of row placements in a model. -/
abbrev rmap (D : Stage m) (a : N) (p : D.Rows) :=
  (m a).move (D.rowMove p)

/-- Auxiliary ring of completed operators on finite words, compact
group action fixing observables. -/
structure Climate (D : Stage m) (a : N) [MetricSpace (m a).R]
    (K : Type) [Group K] [TopologicalSpace K] where
  ice : Finset P.I → Subring (m a).R
  mono : Monotone ice
  supp {s x} : x ∈ ice s → x ∈ (m a).onWord s
  complete (s) : IsComplete (ice s : Set (m a).R)
  row (p : D.Rows) {s x} : x ∈ ice s → rmap D a p x ∈ ice (s.map p.emb)
  isometry (p : D.Rows) : Isometry (rmap D a p)
  independent {s t x y} : Disjoint s t → x ∈ ice s → y ∈ ice t →
    x ≠ 0 → y ≠ 0 → x*y ≠ 0
  read_inj : Function.Injective (D.read a)
  read_ice {s x} : x ∈ D.word s → D.read a x ∈ ice s
  tr : K → (m a).R → (m a).R
  tr_mem (g) {s x} : x ∈ ice s → tr g x ∈ ice s
  tr_read (g x) : tr g (D.read a x) = D.read a x
  tr_one {s x} : x ∈ ice s → tr 1 x = x
  tr_mul (g h) {s x} : x ∈ ice s → tr (g*h) x = tr h (tr g x)
  tr_add (g) {s x y} : x ∈ ice s → y ∈ ice s →
    tr g (x+y) = tr g x + tr g y
  tr_prod (g) {s x y} : x ∈ ice s → y ∈ ice s →
    tr g (x*y) = tr g x * tr g y
  tr_dist (g) {s x y} : x ∈ ice s → y ∈ ice s →
    dist (tr g x) (tr g y) = dist x y
  tr_cont {s x} : x ∈ ice s → Continuous (fun g => tr g x)
  tr_row (g p) {s x} : x ∈ ice s →
    tr g (rmap D a p x) = rmap D a p (tr g x)


namespace Climate

variable {D : Stage m} {a : N} [MetricSpace (m a).R]
variable {K : Type} [Group K] [TopologicalSpace K]
variable (c : Climate D a K)

/-- Bicommutant of observables in the ice ring. -/
def vault : Subring (m a).R where
  carrier := {x | (∃ s, x ∈ c.ice s) ∧ ∀ ⦃s y⦄, y ∈ c.ice s →
    (∀ u, Commute (D.read a u) y) → Commute x y}
  zero_mem' := ⟨⟨∅,(c.ice _).zero_mem⟩,fun _ _ _ _ => .zero_left _⟩
  one_mem' := ⟨⟨∅,(c.ice _).one_mem⟩,fun _ _ _ _ => .one_left _⟩
  neg_mem' := by
    rintro _ ⟨⟨s,h⟩,k⟩
    exact ⟨⟨_,(c.ice _).neg_mem h⟩,fun _ _ g l => (k g l).neg_left⟩
  add_mem' := by
    rintro _ _ ⟨⟨s,h⟩,k⟩ ⟨⟨t,l⟩,r⟩
    exact ⟨⟨s ∪ t,(c.ice _).add_mem (c.mono Finset.subset_union_left h)
      (c.mono Finset.subset_union_right l)⟩,fun _ _ g f => (k g f).add_left (r g f)⟩
  mul_mem' := by
    rintro _ _ ⟨⟨s,h⟩,k⟩ ⟨⟨t,l⟩,r⟩
    exact ⟨⟨s ∪ t,(c.ice _).mul_mem (c.mono Finset.subset_union_left h)
      (c.mono Finset.subset_union_right l)⟩,fun _ _ g f => (k g f).mul_left (r g f)⟩

theorem read_comm {x} (hx : x ∈ c.vault) (u) : Commute (D.read a u) x := by
  obtain ⟨_,hu⟩ := u.cover
  exact (hx.2 (c.read_ice hu) (fun v => (Commute.all v u).map _)).symm

theorem comm {x y} (hx : x ∈ c.vault) (hy : y ∈ c.vault) : Commute x y := by
  obtain ⟨_,g⟩ := hy.1
  exact hx.2 g (c.read_comm hy)

instance : CommRing c.vault where
  __ := (inferInstance : Ring c.vault)
  mul_comm x y := Subtype.ext (c.comm x.property y.property)

theorem read_mem (u) : D.read a u ∈ c.vault := by
  obtain ⟨_,hu⟩ := u.cover
  exact ⟨⟨_,c.read_ice hu⟩,fun _ _ _ k => k u⟩

/-- Generic chart map to vault. -/
def view : D.Chart →+* c.vault :=
  (D.read a).toRingHom.codRestrict c.vault c.read_mem

theorem view_inj : Function.Injective c.view :=
  fun _ _ h => c.read_inj (congrArg Subtype.val h)

/-- Palette on given word. -/
def pal (s : Finset P.I) : Subring c.vault := (c.ice s).comap c.vault.subtype

theorem pal_mono : Monotone c.pal :=
  fun _ _ h _ hx => c.mono h hx

theorem pal_supp {s x} (h : x ∈ c.pal s) : x.val ∈ (m a).onWord s :=
  c.supp h

theorem pal_cover (x : c.vault) : ∃ s, x ∈ c.pal s := x.property.1

theorem view_pal {s u} (h : u ∈ D.word s) : c.view u ∈ c.pal s := c.read_ice h

theorem closed_in [IsTopologicalRing (m a).R]
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → (m a).R} {s x}
    (hx : x ∈ c.ice s) (h : Tendsto f l (𝓝 x)) (hv : ∀ i, f i ∈ c.vault) :
    x ∈ c.vault := by
  refine ⟨⟨s,hx⟩,fun _ y hy g => tendsto_nhds_unique_of_eventuallyEq
    (h.mul_const y) (h.const_mul y) (.of_forall fun i => (hv i).2 hy g)⟩

instance [IsTopologicalRing (m a).R] (s) : CompleteSpace (c.pal s) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f h
  have hh : CauchySeq (fun i => (f i).val.val) := by
    rw [Metric.cauchySeq_iff] at *
    exact h
  obtain ⟨x,hx,t⟩ := (c.complete s) _ hh (Filter.le_principal_iff.mpr
    (mem_map.mpr (Eventually.of_forall fun i => (f i).property)))
  refine ⟨⟨⟨x,c.closed_in hx t (fun i => (f i).val.property)⟩,hx⟩,?_⟩
  have : Tendsto (fun i => (f i).val.val) atTop (𝓝 x) := t
  rw [Metric.tendsto_nhds] at this ⊢
  exact this

theorem inv_mem {x y s} (hx : x ∈ c.vault) (hy : y ∈ c.ice s)
    (e : x*y = 1) (e' : y*x = 1) : y ∈ c.vault := by
  refine ⟨⟨_,hy⟩,fun _ z hz g => ?_⟩
  show y*z = z*y
  calc
    _ = y*z*(x*y) := by rw [e,mul_one]
    _ = (y*x)*(z*y) := by rw [← mul_assoc, mul_assoc y, ← hx.2 hz g]; simp only [mul_assoc]
    _ = _ := by rw [e',one_mul]

omit [MetricSpace (m a).R] in
private theorem rmap_inv (p : D.Rowsˣ) (x : (m a).R) :
    rmap D a p⁻¹.val (rmap D a p.val x) = x := by
  refine ((m a).move_mul ..).symm.trans ?_
  change rmap D a (p⁻¹.val * p.val) x = x
  rw [Units.inv_mul]
  exact (m a).move_one x

theorem rmap_mem (p : D.Rows) {x} (hx : x ∈ c.vault) : rmap D a p x ∈ c.vault := by
  obtain ⟨s,h⟩ := hx.1
  obtain ⟨q,e⟩ := p.approximate s
  have eq : rmap D a q.val x = rmap D a p x := (m a).move_congr (c.supp h) e
  rw [← eq]
  refine ⟨⟨_,c.row _ h⟩,fun _ y hy g => ?_⟩
  have hx' := hx.2 (c.row q⁻¹.val hy) (fun u => by
    have := (g (D.rowMap q.val u)).map (rmap D a q⁻¹.val)
    change Commute (rmap D a q⁻¹.val (rmap D a q.val _)) _ at this
    rwa [rmap_inv] at this)
  have ex : rmap D a q.val (rmap D a q⁻¹.val y) = y := by simpa using rmap_inv q⁻¹ y
  simpa only [ex] using hx'.map (rmap D a q.val)

/-- Push along a row placement. -/
def push (p : D.Rows) : c.vault →+* c.vault :=
  (((rmap D a p).toRingHom).comp c.vault.subtype).codRestrict c.vault
    (fun x => c.rmap_mem p x.property)

theorem push_isometry (p) : Isometry (c.push p) :=
  fun x y => c.isometry p x.val y.val

theorem push_one (x) : c.push 1 x = x := Subtype.ext ((m a).move_one x.val)

theorem push_mul (p q x) : c.push (p*q) x = c.push p (c.push q x) :=
  Subtype.ext ((m a).move_mul (D.rowMove p) (D.rowMove q) x.val)

theorem push_pal (p) {s x} (h : x ∈ c.pal s) :
    c.push p x ∈ c.pal (s.map p.emb) := c.row p h

theorem push_congr {p q} {s x} (h : x ∈ c.pal s) (e : ∀ i ∈ s, p i = q i) :
    c.push p x = c.push q x :=
  Subtype.ext ((m a).move_congr (c.pal_supp h) e)

theorem push_view (p x) : c.push p (c.view x) = c.view (D.rowMap p x) := rfl

private theorem jointly {x y} (hx : ∃ s, x ∈ c.ice s) (hy : ∃ s, y ∈ c.ice s) :
    ∃ s, x ∈ c.ice s ∧ y ∈ c.ice s := by
  obtain ⟨s,h⟩ := hx
  obtain ⟨t,g⟩ := hy
  exact ⟨s ∪ t,c.mono Finset.subset_union_left h,c.mono Finset.subset_union_right g⟩

private theorem tr_comm (g) {x y s t} (hx : x ∈ c.ice s) (hy : y ∈ c.ice t) (h : Commute x y) :
    Commute (c.tr g x) (c.tr g y) := by
  obtain ⟨r,a,b⟩ := c.jointly ⟨_,hx⟩ ⟨_,hy⟩
  show _ * _ = _ * _
  rw [← c.tr_prod _ a b, h, c.tr_prod _ b a]

theorem tr_vault (g) {x} (hx : x ∈ c.vault) : c.tr g x ∈ c.vault := by
  obtain ⟨_,h⟩ := hx.1
  refine ⟨⟨_,c.tr_mem g h⟩,fun _ y hy k => ?_⟩
  have hx' := hx.2 (c.tr_mem g⁻¹ hy) (fun u => by
    obtain ⟨_,hu⟩ := u.cover
    simpa only [c.tr_read] using c.tr_comm g⁻¹ (c.read_ice hu) hy (k u))
  simpa only [← c.tr_mul _ _ hy, inv_mul_cancel,c.tr_one hy] using c.tr_comm g h
    (c.tr_mem _ hy) hx'

/-- Right action on vault. -/
def spin (g : K) : c.vault →+* c.vault where
  toFun x := ⟨c.tr g x.val,c.tr_vault g x.property⟩
  map_one' := Subtype.ext (by simpa using c.tr_read g 1)
  map_zero' := Subtype.ext (by simpa using c.tr_read g 0)
  map_mul' x y := by
    obtain ⟨_,h,j⟩ := c.jointly x.property.1 y.property.1
    exact Subtype.ext (c.tr_prod _ h j)
  map_add' x y := by
    obtain ⟨_,h,j⟩ := c.jointly x.property.1 y.property.1
    exact Subtype.ext (c.tr_add _ h j)

theorem spin_isometry (g) : Isometry (c.spin g) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨_,h,j⟩ := c.jointly x.property.1 y.property.1
  exact c.tr_dist _ h j

theorem spin_one (x) : c.spin 1 x = x := by
  obtain ⟨_,h⟩ := x.property.1
  exact Subtype.ext (c.tr_one h)

theorem spin_mul (g h x) : c.spin (g*h) x = c.spin h (c.spin g x) := by
  obtain ⟨_,e⟩ := x.property.1
  exact Subtype.ext (c.tr_mul _ _ e)

theorem spin_pal (g) {s x} (h : x ∈ c.pal s) : c.spin g x ∈ c.pal s := c.tr_mem g h

theorem spin_view (g x) : c.spin g (c.view x) = c.view x :=
  Subtype.ext (c.tr_read _ x)

theorem spin_push (g p x) : c.spin g (c.push p x) = c.push p (c.spin g x) := by
  obtain ⟨_,h⟩ := x.property.1
  exact Subtype.ext (c.tr_row _ _ h)

theorem spin_cont (x) : Continuous (fun g => c.spin g x) := by
  obtain ⟨_,h⟩ := x.property.1
  exact (c.tr_cont h).subtype_mk _

def preview (s) : D.word s →+* c.pal s :=
  (c.view.comp (D.word s).val.toRingHom).codRestrict _ (fun x => c.view_pal x.property)

/-- Compression datum on a frame y, proxy v and unchecked spectator w. -/
structure Blade (y v w : Finset P.I) where
  fold : D.Fold
  map : D.word (v ∪ y) →+* D.Chart
  rho : c.vault →+* (m a).R
  map_fold (u) (h : u ∈ D.word v) :
    map ⟨u,D.word_mono Finset.subset_union_left h⟩ = fold.map u
  fixed {x} : x ∈ c.pal w → rho x = x.val
  fixes : fold.Fixes w
  via_map (u) (h) : D.read a (map ⟨u,h⟩) = rho (c.view u)
  via_fold (u) : u ∈ D.word (w ∪ v) → D.read a (fold.map u) = rho (c.view u)

/-- Shared gate configuration; A is intended for selection of a neighborhood on x.
Producing the blade in the trap will allow forcing E true. -/
structure Trap (x y : Finset P.I) where
  A : c.vault
  E : c.vault
  H : c.vault
  gate : D.Chart
  palA : A ∈ c.pal x
  palE : E ∈ c.pal y
  onWord : gate ∈ D.word (x ∪ y)
  idemA : IsIdempotentElem A
  idemE : IsIdempotentElem E
  fixedA (g) : c.spin g A = A
  pos : H ≠ 0
  inside : A * H = H
  killed : c.view gate * H = 0
  factor : c.view gate ∣ A * (1-E)

def slide {M : Type} [TopologicalSpace M] (p : D.Rows) (d : Dial (m a).R M) :
    Dial (m a).R M :=
  d.map (rmap D a p).toRingHom (c.isometry p).continuous

/-- Splitting of one compact cocycle. p shifts y→z→t; q fixes y, sends z→t. -/
def Rooted : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    (y z t : Finset P.I) (p q : D.Rows),
    Disjoint y z → Disjoint (y ∪ z) t →
    y.map p.emb = z → z.map p.emb = t →
    (∀ i ∈ y, q i = i) → (∀ i ∈ z, q i = p i) →
    ∀ (d : Dial (m a).R G), d.In (c.ice (y ∪ z)) →
    ∀ (j : Dial (m a).R (G × G)), j.In (c.ice (y ∪ z ∪ t)) →
    j.post continuous_fst = d → j.post continuous_snd = c.slide p d →
    j.post (continuous_fst.mul continuous_snd) = c.slide q d →
    ∃ u : Dial (m a).R G, u.In (c.ice y) ∧
    ∃ l : Dial (m a).R (G × G), l.In (c.ice (y ∪ z)) ∧
      l.post continuous_fst = u ∧ l.post continuous_snd = c.slide p u ∧
      l.post (continuous_fst.mul continuous_snd.inv) = d

structure Dry (f : D.Fold) : Prop where
  iso : Isometry (f.atModel a)
  ice {s x} : x ∈ c.ice s → f.atModel a x ∈ c.ice (s.image f.row)

/-- A retained group element cannot be distinguished on an event by an observable,
even using a control event at a fresh position. -/
def Retained (g : K) : Prop :=
  ∀ {x y : Finset P.I}, Disjoint x y →
  ∀ {A B}, A ∈ c.pal x → B ∈ c.pal y →
  IsIdempotentElem A → IsIdempotentElem B →
  A ≠ 0 → B ≠ 0 →
  ∀ u, c.view u * (A*B) = 0 → (1 - c.view u) * (c.spin g A * B) ≠ 0

/-- Splitting inputs, apart from MatrixRoom and the phase atlas. -/
structure Ready : Prop where
  merges : D.Merges c.Dry
  kill (y v) (d : D.word y) :
    Disjoint y v → ¬ IsUnit (c.preview y d) →
    ∃ b : c.Blade y v ∅, b.rho (c.view d.val) = 0
  force (x y v w) :
    Disjoint x y → Disjoint (x ∪ y) v → Disjoint (x ∪ y ∪ v) w →
    ∀ t : c.Trap x y, ∃ b : c.Blade y v w, b.rho t.E = 1
  rooted : c.Rooted
