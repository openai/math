module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Climate.Observe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Tracks
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Climate.Grove
import Mathlib.Tactic.Group

/-!
# Edge splitting into unary vertex labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Shadow Sample PrimeSpectrum
open Set Filter Topology
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W}
variable {N : Type} {m : N → Model k P}
namespace Climate

variable {D : Stage m} {a : N} [MetricSpace (m a).R]
variable {K : Type} [Group K] [TopologicalSpace K]
variable (c : Climate D a K)

/-- Exchangeable edges on positions of y, forming a 1-cocycle. -/
structure Edge (y : Finset P.I) (G : Type) [Group G] [TopologicalSpace G] where
  val : D.Rows → D.Rows → c.Sky → G
  on {p q} : Disjoint (spot p y) (spot q y) → c.On (spot p y ∪ spot q y) (val p q)
  congr {p p' q q'} : (∀ i ∈ y, p i = p' i) → (∀ i ∈ y, q i = q' i) →
    val p q = val p' q'
  move (r p q z) : val p q (c.fog r z) = val (r*p) (r*q) z
  triangle (p q r z) : val p q z * val q r z = val p r z

variable {c} {y : Finset P.I} {G : Type} [Group G] [TopologicalSpace G]

namespace Edge
variable (e : c.Edge y G)

theorem on_base {p} (d : Disjoint y (spot p y)) :
    c.On (y ∪ spot p y) (e.val 1 p) := by
  simpa using e.on (p := 1) (q := p) (by simpa)

theorem transfer {p q r s} (d : Disjoint (spot p y) (spot q y))
    (g : Disjoint (spot r y) (spot s y)) (z) :
    e.val r s z ∈ range (e.val p q) := by
  obtain ⟨t,h,j⟩ := zip_spot d g
  exact ⟨c.fog t z, by rw [e.move,e.congr h j]⟩


def enlarge {Y} (h : y ⊆ Y) : c.Edge Y G where
  val := e.val
  on d := (e.on (d.mono (spot_mono _ h) (spot_mono _ h))).mono
    (Finset.union_subset_union (spot_mono _ h) (spot_mono _ h))
  congr g j := e.congr (fun _ i => g _ (h i)) (fun _ i => j _ (h i))
  move := e.move
  triangle := e.triangle

theorem propagate {p} (d : Disjoint y (spot p y)) {u}
    (on : c.On y u) (split : ∀ z, e.val 1 p z = u z * (u (c.fog p z))⁻¹)
    (r s z) :
    e.val r s z = u (c.fog r z) * (u (c.fog s z))⁻¹ := by
  have aux (r s) (g : Disjoint (spot r y) (spot s y)) :
      e.val r s z = u (c.fog r z) * (u (c.fog s z))⁻¹ := by
    obtain ⟨t,h,j⟩ := zip_spot (p := 1) (q := p) (by simpa) g
    rw [← e.congr h j, ← e.move, split, ← fog_mul, ← on.congr h, ← on.congr j, mul_one]
  obtain ⟨q,f⟩ := fresh_spot D (spot r y ∪ spot s y) y
  rw [← e.triangle r q s, aux r q (f.mono_left Finset.subset_union_left),
    aux q s (f.symm.mono_right Finset.subset_union_right)]
  group

variable [IsTopologicalRing (m a).R] [Debit (m a).R]
variable [IsTopologicalGroup G] [TopologicalSpace.MetrizableSpace G]

omit [IsTopologicalRing (m a).R] [Debit (m a).R] [IsTopologicalGroup G]
  [TopologicalSpace.MetrizableSpace G] in
private theorem ad {p : D.Rows} (avo : ∀ i, p i ∉ y) (s : Finset P.I) :
    Disjoint y (spot p s) := by
  refine Finset.disjoint_right.mpr fun _ hi => ?_
  obtain ⟨_,_,rfl⟩ := Finset.mem_map.mp hi
  exact avo _

theorem reduction [Nontrivial c.vault] (h : c.Ready) :
    ∃ Y, y ⊆ Y ∧ ∃ p, (∀ i, p i ∉ Y) ∧
      ∃ w, c.On Y w ∧ ∃ H : Subgroup G, IsCompact (H : Set G) ∧
        ∀ z, (w z)⁻¹ * e.val 1 p z * w (c.fog p z) ∈ H := by
  obtain ⟨g⟩ := h.grove y
  obtain ⟨p,avo,f⟩ := g.bend
  have d : Disjoint y (spot p y) := (ad avo y).mono_left g.grows
  have on := e.on_base d
  refine ⟨_,g.grows,p,avo,g.reduce (fun i => e.val 1 (g.loc i))
    (fun i => e.on_base (g.root_disj i)) ?_ (isCompact_range on.cont) ?_
    p (ad avo _) _ on ?_⟩
  · intro b i z
    rw [e.move,g.succ, mul_one,e.congr (p' := 1) (g.same b) (fun _ _ => rfl)]
  · intro i z
    exact e.transfer (by simpa) (by simpa using g.root_disj i) z
  · intro i z
    rw [e.move,mul_one,e.triangle,e.congr (fun _ _ => rfl) (f i)]

private theorem compact_step (h : c.Ready) {p} (avo : ∀ i, p i ∉ y)
    {w} (hw : c.On y w)
    {H : Subgroup G} (ch : IsCompact (H : Set G))
    (m : ∀ z, (w z)⁻¹ * e.val 1 p z * w (c.fog p z) ∈ H) :
    ∃ u, c.On y u ∧ ∀ r s z, e.val r s z = u (c.fog r z) * (u (c.fog s z))⁻¹ := by
  have d := ad avo y
  have d' : Disjoint y (spot (p*p) y) := by rw [spot_mul]; exact ad avo _
  obtain ⟨q,qy,qz⟩ := zip_spot (p := (1 : D.Rows)) (q := p) (r := 1) (s := p*p) (y := y)
    (z := y) (by simpa) (by simpa)
  rw [mul_one] at qy
  have qz' i (hi : i ∈ spot p y) : q i = p i := by
    obtain ⟨_,hj,rfl⟩ := Finset.mem_map.mp hi
    exact qz _ hj
  have : CompactSpace H := isCompact_iff_compactSpace.mp ch
  let E z : H := ⟨_,m z⟩
  have on : c.On (y ∪ spot p y) E := On.subtype
    ((((hw.mono Finset.subset_union_left).pair (e.on_base d)).pair
      ((hw.fog p).mono Finset.subset_union_right)).post
        ((continuous_fst.fst.inv.mul continuous_fst.snd).mul continuous_snd)) _ _
  have tri z : E z * E (c.fog p z) = E (c.fog q z) := by
    apply Subtype.ext
    simp only [E, Subgroup.coe_mul]
    rw [e.move,e.move,mul_one,mul_one,e.congr qy qz,← e.triangle 1 p (p*p)]
    rw [← fog_mul,← fog_mul, hw.congr qz, hw.congr qy,fog_one]
    group
  have : TopologicalSpace.MetrizableSpace H := IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨v,hv,split⟩ := Rooted.splitCompact h.rooted y (spot p y) (spot p (spot p y)) p q d
    (Finset.disjoint_union_left.mpr ⟨ad avo _, spot_disj p d⟩) rfl rfl qy qz' E on tri
  have on := (hw.pair (hv.post continuous_subtype_val)).post continuous_mul
  refine ⟨_,on,e.propagate d on (fun z => ?_)⟩
  show e.val 1 p z = (w z * (v z).val) * (w (c.fog p z) * (v (c.fog p z)).val)⁻¹
  calc
    _ = w z * (E z).val * (w (c.fog p z))⁻¹ := by dsimp [E]; group
    _ = _ := by rw [split,Subgroup.coe_mul, Subgroup.coe_inv]; group

/-- Unary splitting of an exchangeable cocycle after growing the vertex. -/
theorem split [Nontrivial c.vault] (h : c.Ready) :
    ∃ Y, y ⊆ Y ∧ ∃ u, c.On Y u ∧
      ∀ r s z, e.val r s z = u (c.fog r z) * (u (c.fog s z))⁻¹ := by
  obtain ⟨Y,sub,p,avo,w,hw,H,ch,m⟩ := e.reduction h
  exact ⟨Y,sub,(e.enlarge sub).compact_step h avo hw ch m⟩

end Edge

section
variable {R : Type} [CommRing R] {x : PrimeSpectrum R} {b : R}

theorem nz_of_basic (m : x ∈ basicOpen b) : b ≠ 0 := fun h => m (h ▸ Ideal.zero_mem _)

theorem basic_of_idem (hb : IsIdempotentElem b) (h : b ≠ 0) :
    ∃ x, x ∈ basicOpen b := by
  by_contra! hn
  apply h
  apply lit_ext hb .zero
  rw [lit_zero,lit]
  exact eq_empty_of_forall_notMem fun _ m => m.elim fun x t => hn x t.1

theorem basic_compl (hb : IsIdempotentElem b) :
    x ∈ basicOpen (1-b) ↔ x ∉ basicOpen b := by
  rw [← (lit_spec hb.one_sub).2,← (lit_spec hb).2,lit_sub hb]
  rfl

theorem kill_idem (hb : IsIdempotentElem b) {d} (h : ∀ x, x ∈ basicOpen b → Dark x d) :
    d * b = 0 :=
  mul_zero_of_dark fun x => (em (x ∈ basicOpen b)).imp (h x)
    (fun hx => ⟨_,(basic_compl hb).mpr hx, by rw [mul_sub,mul_one,hb.eq,sub_self]⟩)
end

section
variable {M : Type} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  {u : c.Sky → M}
variable [IsTopologicalRing (m a).R] [Debit (m a).R]

theorem On.event (h : c.On y u) {U} (o : IsOpen U) :
    ∃ b, b ∈ c.pal y ∧ IsIdempotentElem b ∧
      (∀ z, u z ∈ U → z ∈ basicOpen b) ∧
      (∀ z, z ∈ basicOpen b → u z ∈ closure U) ∧
      (∀ g, (∀ z, u (c.orb g z) = u z) → c.spin g b = b) := by
  obtain ⟨d,p,e⟩ := h.dial
  refine ⟨d.ev (openEvent o),p _,d.idem _,fun z => ?_,fun z => ?_,fun g hg => ?_⟩
  · rw [← e]; exact d.read_hit o
  · rw [← e]; exact d.reads z _
  · have : d.map (c.spin g) (c.spin_isometry g).continuous = d :=
      Dial.ext_read fun z => by rw [Dial.map_read,e,e]; exact hg z
    exact congrArg (fun d => d.ev (openEvent o)) this

theorem On.near (h : c.On y u) {x U} (n : U ∈ 𝓝 (u x)) :
    ∃ b, b ∈ c.pal y ∧ IsIdempotentElem b ∧ x ∈ basicOpen b ∧
      ∀ z, z ∈ basicOpen b → u z ∈ U := by
  obtain ⟨V,v,cv,s⟩ := exists_mem_nhds_isClosed_subset n
  obtain ⟨b,p,i,r,t,_⟩ := h.event (isOpen_interior (s := V))
  exact ⟨b,p,i,r x (mem_interior_iff_mem_nhds.mpr v),fun z m =>
    s (closure_minimal interior_subset cv (t z m))⟩

theorem On.touch (h : c.On y u) {x U} (n : U ∈ 𝓝 (u x)) :
    ∀ᶠ g in 𝓝 (1:K), ∃ z, u z ∈ U ∧ u (c.orb g z) ∈ U := by
  obtain ⟨b,_,i,m,t⟩ := h.near n
  have : Continuous (fun g => b * c.spin g b) := continuous_const.mul (c.spin_cont b)
  filter_upwards [this.continuousAt.eventually_ne
    (by rw [c.spin_one,i.eq]; exact nz_of_basic m)] with g pos
  obtain ⟨z,w⟩ := basic_of_idem (i.mul (i.map (c.spin g))) pos
  rw [basicOpen_mul] at w
  exact ⟨z,t z w.1,t _ w.2⟩

end

/-- A unary reading fixed by row moves is constant. -/
theorem On.const {M : Type} [TopologicalSpace M] [T2Space M] {u : c.Sky → M}
    (h : c.On y u) (fix : ∀ p z, u (c.fog p z) = u z) (x z) :
    u x = u z := by
  obtain ⟨p,d⟩ := fresh_spot D y y
  obtain ⟨_,i,j⟩ := h.both (h.fog p) d x z
  rw [fix,fix,i] at j
  exact j

variable [IsTopologicalRing (m a).R] [Debit (m a).R] [Nontrivial c.vault]
variable [IsTopologicalGroup G] [TopologicalSpace.MetrizableSpace G] [IsTopologicalGroup K]

/-- A label with invariant ratios induces a continuous marking. -/
theorem On.mark {u : c.Sky → G} (h : c.On y u)
    (inv : ∀ p g z, u (c.fog p (c.orb g z)) * (u (c.orb g z))⁻¹ =
      u (c.fog p z) * (u z)⁻¹) :
    ∃ φ : ContinuousMonoidHom K G, ∀ g z, u (c.orb g z) = u z * (φ g)⁻¹ := by
  obtain ⟨x⟩ : Nonempty c.Sky := by infer_instance
  let f g z := (u (c.orb g z))⁻¹ * u z
  have eq g z : f g x = f g z := by
    have on : c.On y (f g) :=
      ((h.orb g).pair h).post (continuous_fst.inv.mul continuous_snd)
    refine on.const (fun p z => ?_) x z
    dsimp only [f]
    rw [← fog_orb, inv_mul_eq_iff_eq_mul, ← mul_assoc, inv, inv_mul_cancel_right]
  let φ : K →* G := {
    toFun := fun g => f g x
    map_one' := by simp [f]
    map_mul' := fun g h => by rw [eq g (c.orb h x)]; dsimp [f]; rw [orb_mul]; group
  }
  have cont : Continuous φ := by
    refine continuous_of_continuousAt_one φ ?_
    intro U n
    obtain ⟨V,v,W,w,s⟩ := mem_nhds_prod_iff.mp (show
        (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 (u x, u x) from
      (continuous_fst.inv.mul continuous_snd).continuousAt.preimage_mem_nhds (by simpa using n))
    rw [mem_map]
    filter_upwards [h.touch (inter_mem v w)] with g hv
    obtain ⟨z,l,r⟩ := hv
    change f g x ∈ U
    rw [eq g z]
    exact s (a := (_, _)) ⟨r.1,l.2⟩
  refine ⟨⟨φ,cont⟩,fun g z => ?_⟩
  change _ = _ * (f g x)⁻¹
  rw [eq g z]; dsimp [f]; group

end Climate
end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
