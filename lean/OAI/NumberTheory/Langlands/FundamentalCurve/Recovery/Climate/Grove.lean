module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Climate.Observe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Tracks
import OAI.NumberTheory.Langlands.FundamentalCurve.Sample.Halo

/-!
# Packing one half of an outgoing family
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

/-- A sequence of positions, and two rows shifting the sequence
(prepending false or true). A dry fold packs the left-shifted
positions and fixes the right-shifted. -/
structure Grove (y : Finset P.I) where
  loc : List Bool → D.Rows
  root_disj (i) : Disjoint y (spot (loc i) y)
  shift : Bool → D.Rows
  same (b) : ∀ j ∈ y, shift b j = j
  succ (b i) : shift b * loc i = loc (b :: i)
  fold : D.Fold
  dry : c.Dry fold
  Y : Finset P.I
  grows : y ⊆ Y
  disj (i) : Disjoint Y (spot (loc i) y)
  pack (i) : (y ∪ spot (loc (false :: i)) y).image fold.row ⊆ Y
  fix (i) : fold.Fixes ↑(y ∪ spot (loc (true :: i)) y)

variable {c} {y : Finset P.I}

private def locate (p : Bool → D.Rows) (r : D.Rows) : List Bool → D.Rows
  | [] => p true * r
  | b :: i => p b * locate p r i


theorem Ready.grove (h : c.Ready) (y : Finset P.I) : Nonempty (c.Grove y) := by
  obtain ⟨l,q,ll,qq,forked⟩ := fork D y.countable_toSet
  let p : Bool → D.Rows := fun b => cond b q l
  have fix (b) : ∀ j ∈ y, p b j = j := by cases b; exact ll; exact qq
  obtain ⟨r,rd⟩ := fresh_spot D y y
  let t := locate p r
  have step {s : D.Rows} (d : Disjoint y (spot s y)) (b) : Disjoint y (spot (p b*s) y) := by
    have eq : spot (p b) y = y := (spot_congr (q := 1) (fix b)).trans (spot_one D y)
    simpa only [spot_mul,eq] using spot_disj (p b) d
  have di (i) : Disjoint y (spot (t i) y) := by
    induction i with
    | nil => exact step rd true
    | cons b _ ih => exact step ih b
  let S : Set P.I := ↑(spot r y) ∪ ⋃ i, ↑(spot (t i) y)
  have ct : S.Countable :=
    (spot r y).countable_toSet.union (countable_iUnion fun i => (spot (t i) y).countable_toSet)
  have sub : S ⊆ (y : Set P.I)ᶜ := by
    rintro j (m|m)
    · exact Finset.disjoint_right.mp rd m
    · obtain ⟨i,hi⟩ := mem_iUnion.mp m
      exact Finset.disjoint_right.mp (di i) hi
  have d : Disjoint (l '' S) ((y : Set P.I) ∪ q '' S) := by
    rw [disjoint_union_right]
    refine ⟨disjoint_left.mpr ?_, forked.mono (image_mono sub) (image_mono sub)⟩
    rintro _ ⟨j,js,rfl⟩ m
    have e : l j = j := l.injective (ll _ m)
    exact sub js (e ▸ m)
  obtain ⟨f,k,g,m,_⟩ := h.merges.pack _ _ (ct_le (ct.image l))
    (ct_lt (y.countable_toSet.union (ct.image q))) d
  have lands (b i) : (spot (t (b :: i)) y : Set P.I) ⊆ p b '' S := by
    change (spot (p b * t i) y : Set P.I) ⊆ _
    rw [spot_mul,spot_coe]
    exact image_mono (fun _ v => .inr (mem_iUnion.mpr ⟨i,v⟩))
  refine ⟨⟨t,di,p,fix,fun _ _ => rfl,f,g,insert k y,Finset.subset_insert .., fun i => ?_,
    fun i => ?_, fun i => ?_⟩⟩
  · rw [Finset.disjoint_insert_left]
    refine ⟨fun hk => m.fresh ?_,di i⟩
    match i with
    | false :: i => exact .inl (lands _ _ hk)
    | true :: i => exact .inr (.inr (lands _ _ hk))
    | [] =>
        change k ∈ (spot (q*r) y : Set P.I) at hk
        rw [spot_mul,spot_coe] at hk
        exact .inr (.inr (image_mono subset_union_left hk))
  · intro _ j
    obtain ⟨v,vv,rfl⟩ := Finset.mem_image.mp j
    rcases Finset.mem_union.mp vv with a|a
    · rw [m.fixes.row _ (.inl a)]; exact Finset.mem_insert_of_mem a
    · rw [m.row _ (lands false i a)]; exact Finset.mem_insert_self ..
  · have s : ((y ∪ spot (t (true :: i)) y : Finset P.I) : Set P.I) ⊆ (y : Set P.I) ∪ q '' S := by
      rw [Finset.coe_union]; exact union_subset_union (Subset.refl _) (lands true i)
    exact ⟨fun _ e => m.fixes.row _ (s e),fun le => m.fixes.fixed (le.trans s)⟩

namespace Grove
variable (g : c.Grove y)

/-- A row moving Y away, leaving the sequence fixed. -/
theorem bend :
    ∃ p : D.Rows, (∀ i, p i ∉ g.Y) ∧
      ∀ i j, j ∈ y → (p * g.loc i) j = g.loc i j := by
  let S : Set P.I := ⋃ i, ↑(spot (g.loc i) y)
  have ct : S.Countable := countable_iUnion fun _ => Finset.countable_toSet _
  have d : Disjoint S (g.Y : Set P.I) :=
    disjoint_left.mpr (fun _ v => (mem_iUnion.mp v).elim fun i hi =>
      Finset.disjoint_right.mp (g.disj i) hi)
  obtain ⟨p,h,j⟩ := Recovery.bend D ct g.Y.countable_toSet d
  exact ⟨p,j,fun i _ m => h _ (mem_iUnion.mpr ⟨i,Finset.mem_map_of_mem _ m⟩)⟩

private theorem hit_sub {R : Type} [CommRing R] (S : Subring R) {ι : Type}
    {e : ι → R} (h : ∀ i, e i ∈ S) (s) : someHit e s ∈ S :=
  S.sub_mem S.one_mem (S.prod_mem (fun i _ => S.sub_mem S.one_mem (h i)))

variable [IsTopologicalRing (m a).R] [Debit (m a).R]

/-- Limit of an exchangeable family of projections, on the grown palette. -/
private theorem limit (e : List Bool → c.vault) (id : ∀ i, IsIdempotentElem (e i))
    (pal : ∀ i, e i ∈ c.pal (y ∪ spot (g.loc i) y))
    (step : ∀ b i, c.push (g.shift b) (e i) = e (b :: i)) :
    ∃ v : c.pal g.Y, IsIdempotentElem v ∧ Tendsto (someHit e) atTop (𝓝 v.val) := by
  let f := (g.fold.atModel a).toRingHom.comp c.vault.subtype
  let w := someHit e
  let u (b) := c.push (g.shift b) ∘ w
  have fi : Isometry f := g.dry.iso.comp isometry_subtype_coe
  have cy : CauchySeq (f ∘ u false) := fi.uniformContinuous.comp_cauchySeq
    ((c.push_isometry _).uniformContinuous.comp_cauchySeq (cauchy_someHit id))
  have mem s : f (u false s) ∈ c.ice g.Y := by
    let S := (c.ice g.Y).comap (f.comp (c.push (g.shift false)))
    have h i : e i ∈ S := by
      change f (c.push _ _) ∈ c.ice g.Y
      rw [step]
      exact c.mono (g.pack i) (g.dry.ice (pal _))
    exact hit_sub S h s
  have fixed s : f (u true s) = (u true s).val := by
    let S := (f.eqLocus c.vault.subtype).comap (c.push (g.shift true))
    have h i : e i ∈ S := by
      change f (c.push _ _) = (c.push (g.shift true) (e i)).val
      rw [step]
      exact (g.fix i).fixed (Subset.refl _) (c.pal_supp (pal _))
    exact hit_sub S h s
  obtain ⟨x,hx,t⟩ := c.complete _ _ cy (le_principal_iff.mpr
    (mem_map.mpr (Eventually.of_forall mem)))
  change Tendsto (fun s => f (u false s)) atTop (𝓝 x) at t
  have gap (b) : Tendsto (fun s => dist (w s) (u b s)) atTop (𝓝 0) :=
    someHit_shift id _ (c.push_isometry _) (fun i => ⟨_,step b i⟩)
  have t₁ : Tendsto (fun s => f (w s)) atTop (𝓝 x) :=
    t.congr_dist ((gap false).congr fun _ => by rw [fi.dist_eq,dist_comm])
  have t₂ : Tendsto (fun s => f (u true s)) atTop (𝓝 x) :=
    t₁.congr_dist ((gap true).congr fun _ => by rw [fi.dist_eq])
  have t₃ : Tendsto (fun s => (w s).val) atTop (𝓝 x) :=
    (t₂.congr fixed).congr_dist ((gap true).congr fun _ => dist_comm ..)
  let v : c.pal g.Y := ⟨⟨x,c.closed_in hx t₃ (fun s => (w s).property)⟩,hx⟩
  have tw : Tendsto w atTop (𝓝 v.val) := tendsto_subtype_rng.mpr t₃
  exact ⟨v,Subtype.ext (limit_idem id tw),tw⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace.MetrizableSpace G]

/-- Compact-group reduction. Here p moves Y to a disjoint spot. x are
the outgoing edges, and e is the edge from y to its spot via p. -/
theorem reduce [Nontrivial c.vault]
    (x : List Bool → c.Sky → G)
    (pal : ∀ i, c.On (y ∪ spot (g.loc i) y) (x i))
    (step : ∀ b i z, x i (c.fog (g.shift b) z) = x (b::i) z)
    {C} (ck : IsCompact C) (bnd : ∀ i z, x i z ∈ C)
    (p) (d : Disjoint g.Y (spot p g.Y))
    (e : c.Sky → G) (pe : c.On (y ∪ spot p y) e)
    (triangle : ∀ i z, e z * x i (c.fog p z) = x i z) :
    ∃ (w : c.Sky → G), c.On g.Y w ∧ ∃ H : Subgroup G, IsCompact (H : Set G) ∧
      ∀ z, (w z)⁻¹ * e z * w (c.fog p z) ∈ H := by
  choose X palX r using fun i => (pal i).dial
  let move q (d : Dial c.vault G) := d.map (c.push q) (c.push_isometry q).continuous
  have rm i q z : (move q (X i)).read z = x i (c.fog q z) := by
    rw [Dial.map_read,r]; rfl
  have stepX b i : move (g.shift b) (X i) = X (b::i) :=
    Dial.ext_read fun z => by rw [rm,r,step]
  choose v idem t using fun U (h : IsOpen U) => g.limit (fun i => (X i).ev (openEvent h))
    (fun i => (X i).idem _) (fun i => palX i _) (fun b i =>
      congrArg (fun d => d.ev (openEvent h)) (stepX b i))
  let A : Halo (c.pal g.Y) G := ⟨v _,idem _⟩
  let f := (c.pal g.Y).subtype
  have h : A.Realizes f X := fun k => t _ k
  have h' : A.Realizes ((c.push p).comp f) (fun i => move p (X i)) :=
    fun k => (((c.push_isometry p).continuous.tendsto _).comp (h k)).congr
      (fun _ => someHit_map ..)
  obtain ⟨E,_,rE⟩ := pe.dial
  have ind (a b : c.pal g.Y) (ha : a ≠ 0) (hb : b ≠ 0) :
      f a * c.push p (f b) ≠ 0 :=
    c.indep d a ⟨_,c.push_pal p b.property⟩ ha (fun h => hb (Subtype.ext
      ((c.push_isometry p).injective ((congrArg Subtype.val h).trans (map_zero _).symm))))
  obtain ⟨w,H,ch,m⟩ := Halo.reduction h h' E (fun i z => by rw [rE,rm,r,triangle])
    ind ck (fun i z => by rw [r]; exact bnd ..)
  exact ⟨fun z => w.read (comap f z),⟨_,w.continuous_read, fun _ => rfl⟩,H,ch,
    fun z => by rw [← rE]; exact m z⟩

end Grove
end Climate
end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
