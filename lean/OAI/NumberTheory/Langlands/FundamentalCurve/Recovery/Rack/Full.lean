module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack.Pack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Sail
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Climate.Edge

/-!
# The marked gauge

With a packed atlas of minimal size:
* Each denominator must be generically full, since otherwise replay on
  its kernel using a fresh proxy frame makes an atlas with a missing door.
* Thus on the vault sample space we may read all ratios unconditionally.
  Apply cocycle splitting; we get a unary gauge for each frame giving the
  ratios exactly. This yields a continuous marking homomorphism.
* It annihilates Retained elements: otherwise take small clopens of two
  frame tuples on disjoint placements. The corresponding joint events
  with vs without moving the first by our would-be retained element must
  admit a common specialization to the chart (or else by CRT one observable
  distinguishes). But at such a point some door is visible on each side of
  the pair; reading this frame transition separates the events (our gauges
  differ on the first side, not on the second).
-/

/-!
## Full denominators and gauge existence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack
open Sites CategoryTheory Shadow Ajar
open PrimeSpectrum TopologicalSpace Set
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W} {N : Type} {m : N → Model k P}
variable {D : Stage m} {E : Display k} {b : Bridge D E}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Torsor E G} {I : Type} [Fintype I]
variable {R S T : Rack Q b.X I}

variable [IsSite E] {A B : Sub D}

/-- Given h : S→S readable on A, k : S→R on B, pull the R-rack's
pins through an abstract B-map agreeing on A with an actual arrow.
Produce frames at exactly those pins by gluing in S-coordinates. -/
theorem replay [T2Space G] (h : S.Tie S A) (k : S.Tie R B) (l : A ≤ B)
    (r : B →+* D.Chart) (f : b.X ⟶ b.X)
    (e : ∀ i : A, r (Subalgebra.inclusion l i) = gl f i.val) :
    ∃ T : Rack Q b.X I, ∀ i, T.pin i = r (k.rhs.nib i) := by
  have p (i) (x) :
      comap r x ∈ door (k.lhs.nib i) ↔ x ∈ (S.pull f i).dom := by
    change r (Subalgebra.inclusion l (h.lhs.nib i)) ∉ x.asIdeal ↔ _
    rw [e]; rfl
  have sq x : comap (Subalgebra.inclusion l).toRingHom (comap r x) =
      proj A (locMap f x) := by
    ext i
    change r (Subalgebra.inclusion l i) ∈ x.asIdeal ↔ _
    rw [e]; rfl
  have build (u) : ∃ j : Jib Q b.X, j.key = r (k.rhs.nib u) := by
    refine (S.pull f).glue _ (fun i => k.run i u ∘ comap r) (fun i =>
      (k.cont i u).comp (continuous_comap r).continuousOn
        (fun _ m => ⟨(p i _).mpr m.1,m.2⟩)) ?_
    intro i j x m q s
    have q' := (p i x).mpr q
    have s' := (p j x).mpr s
    rw [pull_at,pull_at,(S i).shift _ f q s, ← h.reads i j q s,← sq,← h.run_mono l i j q' s']
    exact (h.mono l).chain k k _ _ _ q' s' m
  choose T t using build
  exact ⟨⟨T, by simp_rw [t]; rw [← map_sum,k.rhs.sum,map_one]⟩, t⟩

variable {y v w : Finset P.I}
variable {a : N} [MetricSpace (m a).R] {K : Type} [Group K] [TopologicalSpace K]
variable {c : Climate D a K}

theorem force_unit [T2Space G] (ready : c.Ready) (lean : LeanIndex Q b.X I) (d : Disjoint y v)
    (g : R.Pins (D.word y)) (h : S.Tie S (D.word v)) (t : S.Tie R (D.word (v ∪ y))) (i) :
    IsUnit (c.preview y (g.nib i)) := by
  by_contra u
  obtain ⟨k,bad⟩ := ready.kill _ _ _ d u
  obtain ⟨f,e⟩ := b.lift_fold k.fold
  obtain ⟨T,j⟩ := replay h t (D.word_mono Finset.subset_union_left) k.map f (by
    rw [gl,germ,e]; exact fun x => k.map_fold _ x.property)
  exact lean.used T i ((j i).trans (c.read_inj (by rw [k.via_map,map_zero]; exact bad)))

structure Sound (R : Rack Q b.X I) (c : Climate D a K) (y : Finset P.I) : Prop where
  silent : R.Silent y
  inside (p) : (R.move p).Tie (R.move p) (D.word (spot p y))
  cross (p q) (d : Disjoint (spot p y) (spot q y)) :
    (R.move p).Tie (R.move q) (D.word (spot p y ∪ spot q y))
  unit (p i) : IsUnit (c.preview _ ((inside p).lhs.nib i))

theorem Taut.sound [T2Space G] (h : R.Taut y) (ready : c.Ready) (lean : LeanIndex Q b.X I) :
    R.Sound c y := by
  have each (p) : (R.move p).Tie (R.move p) (D.word (spot p y)) := by
    rw [← book_fin,spot_coe]; exact h.tie.move p (mapsTo_image _ _)
  have both (p q) (d : Disjoint (spot p y) (spot q y)) :
      (R.move p).Tie (R.move q) (D.word (spot p y ∪ spot q y)) := by
    rw [← book_fin,Finset.coe_union,spot_coe,spot_coe]
    rw [← Finset.disjoint_coe,spot_coe,spot_coe] at d
    exact h.stays d
  refine ⟨h.silent,each,both,fun p i => ?_⟩
  obtain ⟨q,d⟩ := fresh_spot D (spot p y) y
  exact force_unit ready lean d _ (each q) (both q p d.symm) i

theorem sound [MetrizableSpace G] (ready : c.Ready) (close : D.CanClose)
    (b : Bridge D E) (Q : Torsor E G) :
    ∃ (I : Type) (_ : Fintype I) (R : Rack Q b.X I), ∃ y, R.Sound c y := by
  obtain ⟨I,_,lean,⟨R⟩⟩ := lean_index Q (b.prine close ready.merges)
  obtain ⟨y,S,h⟩ := R.pack ready.merges
  exact ⟨_,_,_,_,h.sound ready lean⟩

namespace Sound

abbrev pins (h : R.Sound c y) (p) := (h.inside p).lhs

theorem unit_mono (h : R.Sound c y) {p} (l : spot p y ⊆ v) (i) :
    IsUnit (c.preview _ (((h.pins p).mono (D.word_mono l)).nib i)) :=
  (h.unit p i).map (Subring.inclusion (c.pal_mono l))

theorem vault_unit (h : R.Sound c y) (p i) : IsUnit (c.view ((R.move p).pin i)) :=
  (h.unit p i).map (c.pal _).subtype

theorem mono (h : R.Sound c y) (l : y ⊆ v) : R.Sound c v where
  silent := fun _ _ e => h.silent (e.mono l)
  inside p := (h.inside p).mono (D.word_mono (spot_mono p l))
  cross p q d := (h.cross p q (d.mono (spot_mono p l) (spot_mono q l))).mono
    (D.word_mono (Finset.union_subset_union (spot_mono p l) (spot_mono q l)))
  unit p := h.unit_mono (spot_mono p l)

end Sound

open Climate Sample

abbrev murmur (R : Rack Q b.X I) (c : Climate D a K) (p) (i) (q) (j) (x) :=
  (R.move p i).ratio (R.move q j) (c.song x)

namespace Sound

variable (h : R.Sound c y)
include h

theorem mem (p i x) : c.song x ∈ (R.move p i).dom := inside_map (h.vault_unit p i) x

theorem on {p q} (s : spot p y ⊆ v) (t : spot q y ⊆ v)
    (g : (R.move p).Tie (R.move q) (D.word v)) (i j) :
    c.On v (R.murmur c p i q j) :=
  ⟨_,(g.cont i j).comp_continuous (continuous_comap (c.preview v))
    (fun x => ⟨inside_map (h.unit_mono s i) x,inside_map (h.unit_mono t j) x⟩),
    fun x => g.reads i j (h.mem p i x) (h.mem q j x)⟩

theorem triangle (p i q j r k x) :
    R.murmur c p i q j x * R.murmur c q j r k x = R.murmur c p i r k x :=
  Jib.triangle _ _ _ (h.mem _ _ _) (h.mem _ _ _) (h.mem _ _ _)

theorem shift (r p i q j x) :
    R.murmur c p i q j (c.fog r x) = R.murmur c (r*p) i (r*q) j x := by
  rw [murmur,murmur,move_mul,move_mul,← loc_song c b]
  exact (Jib.shift (R.move p i) (R.move q j) (b.row r)
    (by rw [Jib.dom_pull,mem_preimage,loc_song]; exact h.mem _ _ _)
    (by rw [Jib.dom_pull,mem_preimage,loc_song]; exact h.mem _ _ _)).symm

private def edge (h : R.Sound c y) (i : I) : c.Edge y G where
  val p q := R.murmur c p i q i
  on d := h.on Finset.subset_union_left Finset.subset_union_right (h.cross _ _ d) _ _
  congr s t := by unfold murmur; rw [h.silent (fun i => s i),h.silent (fun i => t i)]
  move _ _ _ := h.shift _ _ _ _ _
  triangle _ _ _ := h.triangle _ _ _ _ _ _

end Sound

/-- A marked frame atlas. -/
structure Gauge (R : Rack Q b.X I) (c : Climate D a K) where
  y : Finset P.I
  sound : R.Sound c y
  u : I → c.Sky → G
  on (i) : c.On y (u i)
  split (p i q j x) : R.murmur c p i q j x = u i (c.fog p x) * (u j (c.fog q x))⁻¹
  mark : K →ₜ* G
  orb (g i x) : u i (c.orb g x) = u i x * (mark g)⁻¹

variable [IsTopologicalRing (m a).R] [Debit (m a).R] [Nontrivial c.vault]
variable [MetrizableSpace G] [IsTopologicalGroup K]

theorem Sound.gauge (ready : c.Ready) (h : R.Sound c y) : Nonempty (R.Gauge c) := by
  obtain ⟨i,_⟩ := R.hit (c.song Classical.ofNonempty)
  obtain ⟨z,l,t,on,e⟩ := (Sound.edge h i).split ready
  change ∀ p q x, R.murmur c p i q i x = _ at e
  obtain ⟨φ,d⟩ := on.mark (fun p g x => by
    have r x := e p 1 x
    simp only [fog_one] at r
    rw [← r,← r,murmur,murmur,song_orb])
  let u j x := R.murmur c 1 j 1 i x * t x
  refine ⟨z,h.mono l,u,fun j => ?_, ?_,φ,fun g j x => ?_⟩
  · exact (((h.on le_rfl le_rfl (h.inside 1) j i).mono (by rwa [spot_one])).pair on).post continuous_mul
  · intro p j q k x
    dsimp only [u]
    rw [h.shift,h.shift,mul_one,mul_one,eq_mul_inv_iff_mul_eq,
      ← mul_assoc,h.triangle,← h.triangle p j p i q i,mul_assoc,e,inv_mul_cancel_right]
  · dsimp only [u]; rw [d,murmur,murmur,song_orb,mul_assoc]

theorem gauge (ready : c.Ready) (close : D.CanClose) (b : Bridge D E) (Q : Torsor E G) :
    ∃ (I : Type) (_ : Fintype I) (R : Rack Q b.X I), Nonempty (R.Gauge c) := by
  obtain ⟨I,i,R,_,h⟩ := sound ready close b Q
  exact ⟨I,i,R,h.gauge ready⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack

end
end

/-!
## Separating events and the retention test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack
open Sites CategoryTheory Shadow Ajar
open PrimeSpectrum TopologicalSpace Set
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W} {N : Type} {m : N → Model k P}
variable {D : Stage m} {E : Display k} {b : Bridge D E}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Torsor E G} {I : Type} [Fintype I]
variable {R S T : Rack Q b.X I}

variable [IsSite E]
variable {a : N} [MetricSpace (m a).R] {K : Type} [Group K] [TopologicalSpace K]
variable {c : Climate D a K}

open Climate Sample Topology
open Filter hiding comap map

section
variable {A B : Type} [CommRing A] [CommRing B]

/-- CRT for separating two generic events on a principal open. -/
theorem separate (f : A →+* B) {r s} (hr : IsIdempotentElem r) (hs : IsIdempotentElem s)
    (d : A) (h : ∀ x ∈ door d, x ∈ closure (comap f '' door r) →
      x ∉ closure (comap f '' door s)) :
    ∃ u, f u * r = 0 ∧ ∃ n : ℕ, (f d ^ n - f u) * s = 0 := by
  let J (b : B) := RingHom.ker ((into b).comp f)
  have z b : zeroLocus (J b) = closure (comap f '' door b) := by
    rw [← door_range, ← range_comp]
    exact (closure_range_comap _).symm
  have kill b (hb : IsIdempotentElem b) u (m : u ∈ J b) : f u * b = 0 := by
    obtain ⟨n,e⟩ := IsLocalization.Away.exists_of_eq b
      (show into b (f u) = into b 0 by rw [map_zero]; exact m)
    rw [mul_comm]; conv_lhs => lhs; rw [← hb.pow_succ_eq n]
    rw [pow_succ',mul_assoc,e,mul_zero,mul_zero]
  have : d ∈ (J r ⊔ J s).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical, mem_vanishingIdeal, zeroLocus_sup,z,z]
    exact fun x t => not_not.mp fun m => h x m t.1 t.2
  obtain ⟨n,m⟩ := this
  obtain ⟨u,um,v,vm,e⟩ := Submodule.mem_sup.mp m
  exact ⟨u,kill r hr _ um,n,by rw [← map_pow,← e,map_add,add_sub_cancel_left]; exact kill s hs _ vm⟩

end

theorem closure_read {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : Y → X} {s : Set Y} {x} (m : x ∈ closure (f '' s))
    {g : X → Z} (c : ContinuousAt g x) {t} (cl : IsClosed t)
    (h : ∀ y ∈ s, g (f y) ∈ t) : g x ∈ t :=
  closure_minimal (by rintro _ ⟨_,⟨_,a,rfl⟩,rfl⟩; exact h _ a) cl (mem_closure_image c m)

namespace Gauge

variable (d : R.Gauge c)

abbrev row (p) (i) (z) := d.u i (c.fog p z)

abbrev tuple (p) (z) (i) := d.row p i z

theorem tuple_on (p) : c.On (spot p d.y) (d.tuple p) := on_pi fun i => (d.on i).fog p

private theorem pair (x y : I → G) (g : G) {C D} (c : C ∈ 𝓝 (1:G)) (r : D ∈ 𝓝 g) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ u ∈ U, ∀ v ∈ V, ∀ i j,
      (x i)⁻¹ * (u i * (v j)⁻¹) * y j ∈ C ∧
      (x i)⁻¹ * (u i * g * (v j)⁻¹) * y j ∈ D := by
  suffices ∀ᶠ p in 𝓝 (x,y), ∀ i j,
      (x i)⁻¹ * (p.1 i * (p.2 j)⁻¹) * y j ∈ C ∧
      (x i)⁻¹ * (p.1 i * g * (p.2 j)⁻¹) * y j ∈ D by
    obtain ⟨U,a,V,b,s⟩ := mem_nhds_prod_iff.mp this
    exact ⟨_,a,_,b,fun u hu v hv => s (a := (u,v)) ⟨hu,hv⟩⟩
  simp only [eventually_all]
  intro i j
  apply Eventually.and
  · exact (show Continuous (fun p : (I → G) × (I → G) =>
      (x i)⁻¹ * (p.1 i * (p.2 j)⁻¹) * y j) by fun_prop).continuousAt.preimage_mem_nhds
        (by simpa [mul_assoc])
  · exact (show Continuous (fun p : (I → G) × (I → G) =>
      (x i)⁻¹ * (p.1 i * g * (p.2 j)⁻¹) * y j) by fun_prop).continuousAt.preimage_mem_nhds
        (by simpa [mul_assoc])

variable [MetrizableSpace G] [IsTopologicalRing (m a).R] [Debit (m a).R] [Nontrivial c.vault]

theorem retains (g : K) (ret : c.Retained g) : d.mark g = 1 := by
  by_contra bad
  obtain ⟨C,nc,hc,s⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_compl_singleton.mem_nhds (show (1:G) ∈ {d.mark g}ᶜ from Ne.symm bad))
  obtain ⟨D',nd,hd,t⟩ := exists_mem_nhds_isClosed_subset
    (hc.isOpen_compl.mem_nhds (show d.mark g ∈ Cᶜ from fun m => s m rfl))
  let p : D.Rows := 1
  obtain ⟨q,l⟩ := fresh_spot D (spot p d.y) d.y
  let z : c.Sky := Classical.ofNonempty
  let x := d.tuple p z
  let y := d.tuple q z
  obtain ⟨U,u,V,v,e⟩ := pair x y _ nc nd
  obtain ⟨r,pr,ir,mr,a⟩ := (d.tuple_on p).near u
  obtain ⟨s,ps,is,ms,b⟩ := (d.tuple_on q).near v
  suffices ∀ w ∈ door (1 : D.Chart), w ∈ closure (c.song '' door (r*s)) →
      w ∉ closure (c.song '' door (c.spin g r*s)) by
    obtain ⟨k,f,n,h⟩ := separate c.view (ir.mul is) ((ir.map _).mul is) 1 this
    exact ret l pr ps ir is (nz_of_basic mr) (nz_of_basic ms) k f (by simpa using h)
  intro w _ m n
  obtain ⟨i,wi⟩ := (R.move p).hit w
  obtain ⟨j,wj⟩ := (R.move q).hit w
  let f w := (x i)⁻¹ * (R.move p i).ratio (R.move q j) w * y j
  have hf : ContinuousAt f w :=
    (continuousAt_const.mul (((R.move p i).cont _).continuousAt
      (inter_mem ((openDoor _).mem_nhds wi) ((openDoor _).mem_nhds wj)))).mul continuousAt_const
  have calcF z : f (c.song z) = (x i)⁻¹ * (d.row p i z * (d.row q j z)⁻¹) * y j :=
    congrArg (fun a => (x i)⁻¹ * a * y j) (d.split p i q j z)
  rw [door_mul] at m n
  have H := closure_read m hf hc (fun z h => calcF z ▸ (e _ (a z h.1) _ (b z h.2) i j).1)
  refine t (closure_read n hf hd (fun z h => ?_)) H
  have k : d.row p i (c.orb g z) * d.mark g = d.row p i z := by
    rw [row,fog_orb,d.orb,inv_mul_cancel_right]
  rw [calcF,← k]
  exact (e _ (a _ h.1) _ (b z h.2) i j).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack.Gauge

end
end
