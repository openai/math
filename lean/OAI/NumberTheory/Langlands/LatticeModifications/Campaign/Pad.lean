module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Landing
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.GeoTransversalPi

/-!
# Pads for landing

A pad pays for selected labels by a Jordan set of offsets across all slots,
not necessarily a rectangle. A countable folio of pads satisfying exact budget,
local decision and coverage properties suffices for tameness.
-/

open MeasureTheory Filter Set Topology MulOpposite

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open FieldSetup MGL Sampling Plaque

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {I D : Type} [Fintype I]

section
variable {L : Landing l I D}

public structure Pad (L : Landing l I D) where
  base : I → AutoSpace S.n F
  stamp : Jordan (l.geometry.pi I).ν
  takes : (I → Offset S.n F) → D → Prop

public structure Pad.Fits (a : Pad L) (s : Set D) (tests : Finset (Set D)) : Prop where
  moves {x d} (h : a.takes x d) :
    d ∈ s ∧ d ∈ L.support ∧
    ∀ i, l.geometry.Blur (L.label d i) (l.geometry.shift (a.base i) (x i))
  exactLabel {x} (hx : x ∈ a.stamp) :
    ∃ d, a.takes x d ∧ L.label d = (l.geometry.pi I).shift a.base x
  decisions t (ht : t ∈ tests) : ∀ᵐ x ∂(l.geometry.pi I).ν,
    ∃ b : Prop, ∀ᶠ y in 𝓝 x, ∀ d, a.takes y d → (d ∈ t ↔ b)

end

variable {J : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] {P : Plaques J D}

@[expose] public def Landing.Served (L : Landing l I D) (wt : PlaqueRoot P → ℝ) :=
  ∀ (tests : Finset (Set D)), (∀ t ∈ tests, t ∈ P.large) → ∀ r : PlaqueRoot P,
  ∃ a : ℕ → Pad L, (∀ n, (a n).Fits r.S tests) ∧
    Budget (fun n => (l.geometry.pi I).ν.real (a n).stamp) (wt r) ∧
    ∀ t, L.Bounded t → ∃ q : Finset ℕ,
      ∀ d ∈ t ∩ r.S, ∃ j ∈ r.K, ∃ n ∈ q, ∃ x ∈ (a n).stamp, (a n).takes x (op j • d)

section

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsHaarMeasure]


def trim (x : H) (m : Jordan μ) : Jordan μ where
  carrier := Homeomorph.mulLeft x ⁻¹' m
  property := {
    measurableSet := m.measurableSet.preimage (Homeomorph.mulLeft x).measurable
    null := by
      rw [← Homeomorph.preimage_frontier]
      exact (measure_preimage_mul μ x _).trans m.isJordan.null
    compact := by rw [← Homeomorph.preimage_closure,Homeomorph.isCompact_preimage]
                  exact m.isJordan.compact
  }

end

variable [HaveLocale]

lemma recenter (d : AutoSpace S.n F) (m : Jordan l.geometry.ν) (x : Offset S.n F)
    (Ω : AutoSpace S.n F → Set (Offset S.n F))
    (h : ↑m ⊆ {y | x⁻¹ * y ∈ Ω (l.geometry.shift d x)}) :
    ∃ b : l.geometry.Foot, ↑b.mask ⊆ Ω b.base ∧
      b.trace = l.geometry.shift d '' m ∧ b.area = l.geometry.ν.real m := by
  let := l.action
  have ok := l.geometry_OK
  let := ok.isHaarMeasure
  refine ⟨⟨l.geometry.shift d x,trim x m⟩,fun y hy => ?_, ?_, congrArg _ (measure_preimage_mul _ x _)⟩
  · simpa using (show x⁻¹ * (x * y) ∈ Ω (l.geometry.shift d x) from h hy)
  · ext
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨x*u,hu,(ok.shift_shift ..).symm⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,show x * (x⁻¹*u) ∈ m by simpa, (ok.shift_shift ..).trans (by simp)⟩

variable {L : Landing l I D}

omit [Fintype I] in
lemma honest (b : Packet D (Poster l I)) (hs : b.sel ⊆ L.support)
    (h : ∀ d ∈ b.sel, ∃ x, b.foot.Trace x ∧ ∀ i, l.geometry.Blur (L.label d i) (x i)) :
    L.Honest b := by
  let := l.action
  have ok := l.geometry_OK
  have c (a : l.geometry.Foot) :
      ∃ K, IsCompact K ∧ ∀ x y, x ∈ a.trace → l.geometry.Blur y x → y ∈ K := by
    let := ok.compact
    refine ⟨_, (a.mask.isJordan.compact.prod
      ((isCompact_singleton (x := (1:l.J))).prod isCompact_univ)).image
        (ok.continuous_view a.base), ?_⟩
    rintro _ y ⟨x,hx,rfl⟩ b
    obtain ⟨v,hv⟩ := ok.blur_equivalence.symm b
    exact ⟨(x,1,v), ⟨subset_closure hx,rfl,trivial⟩, by simpa [Geo.view]⟩
  choose K hK g using fun i => c (b.foot i)
  refine ⟨⟨hs, _,isCompact_univ_pi hK,?_⟩,h⟩
  intro d hd
  obtain ⟨x,a,t⟩ := h d hd
  exact fun i _ => g i _ _ (a i) (t i)

lemma refinePad {a : Pad L} {s : Set D} {tests} (h : a.Fits s tests)
    {Ω} (hΩ : ∀ i d, Ω i d ∈ 𝓝 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∃ b : Fin N → Packet D (Poster l I),
      (∀ k, (b k).sel ⊆ s ∧ (b k).sel.Nonempty) ∧
      (∀ k, L.Honest (b k) ∧ (b k).foot.Thin Ω) ∧
      (∀ x ∈ a.stamp, ∀ d, a.takes x d → ∃ k, d ∈ (b k).sel) ∧
      ∀ (all : Bool) (t : Finset (Fin N)), (∀ k ∈ t, L.Pure tests (b k) → all) →
        ∑ k ∈ t, (b k).foot.area ≤ (if all then (l.geometry.pi I).ν.real a.stamp else 0) + ε := by
  let := l.action
  let := l.geometry_OK.isHaarMeasure
  let V i x := {y | x⁻¹ * y ∈ Ω i (l.geometry.shift (a.base i) x)}
  have hV i x : V i x ∈ 𝓝 x :=
    (continuous_const.mul continuous_id).continuousAt (by simpa using hΩ i (l.geometry.shift (a.base i) x))
  let box (R : I → Jordan l.geometry.ν) := univ.pi fun i => (R i : Set (Offset S.n F))
  let sel R := {d | ∃ x ∈ box R, a.takes x d}
  let good R := box R ⊆ a.stamp ∧ ∀ t ∈ tests, ∀ d ∈ sel R, ∀ d' ∈ sel R, (d ∈ t ↔ d' ∈ t)
  have loc : ∀ᵐ x ∂(l.geometry.pi I).ν, x ∈ closure (a.stamp : Set (I → Offset S.n F)) →
      ∃ U ∈ 𝓝 x, ∀ R, box R ⊆ U → good R := by
    filter_upwards [show (frontier (a.stamp : Set (I → Offset S.n F)))ᶜ ∈ ae (l.geometry.pi I).ν
      from mem_ae_iff.mpr (by rw [compl_compl]; exact a.stamp.isJordan.null),
      (eventually_all_finset _).mpr h.decisions] with x hx ht hxc
    have ha : (a.stamp : Set (I → Offset S.n F)) ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.mp (by_contra fun g => hx ⟨hxc,g⟩)
    choose! b hb using ht
    refine ⟨_, inter_mem ha ((eventually_all_finset _).mpr hb),fun R hR => ⟨hR.trans inter_subset_left,?_⟩⟩
    rintro t ts d ⟨y,hy,hd⟩ e ⟨z,hz,he⟩
    exact ((hR hy).2 _ ts d hd).trans ((hR hz).2 _ ts e he).symm
  obtain ⟨N,R,tiny,dot,cov,le⟩ := cover_rect (μ := l.geometry.ν) a.stamp V hV good loc ε hε
  choose x hx using tiny
  choose b thin tr area using fun k i => recenter _ (R k i) (x k i) (Ω i) (hx k i)
  refine ⟨N, fun k => ⟨b k,sel (R k)⟩,fun k => ⟨?_,?_⟩,fun k => ⟨honest _ ?_ ?_,thin k⟩,?_,?_⟩
  · rintro d ⟨_,_,hd⟩
    exact (h.moves hd).1
  · obtain ⟨y,hy,hyb⟩ := dot k
    obtain ⟨d,hd,_⟩ := h.exactLabel hy
    exact ⟨d,y,fun i _ => hyb i,hd⟩
  · rintro d ⟨_,_,hd⟩
    exact (h.moves hd).2.1
  · rintro d ⟨y,hy,hd⟩
    exact ⟨_, fun i => (tr k i).symm.subset ⟨_,hy i trivial,rfl⟩, (h.moves hd).2.2⟩
  · intro y hy d hd
    obtain ⟨k,hk⟩ := cov y hy
    exact ⟨k,y,fun i _ => hk i,hd⟩
  · intro all t ht
    refine le_trans (Finset.sum_le_sum fun k _ => le_of_eq
      (Finset.prod_congr rfl (fun i _ => area k i))) (le all t ?_)
    intro k hk g
    refine ht k hk ⟨fun z hz => ?_, g.2⟩
    choose y hy e using fun i => (tr k i).subset (hz i)
    have by' : y ∈ box (R k) := fun i _ => hy i
    obtain ⟨d,hd,eq⟩ := h.exactLabel (g.1 by')
    exact ⟨d,⟨y,by',hd⟩,eq.trans (funext e)⟩

public theorem Landing.Served.tame {wt : PlaqueRoot P → ℝ} (h : L.Served wt) :
    L.Tame wt := by
  intro Ω hΩ tests ht r ε hε
  obtain ⟨a,fits,budget,cov⟩ := h tests ht r
  obtain ⟨δ,hδ,dsum⟩ := (to_countable (univ : Set ℕ)).exists_pos_forall_sum_le hε
  choose N b sel ok get le using fun n => refinePad (fits n) hΩ (δ n) (hδ n)
  let M : Manifest (Packet D (Poster l I)) := ⟨(n : ℕ) × Fin (N n),fun z => b z.1 z.2⟩
  have bound (all : Bool) (s : Finset ((n : ℕ) × Fin (N n)))
      (hs : ∀ k ∈ s, L.Pure tests (M k) → all) :
      ∑ k ∈ s, (M k).foot.area ≤ (if all then wt r else 0) + ε := by
    let q := s.image Sigma.fst
    let t n := Finset.univ.filter fun k => Sigma.mk n k ∈ s
    have e : s = q.sigma t := by
      ext
      simp only [Finset.mem_sigma,t,Finset.mem_filter,Finset.mem_univ,true_and,Sigma.eta]
      exact ⟨fun h => ⟨Finset.mem_image_of_mem _ h,h⟩,And.right⟩
    rw [e, Finset.sum_sigma]
    refine (Finset.sum_le_sum fun n _ => le n all (t n) fun _ hk =>
      hs _ (Finset.mem_filter.mp hk).2).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ (dsum _ (subset_univ _))
    cases all
    · simp
    · exact budget q
  refine ⟨M,fun _ => sel ..,fun _ => ok ..,?_,fun s => bound true s (fun _ _ _ => rfl),?_⟩
  · intro t h
    obtain ⟨q,hq⟩ := cov t h
    refine ⟨q.sigma (fun _ => Finset.univ), ?_⟩
    intro d hd
    obtain ⟨j,hj,n,hn,x,hx,h⟩ := hq d hd
    obtain ⟨k,hk⟩ := get n x hx _ h
    exact ⟨j,hj,⟨n,k⟩,Finset.mem_sigma.mpr ⟨hn,Finset.mem_univ _⟩,hk⟩
  · intro s hs
    simpa using bound false s (fun k hk h => (hs k hk h).elim)

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
