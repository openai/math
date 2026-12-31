module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail

/-! # Euler classes and pair probes -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {K : Type 1} [Field K]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  {u v w : List (Step n E)}



variable (p k)

abbrev venue (u : List (Step n E)) :=
  pb.snd (chain.src p k u) (input ..)
abbrev carpet (u : List (Step n E)) : Op (venue p k u) :=
  (chain.orient ..).base (pb.isPullback ..)

def mark (a : Idxs u) := Op.pdLift (carpet p k u) (Op.point (site p k a) rfl)

variable [ChainOrientationLaws p k n E]

omit [Orientation k] in
lemma carpet_strong (u : List (Step n E)) :
    (carpet p k u).Strong (-(wordDim u : ℤ)) :=
  (chain.orient_strong ..).base _

omit [Orientation k] in
lemma venue_proper (u : List (Step n E)) : BProper (venue p k u) :=
  (chain.src_proper ..).base (pb.isPullback ..)

omit [Orientation k] in
lemma mark_degree (a : Idxs u) : (mark p k a).HasDegree (wordDim u) := by
  simpa using! (carpet_strong p k u).divide_degree (.id _) (Category.id_comp _)
    (Op.point_degree (site p k a) rfl)

variable {p k} [ProperCancel (Space k)]
namespace Rail
variable (H : Rail p k n E K)

include H in
lemma off {a b : Idxs u} (hne : b ≠ a) :
    Op.stalk (carpet p k u) (site p k a) (Op.point (site p k b) rfl) = 0 := by
  obtain ⟨_,f,g,r⟩ := obtain_pb (site p k b) (site p k a)
  apply (carpet_strong ..).stalk_point_zero rfl r
  have e : f = g := congrArg (· ≫ venue p k u) r.w
  subst f
  have hr := (venue_proper p k u).rep.sec (s := site p k b) rfl
  exact H.apart hne g (hr.rep.base r) r.w

lemma stalk_self (a : Idxs u) :
    H.φ (Op.stalk (carpet p k u) (site p k a) (Op.point (site p k a) rfl)) = H.price a := by
  apply mul_left_cancel₀ (inv_ne_zero (H.price_ne a))
  rw [inv_mul_cancel₀ (H.price_ne a)]
  exact ((H.fundamental u).expansion (s := site p k) (e := fun _ => rfl)
    (pb.isPullback ..) (fun _ => rfl)).inverse_euler (carpet_strong ..) a (fun _ => H.off)

lemma mark_site (a b : Idxs u) :
    H.φ (A.pull (site p k a) (mark p k b)) = if b = a then H.price b else 0 := by
  change H.φ (Op.stalk (carpet p k u) (site p k a) (Op.point (site p k b) rfl)) = _
  split
  · subst a; exact H.stalk_self b
  · rw [H.off (by assumption),map_zero]

include H in
lemma euler (a : Idxs u) :
    Op.stalk (carpet p k u) (site p k a) (Op.point (site p k a) rfl) =
      total (fun e i => chern (weightLine p k e i) 1) a := by
  apply H.inj
  rw [H.stalk_self, price,eu,map_total,map_total]
  simp [Function.comp_def,H.chern_image]

end Rail

variable (p k)

abbrev foyer (u v : List (Step n E)) :=
  pb.fst (pair.fst p k u v ≫ chain.src ..) (input ..)

def west (u v : List (Step n E)) :=
  pb.lift (foyer p k u v ≫ pair.fst ..) (theater p k u v)
    (f := chain.src ..) (g := input ..) ((Category.assoc ..).trans (pb.condition ..))

def east (u v : List (Step n E)) :=
  pb.lift (foyer p k u v ≫ pair.snd ..) (theater p k u v)
    (f := chain.src ..) (g := input ..)
    (by rw [Category.assoc, ← pair.condition_src]; exact pb.condition ..)

def fee (a : Idxs u) (b : Idxs v) :=
  A.pull (west p k u v) (mark p k a) * A.pull (east p k u v) (mark p k b)

def probe (a : Idxs u) (b : Idxs v) :
    Op (theater p k u v) →ₗ[ℚ] A (torus p k n E) :=
  (Op.postₗ _ (Category.comp_id _)).comp
    ((Op.thenAsₗ (Category.id_comp _)).flip (fee p k a b))

omit [ProperCancel (Space k)] [Orientation k] in
lemma probe_degree (a : Idxs u) (b : Idxs v) {x} {i} (h : Op.HasDegree x i) :
    (probe p k a b x).HasDegree (i + (wordDim u + (wordDim v : ℤ))) := by
  refine (h.thenAs (show (fee p k a b).HasDegree _ from ?_) _).post _
  exact ((mark_degree ..).pull _).mul ((mark_degree ..).pull _)

variable [PairProper p k n E]

omit [ProperCancel (Space k)] [Orientation k] in
lemma theater_proper (u v : List (Step n E)) : BProper (theater p k u v) :=
  ((pair.fst_proper ..).comp (chain.src_proper ..)).base (pb.isPullback ..)

omit [ProperCancel (Space k)] [Orientation k] in
lemma probe_scale (a : Idxs u) (b : Idxs v) (r x) :
    probe p k a b (Op.scale r x) = r * probe p k a b x := by
  have pf := theater_proper p k u v
  simp only [probe,LinearMap.comp_apply,LinearMap.flip_apply, Op.thenAsₗ_apply,Op.postₗ_apply]
  rw [← Op.scale_coh,Op.scale_post pf (.id _),Op.scale_thenAs (.id _) pf.rep]

variable {p k}
namespace Rail
variable (H : Rail p k n E K)

lemma probe_sum {α : Op (theater p k u v)}
    {I : Type} [Fintype I] {s : I → _} {e : ∀ i, s i ≫ theater p k u v = 𝟙 _} {c : I → K}
    (ha : Op.Expansion H.φ α s e c) {x : I → Idxs u} {y : I → Idxs v}
    (hx : ∀ i, s i ≫ foyer .. ≫ pair.fst .. = fixedChain p k (x i))
    (hy : ∀ i, s i ≫ foyer .. ≫ pair.snd .. = fixedChain p k (y i))
    (a : Idxs u) (b : Idxs v) :
    H.φ (probe p k a b α) = (∑ i, if x i = a ∧ y i = b then c i else 0) *
      (H.price a * H.price b) := by
  have pf := theater_proper p k u v
  refine ((ha.cap pf.rep (fee p k a b)).integral pf).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have ew : s i ≫ west .. = site p k (x i) := pb.hom_ext (hx i) (e i)
  have ee : s i ≫ east .. = site p k (y i) := pb.hom_ext (hy i) (e i)
  rw [fee,map_mul,map_mul, ← A.pull_comp, ← A.pull_comp,ew,ee,H.mark_site,H.mark_site]
  simp only [eq_comm (a := a), eq_comm (a := b)]
  split <;> split <;> simp [*]


lemma probe_duo (i j : Matches u v) :
    H.φ (probe p k i.val.1 i.val.2 (fixedPair p k j)) =
      if j.val = i.val then H.price i.val.1 * H.price i.val.2 else 0 := by
  have h := H.probe_sum
    (Op.Expansion.single H.φ (I := Unit) (duo p k j)
      (show duo p k j ≫ theater .. = 𝟙 _ from rfl))
    (x := fun _ => j.val.1) (y := fun _ => j.val.2) (fun _ => rfl) (fun _ => rfl)
    i.val.1 i.val.2
  simpa [Prod.ext_iff, fixedPair] using h

include H in
lemma gallery (u v : List (Step n E)) :
    Op.Gallery (fixedPair p k) (fun i : Matches u v => probe p k i.val.1 i.val.2) where
  count := (H.count ..).count
  fin _ := (Op.point_degree ..).fin
  map_fin i _ := Op.span_map (fun _ _ h => (probe_degree _ _ _ _ h).fin)
  scale _ _ _ := probe_scale ..
  off i j h := H.inj (by rw [H.probe_duo,ite_eq_right (fun e => h (Subtype.ext e.symm)), map_zero])
  diag i := (map_ne_zero_iff _ H.inj).mp (by
    rw [H.probe_duo,ite_eq_left rfl]
    exact mul_ne_zero (H.price_ne _) (H.price_ne _))

/- Freeness over torus coefficient ring. -/
include H in
lemma theater_basis :
    ∀ u v : List (Step n E), ∃ g : Matches u v → Op (theater p k u v),
      (∀ i, ∃ j, (g i).HasDegree j) ∧
      Set.BijOn (fun c : Matches u v → Coord n E ℚ => ∑ i, Op.scale (charMap p k n E (c i)) (g i))
        Set.univ {x | x ∈ Op.finiteSpan _} := by
  intro u v
  obtain ⟨g,d,hg,-,gen⟩ := H.count u v
  let L := LinearMap.pi fun i =>
    (charMap p k n E).toLinearMap.comp (LinearMap.proj (φ := fun _ : Matches u v => Coord n E ℚ) i)
  have h : Op.finiteSpan _ ≤ LinearMap.range ((Op.sumScale g).comp L) := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,hx⟩
    obtain ⟨c,hc,rfl⟩ := gen x j hx
    choose f _ e using fun i => H.ring.2.2 (hc i).fin
    exact ⟨f,by rw [LinearMap.comp_apply,Op.sumScale_apply,show L f = c by exact funext e]⟩
  refine ⟨g,fun i => ⟨_,hg i⟩,fun _ _ => (Op.finiteSpan _).sum_mem
    (fun i _ => Op.scale_fin (H.ring.1 trivial) (hg i).fin),?_,?_⟩
  · intro c _ z _ e
    have eh : Op.sumScale g (L c - L z) = 0 := by
      rw [map_sub,Op.sumScale_apply,Op.sumScale_apply]
      exact sub_eq_zero.mpr e
    have hi : Op.finiteSpan _ ≤ LinearMap.range (Op.sumScale g) := by
      intro _ hx; obtain ⟨_,rfl⟩ := h hx; exact ⟨_,rfl⟩
    have t : L c = L z :=
      sub_eq_zero.mp ((H.gallery u v).null H.inj hi _ (fun i => by rw [eh,map_zero]))
    exact funext fun i => H.ring.2.1 trivial trivial (congrFun t i)
  · intro x hx
    obtain ⟨c,rfl⟩ := h hx
    exact ⟨c,trivial,(Op.sumScale_apply g (L c)).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail
