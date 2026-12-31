module

public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Tick
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-!
The season endpoint and the coupon with a unary toll.

At large season depth `T` the coupon+toll fee has a `Tick` certificate
with endpoint aperture `k = j*yaw + w/T ≤ j`. At a path of positive
shortfall the coupon loss term `j*shortfall` dominates the endpoint
discount `k*shortfall`. We do not require attainment of contact at
the exact shortfall.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Worth Pillar Filter FieldSetup.Scope.Quake
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {q : Nat.Primes} {l : S.Scope q} {s : Spire l}

/-- Link fees stay between zero and the endpoint charge per depth. -/
theorem link_bounds (a : Worth.Mask S) (x : s.Pair) {j t : ℝ} (hj : 0 ≤ j) (ht : 0 ≤ t) :
    link s a j t x ∈ Set.Icc 0 (j*t) := by
  have := mul_nonneg hj ht
  unfold link
  split
  · exact ⟨this, le_rfl⟩
  · exact ⟨le_rfl, this⟩

theorem link_step (hs : s.Sane) (a : Worth.Mask S) (x : s.Pair)
    {j t t' : ℝ} (hj : 0 ≤ j) (ht : 0 ≤ t) (h : t ≤ t') :
    link s a j t' x ≤ link s a j t x + j*(t'-t) := by
  have := (link_bounds a x hj ht).1
  unfold link
  split
  · rename_i p
    obtain ⟨g,hg,hl⟩ := p
    rw [ite_eq_left ⟨g,hg,hl.down h hs.native⟩]
    exact le_of_eq (by ring)
  · exact add_nonneg this (mul_nonneg hj (sub_nonneg.mpr h))

variable {Ω : Worth.Mask S} {e : Eagle s Ω} {f : e.P.O.Fee}

private theorem step (h : e.Valid) (side) (n : ℕ) (a : Worth.Mask S)
    (j k w : ℝ)
    (htoll : ∀ x, 0 ≤ e.toll side f x)
    (via : ∀ x, e.holds n Ω x → e.via side f (e.site n x) = e.toll side f x)
    (hk : 0 < k) (hj : k ≤ j)
    (key : j*((yaw n : ℝ)*e.depth n) + w = k*e.depth n) :
    Tick (e.depth n) (fun t => e.toll side f + link s (Ω ⊓ a) k t)
      (e.toll side f ⊔ e.coupon n a j (addC (e.via side f) w)) := by
  classical
  let b := addC (e.via side f) w
  let S' := e.season n
  let m := Ω ⊓ a
  let T := e.depth n
  let A := e.toll side f
  have rad : 0 ≤ S'.radius := h.air.radius_pos.le
  have depth : S'.radius ≤ T :=
    le_add_of_nonneg_left (mul_nonneg (by positivity) rad)
  have amt (x : s.Pair) (hx : e.holds n m x) :
      e.coupon n a j b x = A x + k*T - j*S'.loss (e.single x.1) (e.single x.2) := by
    rw [Eagle.coupon, ite_eq_left hx]
    change _ + (e.via side f (e.site n x) + w) = _
    rw [via x (e.holds_ambient hx)]
    dsimp only [T,S',A]
    rw [← key]
    ring
  constructor
  · intro x
    change A x + link s m k T x ≤ max (A x) _
    unfold link
    split
    · rename_i hl
      obtain ⟨g,hg,l⟩ := hl
      obtain ⟨label,c⟩ := Pair.link_iff.mp l
      have hit : S'.inband 0 (e.single x.1) (e.single x.2) :=
        ⟨le_rfl,rad,by rw [sub_zero]; exact (h.air.link_iff ..).mpr c⟩
      have zero := le_antisymm hit.bounds.2 hit.bounds.1
      refine le_max_of_le_right ?_
      rw [amt x ⟨⟨g,hg,label⟩,hit.fits⟩, zero, mul_zero, sub_zero]
    · rw [add_zero]; exact le_max_left ..
  · intro x c hc
    change c < max (A x) (e.coupon n a j b x) at hc
    by_cases old : c < A x
    · exact ⟨0, ⟨le_rfl,rad.trans depth⟩, old.trans_le (le_add_of_nonneg_right
        (link_bounds _ _ hk.le le_rfl).1)⟩
    have hc := (lt_max_iff.mp hc).resolve_left old
    have hx : e.holds n m x := by
      by_contra hnx
      rw [Eagle.coupon_of_notMem hnx] at hc
      exact old (hc.trans_le (htoll x))
    rw [amt x hx] at hc
    obtain ⟨⟨g,hg,label⟩,fit⟩ := hx
    change S'.Fits (e.single x.1) (e.single x.2) at fit
    let z := (A x + k*T - c)/j
    have lt : S'.loss (e.single x.1) (e.single x.2) < z :=
      (lt_div_iff₀ (hk.trans_le hj)).mpr (by linarith)
    have ex : ∃ u, S'.inband u (e.single x.1) (e.single x.2) ∧ u < z :=
      exists_lt_of_csInf_lt ⟨_,fit.inband rad⟩ lt
    obtain ⟨u,⟨hu,uv,near⟩,lt⟩ := ex
    refine ⟨T-u, ⟨sub_nonneg.mpr (uv.trans depth), sub_le_self _ hu⟩, ?_⟩
    change c < A x + link s m k (T-u) x
    have link : x.1.Link x.2 s.w (T-u) g :=
      Pair.link_iff.mpr ⟨label, (h.air.link_iff ..).mp near⟩
    rw [Worth.link, ite_eq_left ⟨g,hg,link⟩]
    linarith [(lt_div_iff₀ (hk.trans_le hj)).mp lt,
      mul_le_mul_of_nonneg_right hj hu]
  · exact ⟨k, fun x _ _ hs st _ => by
      simp only [Pi.add_apply, add_assoc]
      exact add_le_add (le_refl _) (link_step h.air.sane _ _ hk.le hs st)⟩

theorem displacement_tick (h : e.Valid) (side) (hf : e.P.O.Valid f)
    (w : ℝ) {j : ℝ} (hj : 0 < j) :
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a,
      let k := (yaw nj.1 : ℝ) * nj.2 + w / e.depth nj.1
      0 < k ∧
      Tick (e.depth nj.1) (fun t => e.toll side f + link s (Ω ⊓ a) k t)
        (e.toll side f ⊔ e.coupon nj.1 a nj.2 (addC (e.via side f) w)) := by
  let F := (atTop : Filter ℕ) ×ˢ 𝓝 j
  have low : Tendsto (fun nj => nj.2 * ((yaw nj.1 : ℝ)*e.depth nj.1)) F atTop :=
    tendsto_snd.pos_mul_atTop hj (h.air.yaw_depth_tendsto.comp tendsto_fst)
  have high : Tendsto (fun nj => nj.2 * ((1 - (yaw nj.1 : ℝ))*e.depth nj.1)) F atTop :=
    tendsto_snd.pos_mul_atTop hj (h.air.margin_tendsto.comp tendsto_fst)
  filter_upwards [low.eventually (eventually_gt_atTop (-w)),
    high.eventually (eventually_ge_atTop w),
    tendsto_fst.eventually (h.via_eq_toll hf.mem side)] with nj hl hu he a k
  have d := h.air.depth_pos nj.1
  have key : nj.2 * ((yaw nj.1 : ℝ) * e.depth nj.1) + w = k * e.depth nj.1 := by
    simp only [k,add_mul,div_mul_cancel₀ _ d.ne']
    ring
  have hk : 0 < k := (mul_lt_mul_iff_of_pos_right d).mp (by linarith)
  exact ⟨hk,step h _ _ _ _ _ _ (h.toll_nonneg hf side) he hk (by nlinarith) key⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
