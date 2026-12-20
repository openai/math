/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange
public import OAI.NumberTheory.RankCircuits.Lens.StencilProduct
public import OAI.NumberTheory.RankCircuits.Lens.LensCross

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

open Tally

instance {G : Scale} {n : HitSide} {L H : Slot} {S : HFinset hPrimes} [G.Light S]
    {l r : ℝˢ} : G.Light (n.inside L H S l r) :=
  Scale.light_of_subset (t := S) fun _ h => (HitSide.mem_inside.mp h).1

theorem HitSide.Stencil.dim_bound {n : HitSide} {L H : Slot} {S T : HFinset hPrimes}
    [HMeasure.SlimSupport (HMeasure.count S)] (st : n.Stencil L H S) (sub : T ⊆ S) :
    hsumOn T (n.dim L H) ≼ hitVolume L H := by
  have pos := n.dim_pos L H
  have : 0 ≤ hsumOn T (n.dim L H) ∧ hsumOn T (n.dim L H) ≤ hsumOn S (n.dim L H) := by
    have rep : IsInternal (n.dim L H) := by
      obtain ⟨d,h⟩ : ∃ d : hPrimes ⟶ᵢ ℝˢ, ∀ p, n.dim L H p = d p := by
        cases n <;> standardize <;> exact ⟨_,fun _ => rfl⟩
      exact ⟨d,funext h⟩
    obtain ⟨d,hd⟩ := rep
    rw [hd]; rw [hd] at pos
    standardize with pos sub
    simp only [FMeasure.eval_count]
    exact ⟨Finset.sum_nonneg fun p _ => (pos p).le,
      Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ => (pos p).le⟩
  trop [st.dim_total,st.small]

namespace Station.LensCross
variable {z : Station} {n : HitSide} {L H : Slot} {S : HFinset hPrimes}
variable (lc : z.LensCross n L H S)
include lc

theorem vol_regular : z.d.Mod (hitVolume L H) ∧ z.d.Mod (hitVolume L H)⁻¹ := by
  trop [lc.goodSlots]

theorem err_regular : z.d.Mod (n.error L H) ∧ z.d.Mod (n.error L H)⁻¹ := by
  trop [lc.small,lc.reads]


/-- Sum a relative lens error against any legal hyperreal target. -/
theorem sum_error [z.G.Light S] {T : HFinset hPrimes} [z.G.Light T] (sub : T ⊆ S)
    (f : HPrime → z.G.R) (t : HPrime → ℝˢ)
    (h : ∀ p : HPrime, p ∈ T → (f p).val - t p ≼ n.dim L H p * n.error L H)
    (lf : Legal f := by legal) (lt : Legal t := by legal) :
    (Scale.sumOn T f).val - hsumOn T t ≼ hitVolume L H * n.error L H := by
  obtain ⟨g,hg⟩ := lf.approxRes_on (HMeasure.count T)
  have a : hsumOn T g =ₐ[z.G.v] (Scale.sumOn T f).val :=
    reval_approx_on (f:=f) (g:=g) (HMeasure.count T) (by legal) hg
  have e := lc.err_regular
  have b : hsumOn T g - hsumOn T t ≼₊ hsumOn T (n.dim L H) * n.error L H := by
    focus_sum +ae
    intro p hp
    trop only [e,h p hp,hg p (by simpa),lc.dim_mod (sub hp),n.dim_pos L H p]
  trop [lc.vol_regular,lc.toStencil.dim_bound sub]

end Station.LensCross

/-- Monotone residue functions lift to monotone functions. -/
theorem monotone_lift {G : Scale} {f : ℝˢ → G.R}
    (mono : Monotone f) (h : ℝˢ ⟶ᵢ ℝˢ) (a : ∀ x, h x =ₐ[G.v] (f x).val) :
    ∃ g : ℝˢ → ℝˢ, IsInternal g ∧ Monotone g ∧ ∀ x, g x =ₐ[G.v] (f x).val := by
  have bd : ∀ x y, y ≤ x → h y ≤ h x + 1 := by
    intro x y e
    rtrop [a x,a y,mono e]
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  obtain ⟨g,m,e⟩ : ∃ g : ℝˢ ⟶ᵢ ℝˢ,
      (∀ x y, x ≤ y → g x ≤ g y) ∧
      ∀ x, h x ≤ g x ∧ ∃ y ≤ x, g x - ε < h y := by
    standardize with bd p
    have b (x) : BddAbove (h '' Set.Iic x) := by
      use h x + 1
      rintro _ ⟨y,hy,rfl⟩
      exact bd x y hy
    refine ⟨fun x => sSup (h '' Set.Iic x), fun x y e =>
      csSup_le_csSup (b y) (Set.nonempty_Iic.image h)
        (Set.image_mono (Set.Iic_subset_Iic.mpr e)), ?_⟩
    intro x
    refine ⟨le_csSup (b x) ⟨x,Set.mem_Iic.mpr le_rfl,rfl⟩,?_⟩
    obtain ⟨_,⟨y,hy,rfl⟩,u⟩ := exists_lt_of_lt_csSup (s:=h '' Set.Iic x)
      (Set.nonempty_Iic.image h) (sub_lt_self _ p)
    exact ⟨y,hy,u⟩
  refine ⟨g, isInternal_arr _, fun x y => m x y, ?_⟩
  intro x
  obtain ⟨u,y,b,v⟩ := e x
  rtrop [a x,a y,mono b]

/-- Agrees with a stencil primitive to tiny error. -/
def Slot.AsMass (s : Slot) (G : Scale) (F : ℝˢ → ℝˢ) (V E : ℝˢ) :=
  ∃ g, s.StencilMass g V E ∧ ∀ x, g x =ₐ[G.v] F x

theorem Slot.StencilMass.asMass {s : Slot} {F V E} (m : s.StencilMass F V E)
    (G : Scale) : s.AsMass G F V E := ⟨F,m,fun _ => by trop⟩

theorem Slot.AsMass.of_monotone {s : Slot} {G : Scale} {f : ℝˢ → G.R} {V E : ℝˢ}
    (v : 0 < V) (mv : G.Mod V⁻¹) (e : 0 < E) (me : G.Mod E⁻¹)
    (good : s.Good G) (vm : G.Mod V) (clip : ∀ x, f (s.clip x) = f x)
    (mono : Monotone f)
    (density : ∀ x y, s.Cell x y →
      (f y).val - (f x).val ≼ V * (s.muOn x y / s.mu))
    (lf : Legal f := by legal) :
    s.AsMass G (fun x => (f x).val) V E := by

  have choose : ∀ x : ℝˢ, ∃ i : MeshIndex,
      |(s.a + meshWeight i * (s.b - s.a)) - s.clip x| ≤ horizonH⁻¹ * (s.b - s.a) := by
    intro x
    let y := (s.clip x - s.a)/(s.b-s.a)
    have : y * (s.b-s.a) = s.clip x - s.a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr s.lt.ne')
    obtain ⟨i,h⟩ := approx_meshWeight (x:=y)
      (by unfold y; trop) (by unfold y; rw [div_le_one (sub_pos.mpr s.lt)]; trop)
    refine ⟨i,?_⟩
    rw [show s.a + meshWeight i * (s.b-s.a) - s.clip x = (meshWeight i - y) * (s.b-s.a) from by rw [sub_mul,this]; ring,
      abs_mul,abs_of_pos (sub_pos.mpr s.lt)]
    exact mul_le_mul_of_nonneg_right h (sub_pos.mpr s.lt).le
  obtain ⟨snap,hs⟩ : ∃ snap : ℝˢ ⟶ᵢ MeshIndex, ∀ x,
      |(s.a + meshWeight (snap x) * (s.b - s.a)) - s.clip x| ≤ horizonH⁻¹ * (s.b - s.a) := by
    unfold meshWeight at *
    standardize with choose
    exact Classical.axiomOfChoice choose
  obtain ⟨u,a⟩ := Legal.approxRes (f := fun i =>
    f (s.a + meshWeight i * (s.b-s.a))) (by unfold meshWeight; legal)
  obtain ⟨h,hh⟩ : ∃ h : ℝˢ ⟶ᵢ ℝˢ, ∀ x, h x = u (snap x) := by
    standardize; exact ⟨_,fun _ => rfl⟩

  have tiny (x y) (c : s.Cell x y) (d : x =ₐ[G.v] y) :
      (f x).val =ₐ[G.v] (f y).val := by
    trop [density x y c, c.mu_le,s.muOn_nonneg c.2.1]
  have close (x) : h x =ₐ[G.v] (f x).val := by
    rw [hh, ← clip x]
    let y := s.a + meshWeight (snap x) * (s.b-s.a)
    have b : s.a ≤ y ∧ y ≤ s.b := by
      unfold y
      have h := meshWeight_bounds (snap x)
      have d := sub_pos.mpr s.lt
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg h.1 d.le)
      · rw [← le_sub_iff_add_le']
        exact mul_le_of_le_one_left d.le h.2
    have d : s.clip x =ₐ[G.v] y := by unfold y; trop [hs x,G.below]
    have e := a (snap x)
    apply e.trans
    rcases le_total (s.clip x) y with l|l
    · exact (tiny (s.clip x) y ⟨by trop,l,b.2⟩ d).symm
    · exact tiny y (s.clip x) ⟨b.1,l,by trop⟩ d.symm
  obtain ⟨g,l,m,a⟩ := monotone_lift mono h close
  refine ⟨g,⟨l,l.legal,fun x y c => m c.2.1, ?_⟩,a⟩
  intro x y c
  trop [a x, a y, density x y c,s.muOn_nonneg c.2.1]

namespace Station.LensCross
variable {z : Station} {n : HitSide} {L H : Slot} {S : HFinset hPrimes}
variable (lc : z.LensCross n L H S)
include lc


omit lc in
private theorem term_near {s t : Slot} {p : HPrime} (hs : s.Good z.d) (ht : t.Good z.d)
    (hd : z.d.Mod (hitDim s t p))
    {f f' g g' : ℝˢ → ℝˢ}
    (m : z.d.Mod (f s.b - f s.a)) (k : z.d.Mod (g t.b - g t.a))
    (a : ∀ x, f x =ₐ[z.G.v] f' x)
    (b : ∀ x, g x =ₐ[z.G.v] g' x) :
    hitTerm s t p f g =ₐ[z.G.v] hitTerm s t p f' g' := by
  have r : (f s.b - f s.a)*(g t.b - g t.a) =ₐ[z.G.v]
      (f' s.b - f' s.a)*(g' t.b - g' t.a) :=
    AlmostEq.mul (by trop only [a s.a,a s.b]) (by trop only [b t.a,b t.b])
      (by trop) (by trop)
  have id (u v : ℝˢ → ℝˢ) :
      hitTerm s t p u v =
      (hitDim s t p / s.nu / t.mu) * ((u s.b - u s.a)*(v t.b - v t.a)) := by
    rw [hitTerm]
    ring
  rw [id,id]
  exact AlmostEq.mul (by trop) r (by trop) (by trop)


/-- Sum residue quantities approximating the stencil terms. -/
theorem sum_inside [z.G.Light S] {F G : ℝˢ → ℝˢ}
    (m : L.AsMass z.G F L.nu (n.error L H)) (k : H.AsMass z.G G H.mu (n.error L H))
    (f : HPrime → z.G.R)
    (h : ∀ p : HPrime, p ∈ S →
      (f p).val - n.term L H F G p ≼ n.dim L H p * n.error L H)
    {l r} (c : (n.wide L H).Cell l r)
    (lf : Legal f := by legal) :
    (Scale.sumOn (n.inside L H S l r) f).val -
      (F (n.pick L.b r) - F (n.pick L.a l)) *
      (G (n.pick r H.b) - G (n.pick l H.a))
    ≼ hitVolume L H * n.error L H := by
  obtain ⟨F',m',a⟩ := m
  obtain ⟨G',k',b⟩ := k
  obtain ⟨Lgood,Hgood⟩ := lc.goodSlots
  have mF {x y} (t : L.Cell x y) : z.d.Mod (F' y - F' x) := by
    trop only [Lgood,m'.bound lc.small t]
  have mG {x y} (t : H.Cell x y) : z.d.Mod (G' y - G' x) := by
    trop only [Hgood,k'.bound lc.small t]

  have lF : Legal F' := m'.legalF
  have lG : Legal G' := k'.legalF
  have sub : n.inside L H S l r ⊆ S := fun _ hp => (HitSide.mem_inside.mp hp).1
  have start := lc.sum_error sub f (n.term L H F' G') (by
    intro p ps
    have hp := sub ps
    obtain ⟨hs,ht⟩ := (lc.pairing hp).good le_rfl (lc.reads.hit (lc.hit hp))
    have near : n.term L H F' G' p =ₐ[z.G.v] n.term L H F G p :=
      term_near hs ht (lc.dim_mod hp).1
        (mF (n.low_sub ..).cell) (mG (n.high_sub ..).cell) a b
    trop only [near,h p hp,n.dim_pos L H p,lc.dim_mod hp,lc.err_regular])
  have raw := lc.toStencil.product m' k' c
  rw [← hitVolume] at raw
  have close :
      (F' (n.pick L.b r) - F' (n.pick L.a l)) *
      (G' (n.pick r H.b) - G' (n.pick l H.a))
      =ₐ[z.G.v]
      (F (n.pick L.b r) - F (n.pick L.a l)) *
      (G (n.pick r H.b) - G (n.pick l H.a)) :=
    AlmostEq.mul
      (by trop only [a (n.pick L.b r),a (n.pick L.a l)])
      (by trop only [b (n.pick r H.b),b (n.pick l H.a)])
      (by trop only [mF (n.low_cell _ _ c)])
      (by trop only [mG (n.high_cell _ _ c)])
  trop only [start,raw,close,lc.vol_regular,lc.err_regular]

omit lc in
private theorem sum_rewrite {G : Scale} {I : NSA.Obj} (A B : HFinset I)
    [G.Light A] [G.Light B] (e : A = B) (f : I → G.R) :
    Scale.sumOn A f = Scale.sumOn B f := by cases e; rfl

theorem sum_total [z.G.Light S] {F G : ℝˢ → ℝˢ}
    (m : L.AsMass z.G F L.nu (n.error L H)) (k : H.AsMass z.G G H.mu (n.error L H))
    (f : HPrime → z.G.R)
    (h : ∀ p : HPrime, p ∈ S →
      (f p).val - n.term L H F G p ≼ n.dim L H p * n.error L H)
    (lf : Legal f := by legal) :
    (Scale.sumOn S f).val - (F L.b - F L.a) * (G H.b - G H.a)
    ≼ hitVolume L H * n.error L H := by
  have e := lc.sum_inside m k f h (Slot.full _) lf
  rw [sum_rewrite _ _ (n.inside_full L H S)] at e
  cases n <;> exact e

end Station.LensCross
end OAI.NumberTheory.RankCircuits.Square
