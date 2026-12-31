module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Chart
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Under

/-! # Signed orders via depth

Here we identify signed orders on any site where gates sandwich a
meromorphic depth. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TopologicalSpace Filter Topology
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X]

/-- A uniform positive depth margin near a designated set. -/
def DepthMargin (s : Set X) (f : X → ℝ) (d : X → EReal) : Prop :=
  ∃ U : Set X, IsOpen U ∧ s ⊆ U ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ x ∈ U, ((f x + ε : ℝ) : EReal) ≤ d x

section

variable [T2Space X] [LocallyCompactSpace X]

private theorem bump {s : Compacts X} {U : Set X} (o : IsOpen U) (su : ↑s ⊆ U)
    {ε : ℝ} (e : 0 < ε) :
    ∃ c, (Pattern.baseOn s).Envelope c ∧ c.carrier ⊆ U ∧ ∀ x, c x < ε := by
  let a := Pattern.baseOn s
  obtain ⟨c,env,w⟩ := a.exists_envelope_under (fun x t => x ∈ U ∧ t < ε)
    (fun _ _ _ _ h w => ⟨w.1,h.trans_lt w.2⟩)
    (fun x hx => ⟨_, half_pos e, (o.eventually_mem (su hx)).mono fun _ hu =>
      ⟨hu,half_lt_self e⟩⟩)
  refine ⟨c,env,fun x hx => (w x hx).1,fun x => ?_⟩
  by_cases hx : c x = 0
  · exact hx.trans_lt e
  · exact (w _ (c.support_subset hx)).2

private theorem narrow {a : Pattern X} {f : X → ℝ} (cf : Continuous f)
    (w : ∀ x ∈ a.carrier, a x < f x) :
    ∃ c, a.Envelope c ∧ ∀ x ∈ c.carrier, c x < f x := by
  refine a.exists_envelope_under (fun y t => t < f y) (fun _ _ _ _ h => h.trans_lt) ?_
  intro x hx
  obtain ⟨t,ht,e⟩ := exists_between (w x hx)
  exact ⟨t,ht,cf.continuousAt.eventually (lt_mem_nhds e)⟩

end

namespace Marks

open Sites Display PrimeSpectrum

variable {k : Type} [CommRing k] {D : Display k}

variable (M : Marks X D) (T : D.Test) (K : Compacts X)

local notation "R" => T.base.unop
local notation "S" => Patch.sections (M.patch K) T
local notation "ι" => algebraMap R S

/-- Control by depth on a fixed patch, with an upper estimate on the loss from
dividing by gates. -/
structure Meromorphic (δ : S → X → EReal) : Prop where
  integr (d : R) (x) : (↑(0 : ℝ) : EReal) ≤ δ (ι d) x
  ord {a : Pattern X} {d : R} (ca : Continuous a) :
    d ∈ (M.ord a).on T ↔ DepthMargin a.carrier a (δ (ι d))
  lower (d : R) {z x} {s t : ℝ} :
    (↑s : EReal) ≤ δ z x → (↑t : EReal) ≤ δ (ι d) x → ((s+t : ℝ) : EReal) ≤ δ (z * ι d) x
  upper {a c : Pattern X} (e : a.Envelope c) :
    ∃ d ∈ (M.ord a).on T, ∀ z x (s : ℝ),
      (↑s : EReal) ≤ δ (z * ι d) x → ((s - c x : ℝ) : EReal) ≤ δ z x

variable {M T K} {a b : Pattern X}
variable [LocallyCompactSpace X] [T2Space X]

namespace Law
variable (h : M.Law)
include h

theorem sandwich_margin (T : D.Test) (m : a.Margin b) (cb : Continuous b) :
    ∃ d ∈ (M.ord a).on T, ∀ x ∈ (M.ord b).on T, d ∣ x := by
  obtain ⟨c,e,p⟩ := narrow cb m
  obtain ⟨d,hd,v⟩ := h.sandwich T e
  exact ⟨d,hd,fun x hx => v x (h.anti (Pattern.Margin.le p) _ hx)⟩

theorem directed {x y} (hx : x ∈ (M.ord a).on T) (hy : y ∈ (M.ord a).on T) :
    ∃ d ∈ (M.ord a).on T, d ∣ x ∧ d ∣ y := by
  obtain ⟨u,p,f⟩ := h.envelope hx
  obtain ⟨v,q,g⟩ := h.envelope hy
  obtain ⟨c,e,w⟩ := narrow (p.cutoff.continuous.min q.cutoff.continuous)
    (fun z hz => lt_min (p.margin z hz) (q.margin z hz))
  obtain ⟨d,hd,r⟩ := h.sandwich T e
  exact ⟨d,hd,r x (h.anti (Pattern.Margin.le fun z hz => (w z hz).trans_le (min_le_left ..)) _ f),
    r y (h.anti (Pattern.Margin.le fun z hz => (w z hz).trans_le (min_le_right ..)) _ g)⟩

theorem inflate [IsSite D] {I : Submodule R S} (d : (M.patch K).HasDense T)
    {z} (hz : z ∈ I * (M.pos K a).on T) :
    ∃ y ∈ I, ∃ t ∈ (M.ord a).on T, z = y * ι t := by
  rw [pos, Eqn.frac_on_dense _ d] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    obtain ⟨w,hw,rfl⟩ := Eqn.mem_raw.mp hy
    exact ⟨x,hx,w,hw,rfl⟩
  · rintro _ _ ⟨x,hx,u,hu,rfl⟩ ⟨y,hy,v,hv,rfl⟩
    obtain ⟨t,ht,⟨a,rfl⟩,b,rfl⟩ := h.directed hu hv
    refine ⟨_,add_mem (I.smul_mem a hx) (I.smul_mem b hy),t,ht,?_⟩
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul]
    ring

end Law



omit [T2Space X] [LocallyCompactSpace X] in
theorem meromorphic_den {d} (hd : d ∈ (M.m K).on T) (r : IsRegular d) (z : S) :
    ∃ n : ℕ, ∃ y, z * ι (d ^ n) = ι y := by
  have p : basicOpen d ≤ (M.patch K).on T := basicOpen_le_affD hd
  obtain ⟨n,y,e⟩ := IsLocalization.Away.surj d (Reg.res p z)
  refine ⟨n,y,Reg.res_injective_basic r p ?_⟩
  rw [map_mul, AlgHom.commutes, AlgHom.commutes, map_pow, e]

namespace Meromorphic
variable {δ : (M.patch K).sections T → X → EReal} (r : M.Meromorphic T K δ)
  (h : M.Law) (t : M.Regular T) {z : (M.patch K).sections T}

include r

omit [T2Space X] [LocallyCompactSpace X] in
theorem ord_lower (ca : Continuous a) {d : R} (hd : d ∈ (M.ord a).on T) (x) :
    (↑(a x) : EReal) ≤ δ (ι d) x := by
  by_cases hx : a x = 0
  · exact (by rw [hx]; exact r.integr d x)
  · obtain ⟨_,_,p,_,e,q⟩ := (r.ord ca).mp hd
    exact (EReal.coe_le_coe (le_add_of_nonneg_right e.le)).trans (q x (p (a.support_subset hx)))

include h t
theorem integral (m : DepthMargin ↑K 0 (δ z)) : ∃ y, z = ι y := by
  obtain ⟨U,o,u,ε,e,w⟩ := m
  obtain ⟨c,env,p,q⟩ := bump o u (half_pos e)
  obtain ⟨d,hd,v⟩ := h.sandwich T env
  have rd := t.forall_dvd v
  obtain ⟨n,f⟩ := meromorphic_den hd rd z
  induction n with
  | zero => simpa using f
  | succ n ih =>
    obtain ⟨y,ey⟩ := f
    have hy : y ∈ (M.ord c).on T := by
      refine (r.ord env.cutoff.continuous).mpr ⟨U,o,p,_,half_pos e,fun x hx => ?_⟩
      rw [← ey]
      refine le_trans (EReal.coe_le_coe ?_) (r.lower _ (w x hx) (r.integr _ _))
      simp only [Pi.zero_apply]
      linarith [q x]
    obtain ⟨b,rfl⟩ := v _ hy
    rw [pow_succ,mul_comm d b,map_mul,map_mul,← mul_assoc] at ey
    exact ih ⟨b,(Reg.regular_algebraMap rd).right ey⟩


theorem pos_of_margin (ca : Continuous a) (ka : ↑K ⊆ a.carrier)
    (m : DepthMargin a.carrier a (δ z)) : z ∈ (M.pos K a).on T := by
  obtain ⟨y,rfl⟩ := r.integral h t (z := z) (by
    obtain ⟨U,o,p,ε,e,w⟩ := m
    exact ⟨U,o,ka.trans p,ε,e,fun x hx =>
      (EReal.coe_le_coe (add_le_add_left (a.nonneg x) ε)).trans (w x hx)⟩)
  exact Eqn.mem_frac_of_mem ((r.ord ca).mpr m)

variable [IsSite D] {f : C_c(X, ℝ)} {I : Frac (M.patch K)}

theorem of_margin (s : M.Signed K f I) (g : I.GeneratedAt T)
    (m : DepthMargin ↑K f (δ z)) : z ∈ I.on T := by
  obtain ⟨a,b,aa,bb,w,eq⟩ := s.diff
  obtain ⟨U,o,p,ε,e,l⟩ := m
  obtain ⟨c,env,u,v⟩ := bump o p (half_pos e)
  have cc := env.cutoff.continuous
  have bm : b.Margin (b+c) := by
    intro x hx
    exact lt_add_of_pos_right _ (env.margin.pos (bb.carrier.subset hx))
  obtain ⟨d,hd,dvd⟩ := h.sandwich_margin T bm (bb.continuous.add cc)
  have inpos : z * ι d ∈ (M.pos K (a+c)).on T := by
    refine r.pos_of_margin h t (aa.continuous.add cc)
      (by rw [← aa.carrier]; exact Set.subset_union_left)
      ⟨U,o,Set.union_subset (aa.carrier.symm ▸ p) u,_,half_pos e,fun x hx => ?_⟩
    refine le_trans (EReal.coe_le_coe ?_) (r.lower d (l x hx) (r.ord_lower bb.continuous hd x))
    change a x + c x + _ ≤ _
    linarith only [w x,v x]
  have dense := t.hasDense K
  rw [h.pos_add,← eq,mul_assoc,← h.pos_add,
    mul_on dense g (Eqn.frac_generatedAt _ _ _)] at inpos
  obtain ⟨y,hy,k,hk,f⟩ := h.inflate dense inpos
  obtain ⟨j,rfl⟩ := dvd k hk
  rw [map_mul,mul_comm _ (ι j),← mul_assoc] at f
  rw [(Reg.regular_algebraMap (t.forall_dvd dvd)).right f,mul_comm,← Algebra.smul_def]
  exact (I.on T).smul_mem j hy

omit h in
theorem le_depth (s : M.Signed K f I) (hz : z ∈ I.on T) (x) :
    ↑(f x) ≤ δ z x := by
  obtain ⟨a,b,aa,bb,w,eq⟩ := s.diff
  by_contra! bad
  obtain ⟨r',lo,hi⟩ := EReal.exists_between_coe_real bad
  have e : 0 < f x - r' := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hi)
  obtain ⟨c,env,p⟩ := narrow (bb.continuous.add continuous_const) (a := b)
    (fun _ _ => lt_add_of_pos_right _ e)
  obtain ⟨d,hd,v⟩ := r.upper env
  have hm : z * ι d ∈ (M.pos K a).on T := by
    rw [← eq]
    exact Frac.mul_mem_mul hz (Eqn.mem_frac_of_mem hd)
  rw [pos, Eqn.frac_on_dense _ (t.hasDense K)] at hm
  obtain ⟨y,hy,ey⟩ := Eqn.mem_raw.mp hm
  have l : ↑(a x) ≤ δ (z * ι d) x := ey ▸ (r.ord_lower aa.continuous hy x)
  refine lo.not_ge (le_trans (EReal.coe_le_coe ?_) (v z x _ l))
  by_cases hc : c x = 0
  · linarith only [w x,hc,e,b.nonneg x]
  · simp only [Pi.add_apply] at p
    linarith only [w x,p x (c.support_subset hc)]


omit h t [IsSite D] [T2Space X] [LocallyCompactSpace X] in
theorem depth_mul (w : ∀ x, ↑(f x) ≤ δ z x) {d} (hd : d ∈ (M.m K).on T) :
    DepthMargin ↑K f (δ (z * ι d)) := by
  obtain ⟨U,o,p,ε,e,v⟩ := (r.ord (Pattern.profile_baseOn K).continuous).mp hd
  refine ⟨U,o,p,ε,e,fun x hx => r.lower d (w x) ?_⟩
  have : (Pattern.baseOn K) x + ε = ε := zero_add ε
  simpa only [this] using v x hx

theorem signed (s : M.Signed K f I) (g : I.GeneratedAt T) :
    z ∈ I.on T ↔ DepthMargin ↑K f (δ z) := by
  refine ⟨fun hz => ?_,r.of_margin h t s g⟩
  have dense := t.hasDense K
  rw [← s.clip,mul_comm,mul_on dense g (Eqn.frac_generatedAt _ _ _)] at hz
  obtain ⟨y,hy,d,hd,rfl⟩ := h.inflate dense hz
  exact r.depth_mul (r.le_depth t s hy) hd

theorem bracket (s : M.Signed K f I) (g : I.GeneratedAt T) :
    (∀ d ∈ (M.m K).on T, z * ι d ∈ I.on T) ↔ ∀ x, ↑(f x) ≤ δ z x := by
  refine ⟨fun hz x => ?_,fun w _ hd => r.of_margin h t s g (r.depth_mul w hd)⟩
  by_contra! bad
  obtain ⟨r',lo,hi⟩ := EReal.exists_between_coe_real bad
  have e : 0 < f x - r' := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hi)
  obtain ⟨c,env,_,p⟩ := bump isOpen_univ (s := K) (Set.subset_univ _) e
  obtain ⟨d,hd,v⟩ := r.upper env
  refine lo.not_ge (le_trans (EReal.coe_le_coe ?_) (v z x _ (r.le_depth t s (hz d hd) x)))
  linarith only [p x]

end Meromorphic

/-- Depth test and bracket rule for one chart and support. -/
structure Tests (M : Marks X D) (T : D.Test) (K : Compacts X)
    (δ : (M.patch K).sections T → X → EReal) : Prop where
  mem {f : C_c(X, ℝ)} (hf : tsupport f ⊆ (K : Set X)) (z) :
    z ∈ (M.frac K f).on T ↔ DepthMargin ↑K f (δ z)
  bracket {f : C_c(X, ℝ)} (hf : tsupport f ⊆ (K : Set X)) (z) :
    (∀ d ∈ (M.m K).on T, z * algebraMap _ _ d ∈ (M.frac K f).on T) ↔
      ∀ x, ↑(f x) ≤ δ z x

theorem Meromorphic.tests [IsSite D] {δ : S → X → EReal}
    (r : M.Meromorphic T K δ) (h : M.Law) (c : M.Chart T) (g : M.Auto T) : M.Tests T K δ where
  mem hf _ := r.signed h c.regular ((c.fracs h).signed hf) (g ((c.fracs h).pair hf).isInvertible)
  bracket hf _ := r.bracket h c.regular ((c.fracs h).signed hf) (g ((c.fracs h).pair hf).isInvertible)

end Marks
end OAI.NumberTheory.Langlands.FundamentalCurve
