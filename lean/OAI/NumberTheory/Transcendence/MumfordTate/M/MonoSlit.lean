module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPuncture

/-!
# Extending fiber classes if absolute meridian action is trivial

Around a puncture (nodal value), use two slit regions. One
contains the upper semicircle, one the lower semicircle. Each
is starconvex about the corresponding pole, so restriction to
the fiber at the pole is bijective. (Actually restriction is
bijective at every point there, but we don't need that.)

Any class at the basepoint of the meridian can be lifted to the
path probe. Thus it extends over each slit region matching the
lift at every point along the corresponding arc. The slit regions
overlap in left and right regions; these extensions agree on both,
by testing on fibers. For the right region, we use that the lift
has the same class at the two ends, by hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Set Function Filter Topology Betti Pencil Milnor Plane
open scoped unitInterval

namespace Slit

def top : C(I,I) :=
  ⟨fun t => ⟨t.1 / 2, by constructor <;> linarith [t.2.1,t.2.2]⟩, by fun_prop⟩

def bot : C(I,I) :=
  ⟨fun t => ⟨(1+t.1) / 2, by constructor <;> linarith [t.2.1,t.2.2]⟩, by fun_prop⟩

def mid : I := ⟨1/2, by constructor <;> norm_num⟩

lemma zero_top : 0 ∈ range top := ⟨0, by ext; norm_num [top]⟩

lemma one_bot : 1 ∈ range bot := ⟨1, by ext; norm_num [bot]⟩

lemma mid_top : mid ∈ range top := ⟨1,rfl⟩

lemma mid_bot : mid ∈ range bot := ⟨0, by ext; simp [mid,bot]⟩

lemma phase_mid : phase mid = Complex.I := by
  simp only [phase, mid, ContinuousMap.coe_mk]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  push_cast
  ring_nf

lemma phase_im (t : I) : 0 ≤ (phase t).im := by
  simp only [phase,ContinuousMap.coe_mk,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_pos.le)
    (mul_le_of_le_one_left Real.pi_pos.le t.2.2)

lemma spin_mid (ε : ℝ) : spin ε mid = -ε := by simp [spin,phase_mid]

lemma spin_top (ε : ℝ) (t : I) : spin ε (top t) = phase t * ε := by
  simp only [spin, top, phase, ContinuousMap.coe_mk,sq,← Complex.exp_add]
  push_cast
  ring_nf

lemma spin_bot (ε : ℝ) (t : I) : spin ε (bot t) = -(phase t * ε) := by
  rw [← neg_mul,← neg_one_mul (phase t), ← Complex.exp_pi_mul_I]
  simp only [spin, bot, phase, ContinuousMap.coe_mk,sq,← Complex.exp_add]
  push_cast
  ring_nf

variable (z : ℂ) (D : Set ℂ)

/-- A slit region in D. H is the upper or lower halfplane. -/
def wedge (H : Set ℂ) : Set ℂ :=
  D ∩ ({w | w.re ≠ z.re} ∪ H)

lemma open_wedge {H : Set ℂ} (r : Region D) (o : IsOpen H) :
    IsOpen (wedge z D H) :=
  r.isOpen.inter ((isOpen_ne_fun Complex.continuous_re continuous_const).union o)

lemma collapses {H : Set ℂ} (r : Region D) (c : Convex ℝ H)
    (b : wedge z D H) (hb : b.1.re = z.re) : Support.ExhaustiblyCollapses b := by
  have h : b.1 ∈ H := b.2.2.resolve_left (fun ne => ne hb)
  have mem (p : I × wedge z D H) :
      b.1 + p.1.1 • (p.2.1 - b.1) ∈ wedge z D H := by
    refine ⟨r.convex.add_smul_sub_mem b.2.1 p.2.2.1 p.1.2, ?_⟩
    rcases p.2.2.2 with ne | k
    · by_cases e : p.1.1 = 0
      · simpa [e] using b.2.2
      · left
        change p.2.1.re ≠ _ at ne
        simpa [hb,e] using sub_ne_zero.mpr ne
    · exact Or.inr (c.add_smul_sub_mem h k p.1.2)
  exact .of_smul b (fun p => ⟨_,mem p⟩) (by fun_prop)
    (by simp) (by simp) (by intros; ext; simp [mul_smul])

abbrev upper (z : ℂ) : Set ℂ := {w | z.im < w.im}
abbrev lower (z : ℂ) : Set ℂ := {w | w.im < z.im}

lemma reg_upper : Region (upper z) :=
  ⟨convex_halfSpace_gt Complex.imCLM.isLinear _,isOpen_lt continuous_const Complex.continuous_im⟩

lemma reg_lower : Region (lower z) :=
  ⟨convex_halfSpace_lt Complex.imCLM.isLinear _,isOpen_lt Complex.continuous_im continuous_const⟩

abbrev north := wedge z D (upper z)
abbrev south := wedge z D (lower z)

lemma north_sub : north z D ⊆ D \ {z} :=
  fun w h => ⟨h.1,by rintro rfl; exact h.2.elim (fun k => k rfl) (lt_irrefl w.im)⟩

lemma south_sub : south z D ⊆ D \ {z} :=
  fun w h => ⟨h.1,by rintro rfl; exact h.2.elim (fun k => k rfl) (lt_irrefl w.im)⟩

variable {z D} {w : ℂ}

lemma north_mem (h : w ∈ D \ {z}) (s : z.im ≤ w.im) : w ∈ north z D :=
  ⟨h.1, (ne_or_eq w.re z.re).imp_right (fun e =>
    s.lt_of_ne (fun f => h.2 (Complex.ext e f.symm)))⟩

lemma south_mem (h : w ∈ D \ {z}) (s : w.im ≤ z.im) : w ∈ south z D :=
  ⟨h.1, (ne_or_eq w.re z.re).imp_right (fun e =>
    s.lt_of_ne (fun f => h.2 (Complex.ext e f)))⟩

lemma cover : D \ {z} ⊆ north z D ∪ south z D :=
  fun w h => (le_total z.im w.im).imp (north_mem h) (south_mem h)

variable (z D)

abbrev both := north z D ∩ south z D

abbrev east := D ∩ {w | z.re < w.re}
abbrev west := D ∩ {w | w.re < z.re}

lemma reg_east (r : Region D) : Region (east z D) :=
  r.inter ⟨convex_halfSpace_gt Complex.reCLM.isLinear _,
    isOpen_lt continuous_const Complex.continuous_re⟩

lemma reg_west (r : Region D) : Region (west z D) :=
  r.inter ⟨convex_halfSpace_lt Complex.reCLM.isLinear _,
    isOpen_lt Complex.continuous_re continuous_const⟩

lemma east_sub : east z D ⊆ both z D := by
  rintro w ⟨h,s : z.re < w.re⟩
  exact ⟨⟨h,Or.inl s.ne'⟩,h,Or.inl s.ne'⟩

lemma west_sub : west z D ⊆ both z D := by
  rintro w ⟨h,s : w.re < z.re⟩
  exact ⟨⟨h,Or.inl s.ne⟩,h,Or.inl s.ne⟩

lemma both_dis : Disjoint (east z D) (west z D) :=
  disjoint_left.mpr (fun w h k => (show z.re < w.re from h.2).asymm k.2)

lemma both_cover : both z D ⊆ east z D ∪ west z D := by
  intro w h
  rcases lt_trichotomy z.re w.re with l|e|l
  · exact Or.inl ⟨h.1.1,l⟩
  · have k : z.im < w.im := h.1.2.resolve_left (fun n => n e.symm)
    exact (k.asymm (h.2.2.resolve_left (fun n => n e.symm))).elim
  · exact Or.inr ⟨h.1.1,l⟩

end Slit

namespace VanPacket.SharpPencil

open Slit

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {d : ℕ} {N : Set (F.PB s)}
    (p : F.SharpPencil s d N)
    {z : ℂ} {D : Set ℂ}
    (r : Region D) (dis : Disjoint (D \ {z}) p.holes)
    {ε : ℝ} (m : Meridian F.good (line s z) ε)
    (hm : ∀ i, F.Over s (D \ {z}) (m.circle i))
    {n : ℤ}

include r dis hm

lemma slit_surjective (ha : F.Over s (D \ {z}) m.base)
    (triv : ∀ x, pullH ℚ (F.route m.circle) n x = x) :
    Surjective (ha.eval n) := by
  -- Prepare arc surjectivity at the poles.
  have hn (i) : F.Over s (north z D) (m.circle (top i)) := by
    refine ⟨rfl,north_mem (hm (top i)).mem ?_⟩
    change z.im ≤ (z + spin ε _).im
    simpa [spin_top] using mul_nonneg (phase_im i) m.pos.le
  have hs (i) : F.Over s (south z D) (m.circle (bot i)) := by
    refine ⟨rfl,south_mem (hm (bot i)).mem ?_⟩
    change (z + spin ε _).im ≤ z.im
    simpa [spin_bot] using mul_nonneg (phase_im i) m.pos.le
  have dn := dis.mono_left (north_sub z D)
  have ds := dis.mono_left (south_sub z D)
  have bn := p.clean_abs dn (hn mid)
    (collapses z D r (reg_upper z).convex _ (by
      change (z + spin ε _).re = _
      simp [spin_top,phase_mid])) n
  have bs := p.clean_abs ds (hs mid)
    (collapses z D r (reg_lower z).convex _ (by
      change (z + spin ε _).re = _
      simp [spin_bot,phase_mid])) n
  have ae : F.Over s (east z D) m.base :=
    ⟨rfl,ha.mem.1,show z.re < (z + ε).re by simpa using m.pos⟩
  have aw : F.Over s (west z D) (m.circle mid) :=
    ⟨rfl,(hm mid).mem.1,show (z + spin ε mid).re < z.re by simpa [spin_mid] using m.pos⟩
  -- Lift over each slit region.
  intro c
  obtain ⟨v,v0,v1⟩ := probe_ends m.circle c
  rw [triv] at v1
  obtain ⟨x,hx⟩ := arc _ v top hn ⟨mid,bn.2⟩
  obtain ⟨y,hy⟩ := arc _ v bot hs ⟨mid,bs.2⟩
  have an := (ae.mono (east_sub z D)).mono inter_subset_left
  have en : an.eval n x = c := (hx 0 zero_top _ m.circle.source an).trans v0
  have compat : F.restr s (show both z D ⊆ _ from inter_subset_left) n x =
      F.restr s inter_subset_right n y := by
    have re := reg_east z D r
    have rw' := reg_west z D r
    apply F.joint_inj s re.isOpen rw'.isOpen (east_sub z D) (west_sub z D)
      (both_cover z D) (both_dis z D)
    · apply (p.eval_bijective re
        (dn.mono_left ((east_sub z D).trans inter_subset_left)) ae n).1
      simp only [Over.eval_restr,en,hy 1 one_bot _ m.circle.target,v1]
    · apply (p.eval_bijective rw'
        (dn.mono_left ((west_sub z D).trans inter_subset_left)) aw n).1
      simp only [Over.eval_restr,hx mid mid_top _ rfl,hy mid mid_bot _ rfl]
  obtain ⟨w,hw⟩ := F.glue s (open_wedge z D r (reg_upper z).isOpen)
    (open_wedge z D r (reg_lower z).isOpen)
    (north_sub z D) (south_sub z D) cover compat
  exact ⟨w, by rw [← an.eval_restr (north_sub z D),hw,en]⟩

omit r dis hm

lemma puncture (n : ℤ)
    (triv : ∀ z ∈ p.holes, ∀ ε, ∀ m : Meridian F.good (line s z) ε,
      ∀ x, pullH ℚ (F.route m.circle) n x = x) :
    p.Wins n univ := by
  apply p.wins_univ
  intro z hz
  obtain ⟨t,ht,eq⟩ := hz
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp
    (p.finite.sdiff (t := {z})).isClosed.isOpen_compl z (fun h => h.2 rfl)
  let D := Metric.ball z r
  have reg : Region D := ⟨convex_ball z r,Metric.isOpen_ball⟩
  have nh : D ∈ 𝓝 z := Metric.ball_mem_nhds z pos
  have dis : Disjoint (D \ {z}) p.holes :=
    disjoint_left.mpr fun w h k => sub h.1 ⟨k,h.2⟩
  refine ⟨D,nh,?_⟩
  have mem : z ∈ p.holes := ⟨t,ht,eq⟩
  obtain ⟨ε,-,m,hm⟩ := eq ▸ p.circle ht (U := D) (by rwa [eq]) pos
  have ha : F.Over s D m.base := m.circle.source ▸ hm 0
  have sh : D \ p.holes ⊆ D \ {z} := sdiff_subset_sdiff_right (singleton_subset_iff.mpr mem)
  apply p.wins reg ha
  intro c
  obtain ⟨x,rfl⟩ := p.slit_surjective reg dis m
    (fun i => (p.avoid (hm i)).mono sh) ((p.avoid ha).mono sh) (triv z mem ε m) c
  exact ⟨_,(p.avoid ha).eval_restr sh x⟩

/-- If trivial relative action implies trivial absolute action,
then either we have PL liveness or else every fiber class extends
to the pencil with nodal fibers deleted. -/
lemma alternative (n : ℤ)
    (detect : ∀ a, ∀ q : Path a a, (∀ x, F.tr ℚ d (.mk q) x = x) →
      ∀ y, pullH ℚ (F.route q) n y = y) :
    p.Live ∨ p.Wins n univ := by
  refine or_iff_not_imp_left.mpr fun h => p.puncture n ?_
  unfold Live at h
  push Not at h
  obtain ⟨-,z,hz,ε,m,hm⟩ := h
  rintro _ ⟨y,hy,rfl⟩ δ l
  apply detect
  obtain ⟨k,r,pos,near⟩ := p.links y z hy hz
  obtain ⟨g,e⟩ := l.conjugate m k r pos near
  intro x
  change F.tr ℚ d l.loop x = x
  apply (F.tr ℚ d g).injective
  rw [← tr_trans_apply,← e,tr_trans_apply,hm]

end VanPacket.SharpPencil

end OAI.NumberTheory.Transcendence.MumfordTate.M
