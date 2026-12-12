module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ConjugateFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.SubpowerContractions
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts

/-!
# The two sides

 Following Estimates. Compare Firefly, K-Light. Also Grid.In
and monotonicity: tiny overlap with Grid.Box in progress.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix LimitStates
open scoped Alphabet

open FullBand
namespace Station

variable {Ω I : Type} [Digit] {B : Batch Ω} [B.VanishingBatch] {t : Therm}
variable [FullBand.Scalars] {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}

section
omit [Digit] [FullBand.Scalars]

lemma side_in (s : Side) {N : ℕ} {p q : ℤ}
    (hp : p ∈ Set.Icc (-(N:ℤ)) N) (hq : q ∈ Set.Icc (-(N:ℤ)) N) :
    Grid.In N (s.pair p q) := by
  cases s
  · exact ⟨hp,hq⟩
  · exact ⟨hq,hp⟩

lemma base_mem {N : ℕ} : -(N:ℤ) ∈ Set.Icc (-(N:ℤ)) N := Set.left_mem_Icc.mpr (by omega)
lemma summit_mem {N : ℕ} : (N:ℤ) ∈ Set.Icc (-(N:ℤ)) N := Set.right_mem_Icc.mpr (by omega)

lemma base_in {N : ℕ} : Grid.In N (-(N:ℤ),-(N:ℤ)) := ⟨base_mem,base_mem⟩
lemma summit_in {N : ℕ} : Grid.In N (N,N) := ⟨summit_mem,summit_mem⟩

lemma pole_in (s : Side) {N : ℕ} : Grid.In N (s.pair N (-(N:ℤ))) :=
  side_in s summit_mem base_mem

end

namespace Ready

variable (h : S.Ready P σ)
include h

lemma node_mx {p} (hp : Grid.In S.N p) : (S.W.node p).Maxwell :=
  (h.good hp).obj_maxwell

lemma node_le {p q} (hp : Grid.In S.N p) (hq : Grid.In S.N q) (le : p ≤ q) :
    S.W.node p ≤ S.W.node q :=
  inf_eq_left.mp (by rw [h.meet hp hq, inf_eq_left.mpr le])

lemma edge_le (s) {p q} (hp : p ∈ Set.Icc (-(S.N:ℤ)) S.N)
    (hq : q ∈ Set.Icc (-(S.N:ℤ)) S.N) (le : p ≤ q) :
    S.edge s p ≤ S.edge s q := by
  apply h.node_le (side_in s hp base_mem) (side_in s hq base_mem)
  cases s
  · exact ⟨le, le_rfl⟩
  · exact ⟨le_rfl, le⟩

variable [StateSpace.TensorFacts] {d e : I → ℤ}

section
variable [Finite I]

lemma const_le {p q} (hp : Grid.In S.N p) (hq : Grid.In S.N q) (le : p ≤ q) :
    S.const I p ≤ S.const I q :=
  cfamily_le_iff.mpr fun _ => h.node_le hp hq le

lemma bottom_const {p} (hp : Grid.In S.N p) : S.bottom I ≤ S.const I p :=
  h.const_le base_in hp ⟨hp.1.1,hp.2.1⟩

lemma const_top {p} (hp : Grid.In S.N p) : S.const I p ≤ S.top I :=
  h.const_le hp summit_in ⟨hp.1.2,hp.2.2⟩

lemma bottom_top : S.bottom I ≤ S.top I := h.const_top base_in

lemma axes : Axes (S.bottom I) (S.top I) (S.pole I .plus) (S.pole I .minus) := by
  have le : -(S.N:ℤ) ≤ S.N := base_mem.2
  unfold pole const bottom top
  constructor
  · rw [← cfamily_inf]
    simp [h.meet (pole_in .plus) (pole_in .minus)]
    simp [Side.pair, Station.const, le]
  · rw [← cfamily_sup]
    simp [h.join (pole_in .plus) (pole_in .minus)]
    simp [Side.pair, Station.const, le]

lemma shard : IntervalComplements (S.bottom I) (S.top I) (S.pole I .plus) (S.pole I .minus) :=
  shard_of_axes h.axes

lemma bottom_rim (s) (hd : InScale S.N d) : S.bottom I ≤ S.rim s d := by
  refine cfamily_le_iff.mpr fun i => ?_
  have hp := side_in s (hd i) base_mem
  exact h.node_le base_in hp ⟨hp.1.1,hp.2.1⟩

lemma rim_pole (s) (hd : InScale S.N d) : S.rim s d ≤ S.pole I s :=
  cfamily_le_iff.mpr fun i => h.edge_le s (hd i) summit_mem (hd i).2

lemma rim_inf (s) (hd : InScale S.N d) (he : InScale S.N e) :
    S.rim s (d ⊓ e) = S.rim s d ⊓ S.rim s e := by
  unfold rim edge
  rw [← cfamily_inf]
  refine congrArg _ (funext fun i => ?_)
  rw [h.meet (side_in s (hd i) base_mem) (side_in s (he i) base_mem)]
  cases s <;> simp [Side.pair]

lemma rim_sup (s) (hd : InScale S.N d) (he : InScale S.N e) :
    S.rim s (d ⊔ e) = S.rim s d ⊔ S.rim s e := by
  unfold rim edge
  rw [← cfamily_sup]
  refine congrArg _ (funext fun i => ?_)
  rw [h.join (side_in s (hd i) base_mem) (side_in s (he i) base_mem)]
  cases s <;> simp [Side.pair]

lemma lineup_join (hd : InScale S.N d) (he : InScale S.N e) :
    lineup S.W d e = S.rim .plus d ⊔ S.rim .minus e := by
  unfold lineup rim edge
  rw [← cfamily_sup]
  refine congrArg _ (funext fun i => ?_)
  rw [h.join (side_in .plus (hd i) base_mem) (side_in .minus (he i) base_mem)]
  simp [Side.pair, (hd i).1,(he i).1]

end

variable [StateSpace.ComplexFacts] [StateSpace.ActBlockLaw]
variable [ft' : Fintype I] [de' : DecidableEq I]
variable {A C g : Matrix I I (UltraGerm B.U ℂ)}

lemma fix (c : Clear S.K g) {p} (hp : Grid.In S.N p) :
    actByGerm g (S.const I p) = S.const I p :=
  jack_constant h.trace (h.node_mx hp) c.unit c.small c.rev

lemma jack_bottom (c : Clear S.K g) : actByGerm g (S.bottom I) = S.bottom I := h.fix c base_in

lemma jack_top (c : Clear S.K g) : actByGerm g (S.top I) = S.top I := h.fix c summit_in

lemma jack_pole (c : Clear S.K g) (s) : actByGerm g (S.pole I s) = S.pole I s := h.fix c (pole_in s)

lemma rim_le (s) (hd : InScale S.N d) (he : InScale S.N e)
    (ug : IsUnit g) (hg : S.K.log.All .sub g)
    (m : ShiftGE e d 0 g) :
    actByGerm g (S.rim s d) ≤ S.rim s e := by
  refine jack_cfamily_le ug fun j i nz => ?_
  have le : d i ≤ e j := le_of_not_gt fun lt => nz (m (sub_neg.mpr lt))
  exact (pin_le h.trace (h.node_mx (side_in s (hd i) base_mem)) nz (hg j i)).trans
    (h.edge_le s (hd i) (he j) le)

variable {F G : Tape (UltraGerm B.U ℂ) I} {x y : ComplexBand B t I} {s : Side}

omit h [StateSpace.ActBlockLaw] [StateSpace.TensorFacts] in
lemma isFace_iff : S.IsFace s F x ↔ ∃ d A, Shows F d A ∧ Clear S.K A ∧ actByGerm A (S.rim s d) = x := by
  constructor
  · rintro ⟨ft,de,d,A,a,l,r,rfl⟩
    obtain rfl : ft = ft' := Subsingleton.elim ..
    obtain rfl : de = de' := Subsingleton.elim ..
    exact ⟨_,_,a,⟨a.unit,l,r⟩,jack_flicker a.unit _⟩
  · rintro ⟨d,A,a,c,rfl⟩
    obtain ⟨A,rfl⟩ := matrixGerm_surjective B.U A
    exact ⟨_,_,d,A,a,c.small,c.rev,jack_flicker c.unit _⟩

lemma transport (hf : Fits S.N F) (hg : Fits S.N G)
    (hx : S.IsFace s F x) (hy : S.IsFace s G y)
    (ug : IsUnit g) (sm : S.K.log.All .sub g) (m : Maps F G g) :
    actByGerm g x ≤ y := by
  obtain ⟨d,A,a,c,rfl⟩ := isFace_iff.mp hx
  obtain ⟨e,C,b,r,rfl⟩ := isFace_iff.mp hy
  rw [← (actByGerm C⁻¹).le_iff_le, jackL r.unit, ← jack_mul r.inv.unit ug,
    ← jack_mul (r.inv.unit.mul ug) c.unit]
  exact h.rim_le s (a.fits_iff.mp hf) (b.fits_iff.mp hg)
    ((r.inv.unit.mul ug).mul c.unit) ((r.rev.mul sm).mul c.small) ((a.maps_iff b).mp m)

omit h [StateSpace.ActBlockLaw] [StateSpace.TensorFacts] in
lemma isFace (s) (hf : Fits S.N F) : S.IsFace s F (S.face s F) := by
  obtain ⟨d,A,a,c⟩ := hf.clear S.K
  have hh : ∃ x, S.IsFace s F x := ⟨_,isFace_iff.mpr ⟨d,A,a,c,rfl⟩⟩
  rw [face,dite_eq_left hh]
  exact hh.choose_spec

lemma isFace_le (hf : Fits S.N F) (hg : Fits S.N G)
    (hx : S.IsFace s F x) (hy : S.IsFace s G y) (le : F ≤ G) : x ≤ y := by
  simpa using h.transport hf hg hx hy isUnit_one .sub_one (maps_one_iff.mpr le)

lemma recipe (s) (hf : Fits S.N F) : S.IsFace s F x ↔ S.face s F = x := by
  have a := isFace s hf
  exact ⟨fun b => (h.isFace_le hf hf a b le_rfl).antisymm (h.isFace_le hf hf b a le_rfl),
    fun e => e ▸ a⟩

lemma read (s) (hf : Fits S.N F) (a : Shows F d A) (c : Clear S.K A) :
    S.face s F = actByGerm A (S.rim s d) :=
  (h.recipe s hf).mp (isFace_iff.mpr ⟨_,_,a,c,rfl⟩)

lemma face_std (s) (hd : InScale S.N d) : S.face s (std d) = S.rim s d := by
  rw [h.read s hd.fits .one .one, jack_one]

lemma face_push (s) (hf : Fits S.N F) (c : Clear S.K g) :
    S.face s (push g F) = actByGerm g (S.face s F) := by
  obtain ⟨d,A,a,r⟩ := hf.clear S.K
  rw [h.read s (hf.push c.unit) (a.push c.unit) (c.mul r),
    jack_mul c.unit r.unit,h.read s hf a r]

lemma face_transport (s) (hf : Fits S.N F) (hg : Fits S.N G)
    (ug : IsUnit g) (sm : S.K.log.All .sub g) (m : Maps F G g) :
    actByGerm g (S.face s F) ≤ S.face s G :=
  h.transport hf hg (isFace s hf) (isFace s hg) ug sm m

lemma face_le (s) (hf : Fits S.N F) (hg : Fits S.N G) (le : F ≤ G) :
    S.face s F ≤ S.face s G :=
  h.isFace_le hf hg (isFace s hf) (isFace s hg) le

lemma face_on (s) (hf : Fits S.N F) : S.face s F ∈ Set.Icc (S.bottom I) (S.pole I s) := by
  obtain ⟨d,A,a,r⟩ := hf.clear S.K
  have hd := a.fits_iff.mp hf
  rw [h.read s hf a r, ← h.jack_bottom r, ← h.jack_pole r s]
  exact ⟨(actByGerm A).monotone (h.bottom_rim s hd), (actByGerm A).monotone (h.rim_pole s hd)⟩

lemma meet_join (s) (hf : Fits S.N F) (hg : Fits S.N G)
    (c : Clear S.K A) (a : Shows F d A) (b : Shows G e A) :
    S.face s (F ⊓ G) = S.face s F ⊓ S.face s G ∧
      S.face s (F ⊔ G) = S.face s F ⊔ S.face s G := by
  have hd := a.fits_iff.mp hf
  have he := b.fits_iff.mp hg
  rw [h.read s hf a c,h.read s hg b c,
    h.read s (hf.inf hg) (a.inf b) c,h.read s (hf.sup hg) (a.sup b) c,
    h.rim_inf s hd he,h.rim_sup s hd he,map_inf,map_sup]
  exact ⟨rfl,rfl⟩

end Ready
end Station
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
