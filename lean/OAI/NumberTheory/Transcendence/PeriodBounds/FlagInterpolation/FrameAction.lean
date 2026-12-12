module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.MeromorphicFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GridCost

/-!
# Torch action (proof of Visor)

Compare prior Firefly.SynchronizedShift shade action recipe, there
mantle and frames; we use the full FullBand and whole interval.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Station

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable {Ω I : Type} [Fintype I] [DecidableEq I]

open FullBand

namespace Tinted
variable {u : Ultrafilter Ω} {K T : LogScale u} {f g : Matrix I I (UltraGerm u ℂ)}

-- adapted from ShiftCompatibility.Clear
lemma of_clear (hs : IntermediateScale K T) (a : Clear K g) : Tinted T g :=
  ⟨a.unit, (a.small.toMild.stepUp hs.lower).toMild, (a.rev.toMild.stepUp hs.lower).toMild⟩

lemma mul (a : Tinted T f) (b : Tinted T g) : Tinted T (f * g) :=
  ⟨a.unit.mul b.unit, a.cost.mul b.cost, by rw [Matrix.mul_inv_rev]; exact b.rev.mul a.rev⟩

lemma inv (a : Tinted T g) : Tinted T g⁻¹ :=
  ⟨isUnit_iff_exists_inv.mpr ⟨_,matL a.unit⟩, a.rev,
    by rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp a.unit)]; exact a.cost⟩

end Tinted

variable [Digit] [Stove] {B : Batch Ω} [B.VanishingBatch] {t : Therm} {S : Station B t}
  {P : PairGauge} {σ : ℕ → ℝ} {T : LogScale B.U} {b m n : ℝ}
  {f g : Matrix I I (UltraGerm B.U ℂ)} {x y : ComplexBand B t I}

variable (S) in
def roll (g : Matrix I I (UltraGerm B.U ℂ)) (x : ComplexBand B t I) :=
  S.bottom I ⊔ actByGerm g x

lemma roll_mono (le : x ≤ y) : S.roll g x ≤ S.roll g y :=
  sup_le_sup le_rfl ((actByGerm g).monotone le)

omit [Digit] [Stove] [B.VanishingBatch] in
lemma shade_ne {u : Ultrafilter Ω} (T : LogScale u) (m : ℝ) : T.shade m ≠ 0 :=
  right_ne_zero_of_mul_eq_one (T.shade_neg_mul m)

lemma pin_shade (T : LogScale B.U) (m : ℝ) (x : ComplexBand B t I) :
    pin (T.shade m) x = x.dial fun ω => m * T.height ω := by
  refine (pin_fleck (shade_ne T m) x).trans ?_
  let r := fun ω => -m * T.height ω
  have e : (fun ω => m * T.height ω) = -r := funext fun ω => by simp [r]
  rw [e]; exact wire_positive_scalar x r

omit [DecidableEq I] in
lemma Lit.inf (hx : S.Lit b x) (hy : S.Lit b y) : S.Lit b (x ⊓ y) :=
  ⟨hx.toInside.inf hy.toInside, inf_le_left.trans hx.ceiling⟩

omit [DecidableEq I] in
lemma Lit.sup (hx : S.Lit b x) (hy : S.Lit b y) : S.Lit b (x ⊔ y) :=
  ⟨hx.toInside.sup hy.toInside, sup_le hx.ceiling hy.ceiling⟩

namespace Ready
variable (h : S.Ready P σ)
include h

lemma jack_bottom_le (hg : IsUnit g) (sm : S.K.log.All .sub g) :
    actByGerm g (S.bottom I) ≤ S.bottom I :=
  jack_constant_le h.trace (h.node_mx base_in) hg sm

lemma jack_top_le (hg : IsUnit g) (sm : S.K.log.All .sub g) :
    actByGerm g (S.top I) ≤ S.top I :=
  jack_constant_le h.trace (h.node_mx summit_in) hg sm

lemma roll_lit (hg : IsUnit g) (sm : S.K.log.All .sub g)
    (hx : S.Lit b x) : S.Lit b (S.roll g x) where
  lo := le_sup_left
  hi := sup_le h.bottom_top (((actByGerm g).monotone hx.hi).trans (h.jack_top_le hg sm))
  mx := h.bottom_in.mx.sup (maxwell_jack hg hx.mx)
  ceiling := sup_le le_sup_left (((actByGerm g).monotone hx.ceiling).trans (by
    rw [bulb, projectedFlagBand, OrderIso.map_sup, jack_dial hg]
    exact sup_le_sup (h.jack_bottom_le hg sm)
      ((dialIso _).monotone (h.jack_top_le hg sm))))

lemma roll_mul (hf : IsUnit f) (hg : IsUnit g) (sm : S.K.log.All .sub f)
    (x : ComplexBand B t I) :
    S.roll (f * g) x = S.roll f (S.roll g x) := by
  rw [roll, roll, roll, OrderIso.map_sup, ← sup_assoc, sup_eq_left.mpr (h.jack_bottom_le hf sm),
    jack_mul hf hg]

lemma roll_ray_le (hg : IsUnit g) (sm : S.K.log.All .sub g)
    (s) {F G} (hf : Fits S.N F) (hk : Fits S.N G) (map : Maps F G g) (b) :
    S.roll g (S.ray b s F) ≤ S.ray b s G := by
  have hx : S.Inside (S.face s F) := (h.facets.axis s hf).1
  refine le_inf (sup_le (h.face_on s hk).1
    (((actByGerm g).monotone inf_le_left).trans (h.face_transport s hf hk hg sm map))) ?_
  exact (h.roll_lit hg sm ⟨hx.inf (h.bulb_in b), inf_le_right⟩).ceiling

lemma ray_lit (s) {F : Tape _ I} (hf : Fits S.N F) : S.Lit b (S.ray b s F) :=
  ⟨(h.facets.axis s hf).1.inf (h.bulb_in b), inf_le_right⟩

end Ready

variable (S) in
open Classical in
def torch (T : LogScale B.U) (g : Matrix I I (UltraGerm B.U ℂ)) (x : ComplexBand B t I) :=
  if ht : ∃ m, S.Soft T m g then S.roll (T.shade ht.choose • g) x else x

structure JointLaw (S : Station B t) (P : PairGauge) (σ : ℕ → ℝ)
    (b : ℝ) (T : LogScale B.U) : Prop extends S.Ready P σ, S.Calm b where
  pitch : Pitch S.K b T

namespace JointLaw
variable (w : S.JointLaw P σ b T)
include w

omit [B.VanishingBatch] in
lemma mid : IntermediateScale S.K T := w.pitch.midscale w.pos w.small

omit [B.VanishingBatch] in
lemma soft (hg : Tinted T g) : ∀ᶠ m in atTop, S.Soft T m g :=
  hg.cost.shade w.mid

variable [StateSpace.DialLaw]

lemma shrink (hx : S.Lit b x) (m0 : 0 < m) :
    S.roll (T.shade m • 1) x = x := by
  change _ ⊔ pin _ _ = _
  rw [pin_shade, (w.splinter w.toCalm).active ⟨T,w.pitch,_,m0,rfl⟩ hx.toInside,
    inf_eq_left.mpr hx.ceiling]

lemma same (hx : S.Lit b x) (hg : IsUnit g) (hm : S.Soft T m g) (hn : S.Soft T n g) :
    S.roll (T.shade m • g) x = S.roll (T.shade n • g) x := by
  wlog l : m ≤ n generalizing m n
  · exact (this hn hm (not_le.mp l).le).symm
  rcases l.eq_or_lt with rfl | lt
  · rfl
  have e : T.shade m • g * (T.shade (n-m) • 1) = T.shade n • g := by
    rw [mul_smul_comm, mul_one, smul_smul, ← LogScale.shade_add, sub_add_cancel]
  rw [← e, w.roll_mul (mat_smul_unit (shade_ne T m) hg)
    (mat_smul_unit (shade_ne T _) isUnit_one) hm, w.shrink hx (sub_pos.mpr lt)]

lemma torch_at (hx : S.Lit b x) (hg : IsUnit g) (hm : S.Soft T m g) :
    S.torch T g x = S.roll (T.shade m • g) x := by
  have he : ∃ n, S.Soft T n g := ⟨_,hm⟩
  rw [torch, dite_eq_left he]
  exact w.same hx hg he.choose_spec hm

lemma torch_lit (hg : Tinted T g) (hx : S.Lit b x) : S.Lit b (S.torch T g x) := by
  obtain ⟨m,hm⟩ := (w.soft hg).exists
  rw [w.torch_at hx hg.unit hm]
  exact w.roll_lit (mat_smul_unit (shade_ne T m) hg.unit) hm hx

lemma temper (hx : S.Lit b x) (hg : Clear S.K g) :
    S.torch T g x = actByGerm g x := by
  have hm : S.Soft T 0 g := by
    rw [Soft, LogScale.shade_zero, one_smul]
    exact hg.small
  rw [w.torch_at hx hg.unit hm, LogScale.shade_zero, one_smul, roll]
  have le := (actByGerm g).monotone hx.lo
  rw [w.jack_bottom hg] at le
  exact sup_eq_right.mpr le

lemma torch_one (hx : S.Lit b x) : S.torch T 1 x = x := by
  rw [w.temper hx .one, jack_one]

lemma torch_mul (hf : Tinted T f) (hg : Tinted T g) (hx : S.Lit b x) :
    S.torch T (f * g) x = S.torch T f (S.torch T g x) := by
  obtain ⟨m,hm⟩ := (w.soft hf).exists
  obtain ⟨n,hn⟩ := (w.soft hg).exists
  have e : T.shade m • f * (T.shade n • g) = T.shade (m+n) • (f*g) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, LogScale.shade_add]
  have q : S.Soft T (m+n) (f*g) := by rw [Soft, ← e]; exact hm.mul hn
  rw [w.torch_at hx (hf.mul hg).unit q, ← e]
  rw [w.torch_at (w.torch_lit hg hx) hf.unit hm, w.torch_at hx hg.unit hn,
    w.roll_mul (mat_smul_unit (shade_ne T m) hf.unit)
      (mat_smul_unit (shade_ne T n) hg.unit) hm]

lemma torchL (hg : Tinted T g) (hx : S.Lit b x) :
    S.torch T g⁻¹ (S.torch T g x) = x := by
  rw [← w.torch_mul hg.inv hg hx, matL hg.unit, w.torch_one hx]

lemma torchR (hg : Tinted T g) (hx : S.Lit b x) :
    S.torch T g (S.torch T g⁻¹ x) = x := by
  rw [← w.torch_mul hg hg.inv hx, matR hg.unit, w.torch_one hx]

omit w [StateSpace.DialLaw] in
lemma torch_mono (le : x ≤ y) : S.torch T g x ≤ S.torch T g y := by
  unfold torch
  split
  · exact roll_mono le
  · exact le

lemma torch_inf (hg : Tinted T g) (hx : S.Lit b x) (hy : S.Lit b y) :
    S.torch T g (x ⊓ y) = S.torch T g x ⊓ S.torch T g y := by
  refine le_antisymm (le_inf (torch_mono inf_le_left) (torch_mono inf_le_right)) ?_
  rw [← w.torchR hg ((w.torch_lit hg hx).inf (w.torch_lit hg hy))]
  exact torch_mono <| le_inf ((torch_mono inf_le_left).trans_eq (w.torchL hg hx))
    ((torch_mono inf_le_right).trans_eq (w.torchL hg hy))

omit w [StateSpace.DialLaw] in
lemma torch_sup :
    S.torch T g (x ⊔ y) = S.torch T g x ⊔ S.torch T g y := by
  unfold torch
  split
  · unfold roll
    rw [OrderIso.map_sup]
    symm
    rw [sup_sup_sup_comm, sup_idem]
  · rfl

variable (s : Side) {F G : Tape (UltraGerm B.U ℂ) I}

lemma torch_ray_le (hf : Fits S.N F) (hk : Fits S.N G) (hg : Tinted T g) (map : Maps F G g) :
    S.torch T g (S.ray b s F) ≤ S.ray b s G := by
  obtain ⟨m,hm⟩ := (w.soft hg).exists
  rw [w.torch_at (w.ray_lit s hf) hg.unit hm]
  apply w.roll_ray_le (mat_smul_unit (shade_ne T m) hg.unit) hm s hf hk
  exact map.smul _

lemma ray_push (hf : Fits S.N F) (hg : Tinted T g) :
    S.ray b s (push g F) = S.torch T g (S.ray b s F) := by
  have hk := hf.push hg.unit
  obtain ⟨a,c⟩ := (push_eq_iff (F := F) hg.unit).mp rfl
  exact le_antisymm
    ((w.torchR hg (w.ray_lit s hk)).symm.trans_le
      (torch_mono (w.torch_ray_le s hk hf hg.inv c)))
    (w.torch_ray_le s hf hk hg a)

end JointLaw

section
omit [Digit] [Stove]
variable {L : Type*} [Lattice L] {M : Type*} [Lattice M]

/-- Preserves a specified meet and join. -/
def Reads (f : M → L) (x y : M) : Prop :=
  f (x ⊓ y) = f x ⊓ f y ∧ f (x ⊔ y) = f x ⊔ f y

lemma Reads.project {f : M → L} {x y : M} (r : Reads f x y) {p : L}
    (h : (f x ⊔ f y) ⊓ p = (f x ⊓ p) ⊔ (f y ⊓ p)) :
    Reads (fun z => f z ⊓ p) x y :=
  ⟨by beta_reduce; rw [r.1]; symm; rw [inf_inf_inf_comm, inf_idem], by beta_reduce; rw [r.2,h]⟩

end

namespace JointLaw
variable [StateSpace.DialLaw] (w : S.JointLaw P σ b T) (s : Side) {F G : Tape (UltraGerm B.U ℂ) I}
include w

lemma ray_reads (hf : Fits S.N F) (hk : Fits S.N G)
    {d e} (hg : Tinted T g) (ha : Shows F d g) (hc : Shows G e g) :
    Reads (S.ray b s) F G := by
  have hd : Fits S.N (std (R := UltraGerm B.U ℂ) d) := (ha.fits_iff.mp hf).fits
  have he : Fits S.N (std (R := UltraGerm B.U ℂ) e) := (hc.fits_iff.mp hk).fits
  have r0 : Reads (S.face s) (std d) (std e) := w.meet_join s hd he .one .one .one
  have r : Reads (S.ray b s) (std d) (std e) :=
    r0.project ((w.current_prism w.toCalm).proj_sup
      (w.facets.axis s hd).1 (w.facets.axis s he).1).1
  rw [← ha.eq, ← hc.eq, Reads, ← push_inf hg.unit, ← push_sup,
    w.ray_push s hd hg, w.ray_push s he hg, w.ray_push s (hd.inf he) hg,
    w.ray_push s (hd.sup he) hg, r.1, r.2]
  exact ⟨w.torch_inf hg (w.ray_lit s hd) (w.ray_lit s he), torch_sup⟩

lemma visor : S.Visor I b T (S.torch T) where
  soft := w.soft
  recipe hg _ hm _ ha _ hx := by
    rw [w.torch_at hx hg.unit hm, roll, ← ha, jack_flicker]
    rw [ha]
    exact mat_smul_unit (shade_ne T _) hg.unit
  temper hc := ⟨.of_clear w.mid hc, fun _ hx => by
    rw [w.temper hx hc, jack_flicker hc.unit]⟩
  target hg _ := w.torch_lit hg
  mono _ _ _ _ _ := torch_mono
  unit := ⟨.of_clear w.mid .one, fun _ => w.torch_one⟩
  mul hf hg := ⟨hf.mul hg, fun _ => w.torch_mul hf hg⟩
  inv hg := ⟨hg.inv, fun _ => w.torchL hg⟩
  ray s _ hf := w.ray_lit s hf
  face s _ hf _ hg := w.ray_push s hf hg
  lattice s _ _ hf hk _ _ _ hg ha hc := w.ray_reads s hf hk hg ha hc

end JointLaw

omit [Digit] in
theorem MeromorphicFrameLaws.of_prerequisites [StateSpace.DialLaw] : MeromorphicFrameLaws where
  toFacts := inferInstance
  visor h _ _ _ _ hb _ ht := ⟨_,JointLaw.visor ⟨h,hb,ht⟩⟩
  commute h _ _ _ _ hc b := by
    rw [← jack_flicker hc.unit, ← jack_flicker hc.unit]
    exact ⟨h.jack_bulb hc b,h.jack_veil hc b⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Station
