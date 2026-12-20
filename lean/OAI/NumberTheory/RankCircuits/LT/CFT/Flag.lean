module

public import OAI.NumberTheory.RankCircuits.LT.Base.Units
public import OAI.NumberTheory.RankCircuits.LT.CFT.Rim
public import OAI.NumberTheory.RankCircuits.LT.CFT.Plate

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)

namespace Pennon

private def floor (u : Rim L) : Spot K none :=
  (Spot.rim_bijective.surjective u).choose.under t.i
private lemma floor_rim (w : Spot L none) : floor t w.rim = w.under t.i :=
  congrArg _ (Spot.rim_bijective.injective (Spot.rim_bijective.surjective w.rim).choose_spec)

private lemma constant (g : Deck L) (m : g ∈ rotor t) (u) :
    floor t (rims g u) = floor t u := by
  obtain ⟨w,rfl⟩ := Spot.rim_bijective.surjective u
  have e := w.rim_under g⁻¹
  rw [inv_inv] at e
  rw [← e,floor_rim,floor_rim,← Spot.under_comp]
  exact congrArg (fun f => w.under f)
    (RingHom.ext ((rotor_cover t).fix _ (inv_mem m)))

private lemma free (w : Spot L none) (s : t.Split (w.under t.i)) :
    rims.Free (rotor t) w.rim := by
  intro g hg eq
  have h : w.under (asHom g) = w := by
    apply Spot.rim_bijective.injective
    exact (w.rim_under g).trans ((congrArg _ eq.symm).trans (rims.inv_act g w.rim))
  obtain ⟨i,hi⟩ := (turn_bijective t).surjective ⟨g,hg⟩
  have hir : motor t ^ i.val = g := congrArg Subtype.val hi
  rw [← hir, motor_pow] at h
  have ih : i.val = 0 :=
    t.split_inj rfl s (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr t.prime.pos)
      (by beta_reduce; rw [h, t.under_deck]; rfl)
  rw [← hir,ih,pow_zero]

private lemma deg {v : Spot K none} (s : ¬ t.Split v) : v.deg = 1 ∧ t.d = 2 := by
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  have a := t.deg h
  rw [Flight.stretch,ite_eq_right s] at a
  have := t.prime.two_le
  rcases v.arch_cases with d|d <;> rw [d] at a <;> have := w.arch_cases <;> omega

private abbrev Cloth := faces.fixed (rotor t)

private lemma clear (x : Cloth t)
    (h : ∀ w : Spot L none, ¬ t.Split (w.under t.i) → 2 ∣ x.val w.rim) :
    faces.plus (rotor t) x = 0 := by
  apply (faces.plus_zero ..).mpr
  let y : Face L := fun u => x.val u / 2
  have my : y ∈ Cloth t := (rims.row_fixed ..).mpr fun g m u =>
    congrArg (· / 2) ((rims.row_fixed ..).mp x.prop _ m u)
  have dy : t.d • y ∈ (faces.sweep (rotor t)).range :=
    ⟨y, by rw [faces.sweep_card _ my,rotor_card]⟩
  let z := x.val - t.d • y
  have mz : z ∈ Cloth t := sub_mem x.prop (nsmul_mem my _)
  have dz : z ∈ (faces.sweep (rotor t)).range := by
    refine ⟨_,rims.sweep_slice (rotor t) z ((rims.row_fixed ..).mp mz) ?_⟩
    intro u nz
    obtain ⟨w,rfl⟩ := Spot.rim_bijective.surjective u
    refine free t w (by_contra fun s => nz ?_)
    change x.val _ - t.d • (x.val _ / 2) = 0
    rw [(deg t s).2, two_smul]
    have := h w s
    omega
  simpa only [z,sub_add_cancel] using add_mem dz dy

private def bit (x : ℝ) : ℤ := if x < 0 then 1 else 0

private lemma bit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    2 ∣ bit (x*y) - (bit x + bit y) := by
  simp only [bit,mul_neg_iff]
  split_ifs <;> first | omega | grind

private def tint (x : (B K none)ˣ) (v : Spot K none) : ℤ :=
  if s : ¬ t.Split v then bit (v.real (deg t s).1 (v.readU x)) else 0

private def dye (x : (B K none)ˣ) : Cloth t :=
  ⟨fun u => tint t x (floor t u),
    (rims.row_fixed ..).mpr (fun g m u => congrArg _ (constant t g m u))⟩

private lemma dye_eval (x : (B K none)ˣ) {w : Spot L none} {v}
    (h : w.under t.i = v) (s : ¬ t.Split v) :
    (dye t x).val w.rim = bit (v.real (deg t s).1 (v.readU x)) := by
  change tint _ _ _ = _
  rw [floor_rim,h,tint,dite_eq_left s]

private abbrev stamp x := faces.plus (rotor t) (dye t x)

private lemma stamp_mul (x y) : stamp t (x*y) = stamp t x + stamp t y := by
  rw [stamp,stamp,stamp,← map_add,← sub_eq_zero,← map_sub]
  refine clear t _ (fun w s => ?_)
  change 2 ∣ (dye _ _).val _ - ((dye _ _).val _ + (dye _ _).val _)
  simp only [dye_eval t _ rfl s,map_mul,Units.val_mul]
  apply bit_mul <;> exact (map_ne_zero _).mpr (Units.ne_zero _)

private lemma stamp_clear (x : (B K none)ˣ)
    (h : ∀ v : Spot K none, ∀ s : ¬ t.Split v, 0 ≤ v.real (deg t s).1 (v.readU x)) :
    stamp t x = 0 :=
  clear t (dye t x) fun _ s => by
    rw [dye_eval t _ rfl s,bit,ite_eq_right (not_lt_of_ge (h _ s))]
    exact dvd_zero _

private lemma stamp_nh : ∀ᶠ x in 𝓝 1, stamp t x = 0 := by
  refine Eventually.mono (eventually_all.mpr ?_) (stamp_clear t)
  refine fun v => eventually_all.mpr fun s => ?_
  let f (x : (B K none)ˣ) := v.real (deg t s).1 (v.readU x)
  have c : Continuous f :=
    (v.real_isometry _).continuous.comp (Units.continuous_val.comp v.continuous_readU)
  exact (c.tendsto 1).eventually (le_mem_nhds (by simp [f]))

private lemma stamp_norm (y) : stamp t (t.NBU none y) = 0 := by
  refine stamp_clear t _ fun v s => ?_
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  change 0 ≤ v.real _ (v.read (t.NB _ y.val))
  rw [t.nonsplit_read h s]
  apply IsSquare.nonneg
  apply IsSquare.map
  apply IsSquare.map
  obtain ⟨a,b⟩ := deg t s
  have d : w.deg = 2 := by rw [t.deg h,a,Flight.stretch,ite_eq_right s,b,one_mul]
  obtain ⟨z,e⟩ := (w.cplx d).symm.surjective (w.read y.val)
  rw [←e]
  exact (Complex.isSquare z).map _

private lemma stamp_surj (z : Scale t) : ∃ x, stamp t x = z := by
  obtain ⟨a,rfl⟩ := faces.plus_surj _ z
  choose above hab using Spot.under_surjective (r := none) t.i
  obtain ⟨x,hx⟩ := B.mkU (fun v =>
    if 2 ∣ a.val (above v).rim then 1 else -1)
  refine ⟨x,sub_eq_zero.mp ?_⟩
  rw [stamp,←map_sub]
  refine clear t _ fun w s => ?_
  change 2 ∣ (dye _ _).val _ - a.val _
  rw [dye_eval t _ rfl s,hx,t.nonsplit_unique rfl s (hab _),bit]
  split <;> norm_num <;> omega

lemma flag : Flag t := by
  refine ⟨⟨⟨fun x => .ofAdd (stamp t x),?a⟩,?b⟩,?_,?_,?_⟩
  case a => exact congrArg Multiplicative.ofAdd (stamp_nh t).self_of_nhds
  case b => exact fun _ _ => congrArg Multiplicative.ofAdd (stamp_mul t _ _)
  · exact (stamp_nh t).mono fun _ h => congrArg Multiplicative.ofAdd h
  · exact fun _ => congrArg Multiplicative.ofAdd (stamp_norm t _)
  · intro z
    obtain ⟨x,h⟩ := stamp_surj t z.toAdd
    exact ⟨x,congrArg Multiplicative.ofAdd h⟩
