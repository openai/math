module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.DaylightLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial

/-! # High positive rays -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

open Cuisine Tide Lab Probe Drape Filter

private lemma myaxis {k : Type} [CommSemiring k] (x : Unit → k) :
    x () • Euler.axis () = x := by
  ext ⟨⟩
  simp [Euler.axis]

private lemma sunny {F a} (h : White F a) : Sunny a := by
  apply Route.Enters.of_maps
  intro z hz
  rw [mem_tube,a.im_route]
  rw [← myaxis (im z), map_smul, ← qr_axis, rx_qr, a.mat_axis]
  exact fun i => mul_pos (hz ()) (Rat.cast_pos.mpr (h.pos i))

section
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}

lemma supports_packet (q : (bill x U F m).test.Packet) :
    F.supports q.val.tag.width :=
  q.ok.approaches.supports

private lemma high {d : Unit → ℕ} {a} (h : White F a)
    (P : (bill x U F m).test.Pencil d a)
    {v} (hv : F.supports v) {b : Bay F} (hb : b.Sound) :
    ∀ᶠ i in lineHigh d, Open b (v + (P.f.obj i).val.tag.width) := by
  rw [show lineHigh d = atTop.map (bundle d) from rfl,eventually_map]
  have hl t (c : F) :
      (P.f.obj (bundle d t)).val.tag.width c = t () * a.dir () c := by
    have e := congrFun (P.label t) c
    rw [Stencil.label,h.zero,zero_add] at e
    conv_rhs at e => rw [← myaxis t,map_smul,a.mat_axis]
    exact e
  obtain ⟨N,n⟩ := exists_rat_gt b.bound
  have n0 : 0 < N := Rat.cast_pos.mp (lt_of_le_of_lt hb.nonneg n)
  have he : ∀ᶠ t in atTop, ∀ c : F,
      N < v c + (P.f.obj (bundle d t)).val.tag.width c := by
    rw [eventually_all]
    intro c
    filter_upwards [eventually_ge_atTop (fun _ => (N - v c) / (a.dir () c) + 1)] with t ht
    rw [hl]
    apply sub_lt_iff_lt_add'.mp
    apply (div_lt_iff₀ (h.pos c)).mp
    exact lt_of_lt_of_le (lt_add_one _) (ht ())
  filter_upwards [he] with t ht
  have s := hv.add (supports_packet (P.f.obj (bundle d t)))
  refine ⟨⟨⟨s, ?_, ?_⟩, n.trans (Rat.cast_lt.mpr (ht ⟨_,hb.mem⟩))⟩,
    fun c hc => n0.trans (ht ⟨c,hc⟩)⟩
  · intro c; by_cases hc : c ∈ F
    · exact (n0.trans (ht ⟨c,hc⟩)).le
    · exact (s c hc).ge
  · intro r hr
    rw [hb.slots,Finset.mem_singleton] at hr
    subst r
    exact ⟨b.hub.2,n0.trans (ht ⟨_,hb.mem⟩)⟩

end

private lemma ray {F} (s : ℕ → ℕ) (c : (F : Face)) : ∃ L, Ray F s L := by
  let v : Qty := fun i => if i ∈ F then 1 else 0
  have e (i : F) : v i = 1 := ite_eq_left i.property
  have h : F.Sunray v := by
    constructor
    · intro i hi; exact ite_eq_right hi
    · intro i
      change 0 ≤ if i ∈ F then (1 : ℚ) else 0
      split <;> norm_num
    · intro z; have := e c; rw [z] at this; exact zero_ne_one this
  exact ⟨⟨fun _ => v,fun _ => v.height s⟩,⟨fun _ => h,fun _ => rfl⟩,
    fun i => lt_of_lt_of_eq one_pos (e i).symm⟩

open Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}

private lemma lighted (H : h.Listed p s σ r) (Ω : M) : Lighted H Ω where
  rayX := ray s ⟨_,H.sound.left⟩
  rayY := ray s ⟨_,H.sound.right⟩
  highX _ _ _ w P v := high (x := h.ex) (b := σ.left) w P v.grown.width.supports
    ⟨H.sound.left,H.sound.good.left,H.sound.nonneg⟩
  highY u _ _ w P := high (x := h.ey) (b := σ.right) w P u.width.supports
    ⟨H.sound.right,H.sound.good.right,H.sound.nonneg⟩
  hit P ν w := by
    let z : t.fy → ℚ := fun c => ν c
    have e := P.label z
    change _ = 0 + (t.fy.window t.fy).mat z at e
    rw [zero_add,Face.window_mat,Face.extendTo_self] at e
    funext c
    by_cases hc : c ∈ t.fy
    · exact congrFun e ⟨_,hc⟩
    · exact (supports_packet (x := h.ey) (P.f.obj (bundle _ z)) c hc).trans (w c hc).symm

omit [Serre.Available] in
theorem daylightLaw : DaylightLaw where
  lighted := lighted
  sunny := sunny

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
