module

public import OAI.NumberTheory.ShaFiniteness.Arch.Focus
public import OAI.NumberTheory.ShaFiniteness.Arch.Schedule
public import OAI.NumberTheory.ShaFiniteness.Arch.DescentStep

/-!
# Making a cheap approximation to the image

Start with position reading on a coarser grid, then follow a
binary schedule of torsion transmissions. The station can be
reused as approximation to the image is maintained after each
step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits EC NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj Param ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : Param} {E : Geo} {D : ActData E u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cells u) (width u s)) (J : ArchKit D.arena)
    {M : Type} (l : Layout u M)

open Pas

namespace Canvas

private abbrev base (D : ActData E u) (l : Layout u M) :=
  fun w => snap (seedGrid_dvd u) (center D.arena l w)

private abbrev initial (D : ActData E u) (l : Layout u M) :=
  fun w => Grid.inc (seedGrid_dvd u) (base D l w)

omit [FlagTheory] in
private lemma base_bal : Balanced (base D l) :=
  ((center_orbit ..).mono (seedGrid_dvd u)).snap_balanced

include hm

private lemma start :
    dist (c.image m (initial D l)) (m.f u (base D l)) ≤ seedErr u := by
  have hx : Orbit (seedGrid_dvd u) (initial D l) :=
    coarse_orbit _ (l.y.relabel D.arena.iso.toEquiv)
  have e : c.focus m (fun _ => initial D l) = m.f u (base D l) := by
    refine Eq.trans ?_ ((c.prism_splits hm).fits_f u (base D l)).mix_const
    exact congrArg c.prism.blocks.mix (funext fun v => m.f_congr u
      (hx.bin_balanced (D.lens v)) (base_bal (D := D) l)
      (fun x y => by simp [bin,initial,project_inc]))
  rw [← e]
  exact c.dist_image_focus hm hx



variable {j : ℕˢ}

omit hm in
def Source {B : NSA.Obj.{0}} (m : Meter (F t.Cut)) (l : Layout u M) (q : HP D.S B)
    (Y : F t.Cut) (b : ℝ) : Prop :=
  ∃ (z : Chamber) (f : D.script.R), z.On l.y.bits ∧ t.Auto l.y.bits f ∧ OnPort q f ∧
    f.cost D.n ≤ b ∧ Y = warp (t.act f) (m.eval z)

include J

lemma enlarge (hs : 0 < s) (hj : Sized D.n j (seedScale u s))
    (q : HP D.S (HCoord (seedGrid u) j)) :
    ∃ Y, Source m l q Y s ∧ dist (c.photo m l) Y ≤ 4 * seedErr u := by
  let P n x := ∃ Y, Source m l q Y ((n : ℕ) * (2 * seedScale u s * u.L^2)) ∧
    dist (c.image m x) Y ≤ seedErr u + n * torStep u
  suffices h : P (2 * seedBits u) (center D.arena l) by
    obtain ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ := h
    exact ⟨Y,⟨z,f,hz,hf,hq,hc.trans (by money only [hs]),e⟩,hd.trans (by money only)⟩
  refine schedule (seedGrid_dvd u) (seedBits_spec u) (l.y.relabel D.arena.iso.toEquiv) P ?_ ?_
  · have hb : m.Ch l.y.bits (m.f u (base D l)) :=
      m.ch_f u (base_bal (D := D) l) ((center_dep ..).map _)
    obtain ⟨z,hz,he⟩ := hb
    refine ⟨m.f u (base D l),⟨z,1,hz,.one,.one,by simp, by rw [t.act_one,warp_one]; exact he.symm⟩,?_⟩
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact c.start hm l
  · rintro n p hg hb ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ x
    obtain ⟨x,rfl⟩ := D.arena.iso.surjective x
    let g := (Frame.tor J q x).test p.gate
    have hv := Frame.tor_valid J q (seedGrid_dvd u) hj x
    have ha : t.Auto l.y.bits g := hv.auto t hg
    have hon : OnPort q g := ⟨_,Frame.tor_eq ..⟩
    refine ⟨warp (t.act g) Y, ⟨z,g*f,hz,ha.mul hf,hon.mul hq,
      (ha.good.cost_mul_le hf.good).trans ((add_le_add (hv.test_cost p.gate) hc).trans
        (le_of_eq (by push_cast; ring))), ?_⟩, ?_⟩
    · rw [e,t.act_mul ha.rat hf.rat,warp_mul ha.bij hf.bij]

    · have h := c.dist_tor hm J (dvd_seedGrid u) le_rfl p (C := 1) zero_lt_one
        (fun w => by exact_mod_cast hb w) (seed_fits u hs)
        (by unfold span; money only [hs]) q hj x
      refine (dist_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le h)
        ((dist_warp ..).trans_le hd)).trans (le_of_eq (by push_cast; ring)))


omit J

variable {A B : NSA.Obj.{0}} {q : HP D.S B} {l} {Y : F t.Cut} {b : ℝ}

omit hm [t.Valid] in
lemma Source.recipe (h : Source m l q Y b) (r) :
    t.Recipe m l.y.bits (cut Y r) := by
  obtain ⟨z,f,hz,hf,-,-,rfl⟩ := h
  rw [cut_warp hf.bij]
  exact .map hf (.ray hz r)

lemma Source.ht (h : Source m l q Y b) (hb : 0 ≤ b) (r) :
    t.ht (cut Y r) ≤ b := by
  obtain ⟨z,f,-,hf,-,hc,rfl⟩ := h
  rw [cut_warp hf.bij]
  have he := hm.cheap_eval z r
  refine (t.ht_map_le hf.good he.small).trans ?_
  rw [he.ht,zero_add]
  nth_rw 1 [show b = b * 1 from (mul_one b).symm]
  exact mul_le_mul hc ((len_mono le_top).trans_eq t.len_top) (Cut.len_nonneg _) hb

lemma Source.fresh [HIdx A] [HIdx B] (h : Source m l q Y b) {p : HP D.S A}
    (ho : hpOrth p q) (r) :
    t.Fresh p (cut Y r) := by
  obtain ⟨z,f,-,hf,hq,-,rfl⟩ := h
  rw [cut_warp hf.bij]
  exact ((hm.inv_eval z r).fresh p).map hf.rat hq ho

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
