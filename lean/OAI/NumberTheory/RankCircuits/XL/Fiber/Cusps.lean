module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Needle

/-!
# Geometry: cusps and tame level

We show points near cusps are thin (maximal ideal principal on the
special fiber) using analytic cusp tests.

Similar but easier, for tame pages *all* points are thin, implying
only one panel (by connectedness).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

namespace Page.Point

variable [FiberAPI] {A : Page q} {x : A.Point} {t : X}

/-- Uniqueness of vanishing parameter. -/
lemma cusp_unique (p : BaseParam q t) (h : t ∈ x.m)
    {u} (p' : BaseParam q u) (h' : u ∈ x.m) : t = u := by
  have mem {c} (a : c ∈ tips (plinth q)) : c ∈ A.K :=
    Passive.tips_mem (pedestal q) A.roots_plinth a
  have sep := fun {c d} => Passive.tips_diff (pedestal q) (reduces q) (tame_plinth q)
    (c := c) (d := d)
  have r := x.ring
  have no {c} (a : c ∈ tips (plinth q)) :
      haupt (plinth q) - constX c ∈ x.m → (haupt (plinth q))⁻¹ ∉ x.m := by
    have : v q c ≤ 1 := by
      by_cases e : c = 0
      · simp [e]
      simpa only [sub_zero] using (sep a (Passive.tips_zero (pedestal q)) e).le
    have b := x.constants (A.integral (mem a) this)
    silk [(haupt_edge (pedestal q)).ne_zero (pedestal q)]
  rcases p with rfl | ⟨c,a,rfl⟩ <;> rcases p' with rfl | ⟨d,b,rfl⟩
  · rfl
  · exact (no b h' h).elim
  · exact (no a h h').elim
  obtain e | e := eq_or_ne c d
  · rw [e]
  have small : constX (c-d) ∈ x.m := by rw [map_sub]; silk
  exact ((x.const_small (A.K.sub_mem (mem a) (mem b))).mp small).ne (sep a b e) |>.elim

lemma all_cusps (p : BaseParam q t) (h : t ∈ x.m)
    {r} (e : A.land r = x) (k : Cusp r.w) : r.w t < 1 := by
  obtain ⟨_,p',z⟩ := (Passive.cusp_iff (pedestal q) r.place).mp k
  rwa [cusp_unique p h p' (cusp_m e p' z)]

lemma riser {r : Seat q} (p : BaseParam q t) (above : r.w t < 1) (e : A.land r = x)
    {f R} (h : Riser (v q) A.M A.K t r.w f R)
    (eqn : R = f ^ (A.M / plinth q) / t) :
    UnitAt x.R R ∧ f ∈ x.m ∧ t ∈ x.R * ⌜f ^ (A.M / plinth q)⌝ := by
  have Rflake : Flake (v q) R := eqn ▸ (h.flake.pow _).div p.sound
  have tm := cusp_m e p above
  have both {w} (hw : w ∈ beams q x.R) : w f ≤ 1 ∧ w R ≤ 1 := by
    rcases x.beam_cases hw with ⟨u,d,rfl⟩|⟨s,_,rfl⟩
    · by_cases k : Cusp u.w
      · exact h.bounds _ u.place (all_cusps p tm d k)
      exact ⟨(h.flake.horiz _ u.place k).le,(Rflake.horiz _ u.place k).le⟩
    exact ⟨(s.flake h.flake).le,(s.flake Rflake).le⟩
  have ff := A.mem_F.mpr h.mem
  have Rf : R ∈ A.F := by silk [p.field A,A.safe]
  have fx := x.cuts.mem.mpr ⟨ff,fun _ i => (both i).1⟩
  have Rx := x.cuts.mem.mpr ⟨Rf,fun _ i => (both i).2⟩
  have n : R ∉ x.m := by
    obtain ⟨c,_,good,z⟩ := h.good
    have : x.m ≤ r.P := e ▸ A.land_P r
    silk [r.core z,r.unit_const.mpr good,r.ring]
  -- locality applied twice.
  silk [x.ring,p.ne,f⁻¹,inv_pow f (A.M / plinth q)]

omit [FiberAPI] in
private lemma upper_code {m b : ℕ} [NeZero m] [NeZero b]
    (d : b ∣ m) {k} (h : KA.res b k = 1) {y}
    (u : KA.res m k = GL2.upper y) :
    ∃ i : Fin (m/b), KA.res m k = GL2.upper (b * (i.val : ZMod m)) := by
  have z := KA.cast_res d k
  rw [h,u,GL2.map_upper] at z
  have c : ZMod.castHom d (ZMod b) y = 0 := congrArg GL2.b z
  have div : b ∣ y.val := (ZMod.natCast_eq_zero_iff ..).mp (by
    rwa [← map_natCast (ZMod.castHom d (ZMod b)), ZMod.natCast_zmod_val])
  refine ⟨⟨y.val / b,?_⟩,?_⟩
  · rw [← mul_lt_mul_iff_right₀ (NeZero.pos b),
      Nat.mul_div_cancel' div,Nat.mul_div_cancel' d]
    exact y.val_lt
  change KA.res m k = GL2.upper (b * ((y.val / b : ℕ) : ZMod m))
  rwa [← Nat.cast_mul,Nat.mul_div_cancel' div,ZMod.natCast_zmod_val]

lemma sprue_thin {r : Seat q} {k} (p : BaseParam q t)
    (sprue : Sprue (v q) (plinth q) A.M A.K t r.w k)
    (e : A.land r = x) :
    x.Thin := by
  have test {a} (d : a ∈ deck (plinth q)) :=
    sprue.test a (Deck.base d) _ (Deck.ig_wind d).symm (Deck.level d)
  have cap : x.Cap (A.M / plinth q) := by
    refine x.cap (Fintype.card_fin _).le
      (fun a i => KA.res A.M (k*wind a*k⁻¹) =
        GL2.upper (plinth q * (i.val : ZMod A.M))) ?_ ?_
    · intro a h
      obtain ⟨d,s,_⟩ := mem_stop.mp h
      obtain ⟨_,_,eqn,b,detect⟩ := test d
      have u := s.unit (riser p sprue.above e b eqn).1
      obtain ⟨_,w⟩ := detect ((x.cuts.unit_iff.mp u).2.2 _ (x.seat_beam.mpr e)).ge
      apply upper_code A.plinth_dvd _ w
      rw [map_mul,map_mul,map_inv,(Level.mem_full _ _).mp (Deck.level d),
        mul_one,mul_inv_cancel]
    · intro _ _ _ _ _ u v
      simpa only [map_mul,mul_left_inj,mul_right_inj] using u.trans v.symm
  obtain ⟨_,_,eqn,b,_⟩ := test (one_mem _)
  obtain ⟨_,m,z⟩ := riser p sprue.above e b eqn
  exact x.thin_of_power cap p.needle (cusp_m e p sprue.above)
    (fun s => s.flake b.flake) m (by silk)

lemma cusp_thin (c : ¬ x.Clear) : x.Thin := by
  obtain ⟨_,p,m⟩ := cusp_param c
  obtain ⟨w,_,z⟩ := FiberAPI.cusp_packet (pedestal q) (reduces q) (tame_plinth q)
    A.plinth_dvd A.roots p
  let r : Seat q := ⟨w,z.place⟩
  obtain ⟨_,d,s⟩ := p.needle.conjugate (cusp_m (r := r) rfl p z.above) m
  exact Thin.move (sprue_thin (r := r) p z rfl) d s

lemma Clear.posts_le (c : x.Clear) : x.posts ≤ deck A.N := by
  intro a h
  obtain ⟨d,b⟩ := mem_deck.mp (stop_le h)
  refine mem_deck.mpr ⟨?_,b⟩
  by_contra n
  obtain ⟨_,f,g,u,w⟩ := FiberAPI.tame (pedestal q) (reduces q) A.step A.tame
    (A.roots.of_dvd A.N_dvd) d n
  have f' := fiber_mono A.N_dvd le_rfl f
  have g' := fiber_mono A.N_dvd le_rfl g
  have m := x.echo h (c.flake (A.mem_F.mpr f') u).mem
  have := c.flake (A.mem_F.mpr (sub_mem g' f')) w
  silk [x.ring]

lemma tame_thin (x : A.Point) (z : A.n = 0) : x.Thin := by
  by_cases c : x.Clear
  · refine x.thin_one (x.cap (Fintype.card_fin _).le
      (fun a _ => KA.res A.M (wind a) = 1) ?_
      (fun _ _ _ _ _ u v => u.trans v.symm))
    intro a h
    refine ⟨0,?_⟩
    rw [← Level.mem_full]
    apply Deck.level
    apply Deck.anti _ (c.posts_le h)
    simp [M,z]
  exact cusp_thin c

end Page.Point

lemma Page.tame_panel [FiberAPI] (A : Page q) (z : A.n = 0) :
    Subsingleton A.Panel :=
  A.connected fun x _ _ => (x.tame_thin z).unique

end OAI.NumberTheory.RankCircuits.XL.Fiber
