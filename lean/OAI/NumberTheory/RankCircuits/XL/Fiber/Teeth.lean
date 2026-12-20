module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Spin

/-!
# The tooth parameters, lines and incidence

For points clear of the cusps we study the vanishing of tooth functions
(from level structure). By their residue properties we can read off a
line label of each panel. The columns vanishing at a point are closed
under subtraction; if a tooth vanishes then it does so along some
incident panel and so do all the teeth in the corresponding line.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

lemma cycl_small {n} {ζ : ℂ} (h : ζ^(q.val ^ n) = 1) : v q (1 - ζ) < 1 := by
  by_cases z : n = 0
  · simp [z] at h
    simp [h]
  let e := arch (zeta (q.val ^ n))
  obtain ⟨i,_,rfl⟩ := (zeta_primitive _).eq_pow_of_pow_eq_one h
  have k := (mem_core (v_nonarch q)).mpr
    (uniformizer_cycl q z (zeta_primitive _)).2.2.1
  rw [← mem_core (v_nonarch q), show arch _ = e from rfl]
  nth_rw 1 [← one_pow (M := ℂ) i]
  silk! [local_disk (v_nonarch q)]

lemma frost_uniform {n} (nz : n ≠ 0) {ζ : ℂ} (h : IsPrimitiveRoot ζ (q.val ^ n)) :
    Uniformizer q (frostK q n) (ζ-1) := by
  suffices frostK q n = snow q ⊔ Subfield.closure {ζ} from
    this ▸ uniformizer_cycl q nz h
  apply le_antisymm
  · have roots := HasRoots.of_primitive h
      (Subfield.closure_le.mp
        (show Subfield.closure {ζ} ≤ snow q ⊔ _ from le_sup_right)
        (Set.mem_singleton _))
    exact sup_le le_sup_left (Subfield.closure_le.mpr
      (Set.singleton_subset_iff.mpr (roots _ (zeta_primitive _).pow_eq_one)))
  exact sup_le (snow_frostK ..) (Subfield.closure_le.mpr
    (Set.singleton_subset_iff.mpr (frost_roots _ _ _ h.pow_eq_one)))

lemma char_root {n} [NeZero n] (y : ZMod n) : ZMod.stdAddChar y ^ n = 1 := by
  simp [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]

lemma char_primitive {n} [NeZero n] {y : ZMod n} (h : IsUnit y) :
    IsPrimitiveRoot (ZMod.stdAddChar y) n :=
  ⟨char_root y,fun _ e => (ZMod.natCast_eq_zero_iff ..).mp
    (h.mul_right_cancel (by
      rw [zero_mul,← nsmul_eq_mul]
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_zero_eq_one,AddChar.map_nsmul_eq_pow,e]))⟩

namespace Page

variable (A : Page q)

/-- Tooth functions. -/
def peg (T : Vec q) := tooth (plinth q) q A.n T

variable [FiberAPI]

lemma peg_mem (T) : A.peg T ∈ A.F :=
  let d := mul_dvd_mul A.step (dvd_refl (q.val ^ A.n))
  A.mem_F.mpr (fiber_mono d le_rfl <|
    Passive.tooth_mem (pedestal q) (tame_plinth q) A.n (A.roots.of_dvd d) T)

lemma peg_zero : A.peg 0 = 0 :=
  Passive.tooth_zero (pedestal q) (tame_plinth q) _

lemma peg_act {a : CX} {k} (e : a.ga = ig k)
    (h : k ∈ (Level.full (plinth q)).ka) (T) :
    a • A.peg T = A.peg (act (k q) T) :=
  FiberAPI.tooth_action (pedestal q) (tame_plinth q) _ _ e h

lemma peg_deck {a} (d : a ∈ deck (plinth q)) (T) :
    a • A.peg T = A.peg (act (wind a q) T) :=
  A.peg_act (Deck.ig_wind d).symm (Deck.level d) T

lemma peg_spin (g : Reel q) (T) :
    helm g • A.peg T = A.peg (act g.1 T) := by
  rw [A.peg_deck (helm_mem g),wind_helm,KA.single_self]

lemma peg_diff_w (g : Reel q) (S T) :
    (whirl g).w (A.peg S - A.peg T) =
      v q (dew q A.n (act g.1⁻¹ (S - T))) := by
  have e := FiberAPI.tooth_gauss (pedestal q) (reduces q)
    (tame_plinth q) A.n S T (a := helm g⁻¹)
    ((Deck.ig_wind (helm_mem g⁻¹)).symm)
  rw [wind_helm,KA.single_self] at e
  rw [whirl_w,glow_eq]
  exact e

lemma peg_w (g : Reel q) (T) :
    (whirl g).w (A.peg T) =
      v q (dew q A.n (act g.1⁻¹ T)) := by
  simpa only [peg_zero,sub_zero] using A.peg_diff_w g T 0

lemma peg_small (g : Reel q) (T) :
    (whirl g).w (A.peg T) < 1 ↔ T ∈ line A.n g.1 := by
  rw [peg_w,dew_eq,mem_line]
  split
  next h => exact iff_of_true (cycl_small (char_root _)) h
  next h => simp [h]

lemma peg_one {g : Reel q} {T} (n : T ∉ line A.n g.1) :
    (whirl g).w (A.peg T) = 1 := by
  rw [peg_w,dew_eq,ite_eq_right (mem_line.not.mp n),map_one]

lemma peg_le (g : Reel q) (T) : (whirl g).w (A.peg T) ≤ 1 := by
  classical
  exact if h : T ∈ line A.n g.1 then ((A.peg_small g T).mpr h).le else (A.peg_one h).le
lemma peg_null (T) :
    A.peg T = 0 ↔ dew q A.n T = 0 := by
  rw [← (whirl (1 : Reel q)).w.eq_zero,peg_w,(v q).eq_zero]
  simp

lemma peg_place {T} (ne : A.peg T ≠ 0) (r : Seat q)
    (c : ¬ Cusp r.w) : r.w (A.peg T) = 1 := by
  have d := (A.peg_null _).not.mp ne
  rw [← sub_zero (A.peg T),← peg_zero A]
  exact Passive.tooth_unit (pedestal q) (tame_plinth q) A.n T 0
    (by rwa [sub_zero]) r.place c

lemma peg_diff_place (S T) (r : Seat q)
    (c : ¬ Cusp r.w) : r.w (A.peg S - A.peg T) = r.w (A.peg (S-T)) := by
  by_cases e : A.peg (S-T) = 0
  · have z : A.peg S - A.peg T = 0 := by
      rw [← (whirl (1 : Reel q)).w.eq_zero,peg_diff_w,← peg_w,e,map_zero]
    rw [e,z]
  rw [A.peg_place e r c]
  exact Passive.tooth_unit (pedestal q) (tame_plinth q) _ _ _
    ((A.peg_null _).not.mp e) r.place c

namespace Point

variable {A} {x : A.Point}

lemma Clear.peg (c : x.Clear) (T) : A.peg T ∈ x.R := by
  by_cases e : A.peg T = 0
  · rw [e]; exact zero_mem _
  exact x.cuts.mem.mpr ⟨A.peg_mem _, fun _ =>
    all_beams (fun w => w (A.peg T) ≤ 1) (fun _ _ l => by rw [l (A.peg_mem _)]; exact id)
      (fun r t => (A.peg_place e _ (c r t)).le) (fun g _ => A.peg_le g T)⟩

lemma measure {f b} (mf : f ∈ A.F) (mb : b ∈ A.F)
    (hor : ∀ r, A.land r = x → r.w f ≤ r.w b)
    (vert : ∀ g, x.On (whirl g) → (whirl g).w f ≤ (whirl g).w b) :
    f ∈ x.R * ⌜b⌝ := by
  by_cases z : b = 0
  · have h := hor _ x.lands
    have : f = 0 := x.seat.w.eq_zero.mp (by rw [z,map_zero] at h; mist only [h])
    silk
  refine x.scale mb z mf hor fun s i => ?_
  obtain ⟨g,l⟩ := A.whirling s
  rw [l mf,l mb]
  exact vert g ((on_like l).mp i)

lemma compare {f b} (mf : f ∈ A.F) (mb : b ∈ A.F)
    (hor : ∀ r, A.land r = x → r.w f = r.w b)
    (vert : ∀ g, x.On (whirl g) → (whirl g).w f = (whirl g).w b) :
    x.R * ⌜f⌝ = x.R * ⌜b⌝ := by
  have h := measure mf mb (fun r i => (hor r i).le) (fun g i => (vert g i).le)
  have k := measure mb mf (fun r i => (hor r i).ge) (fun g i => (vert g i).ge)
  silk [x.ring]

lemma Clear.peg_sub (c : x.Clear) (S T) :
    x.R * ⌜A.peg (S-T)⌝ = x.R * ⌜A.peg S - A.peg T⌝ :=
  compare (A.peg_mem _) (sub_mem (A.peg_mem _) (A.peg_mem _))
    (fun r e => (A.peg_diff_place S T r (c r e)).symm)
    (by intros; rw [peg_diff_w,peg_w])

lemma Clear.vanish (c : x.Clear) (T) :
    A.peg T ∈ x.m ↔ ∃ g : Reel q, x.On (whirl g) ∧ T ∈ line A.n g.1 := by
  refine ⟨fun m => ?_,fun ⟨g,i,h⟩ =>
    x.small_mem i (c.peg T) ((A.peg_small g T).mpr h)⟩
  obtain ⟨_,hw,h⟩ := x.small m
  rcases x.beam_cases hw with ⟨r,e,rfl⟩|⟨s,i,rfl⟩
  · have z : A.peg T = 0 := by
      by_contra n
      exact h.ne (A.peg_place n r (c r e))
    obtain ⟨g,i⟩ := x.exists_whirl
    exact ⟨g,i,(A.peg_small ..).mp (by rw [z,map_zero]; exact one_pos)⟩
  obtain ⟨g,l⟩ := A.whirling s
  exact ⟨g,(on_like l).mp i,(A.peg_small ..).mp (by rwa [← l (A.peg_mem T)])⟩

lemma Clear.on_line (c : x.Clear) {g : Reel q} (i : x.On (whirl g))
    {T} (h : T ∈ line A.n g.1) : A.peg T ∈ x.m :=
  (c.vanish T).mpr ⟨g,i,h⟩

/-- At positive depth: our supersingular points. We require positive
depth in this definition as a convenience. -/
structure Knot (x : A.Point) : Prop where
  pos : A.n ≠ 0
  clear : x.Clear
  all (T) : A.peg T ∈ x.m

/-- Ordinary with standard line. -/
structure Slim (x : A.Point) : Prop where
  clear : x.Clear
  straight (T) : A.peg T ∈ x.m → T ∈ line A.n 1

lemma Clear.slim (c : x.Clear) (p : A.n ≠ 0) (k : ¬ x.Knot) (i : x.On (mast q)) :
    x.Slim := by
  rw [← whirl_one] at i
  refine ⟨c,(line_or_all {T | A.peg T ∈ x.m} ?_ (fun _ h => c.on_line i h) ?_
    (n := A.n)).resolve_right (fun h => k ⟨p,c,h⟩)⟩
  · simp only [Set.mem_ofPred_eq]
    intro S T s t
    silk [c.peg_sub S T,x.ring]
  · intro T m
    obtain ⟨g,j,h⟩ := (c.vanish T).mp m
    exact ⟨_,h,fun _ t => c.on_line j t⟩

lemma Slim.on {g : Reel q} (h : x.Slim) (i : x.On (whirl g)) :
    line A.n g.1 = line A.n 1 :=
  line_eq_iff.mpr (h.straight _ (h.clear.on_line i col_in_line))

lemma Knot.seen (k : x.Knot) (g : Kq q) :
    ∃ h : Reel q, x.On (whirl h) ∧ line A.n h.1 = line A.n g :=
  let ⟨_,i,e⟩ := (k.clear.vanish _).mp (k.all (act g e₁))
  ⟨_,i,(line_eq_iff.mpr e).symm⟩

end Point
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
