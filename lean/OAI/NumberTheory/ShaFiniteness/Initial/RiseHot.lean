module
public import OAI.NumberTheory.ShaFiniteness.Initial.Rise
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly

/-!
# Station hot factorisations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth Square HX

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Slot) (p : Nat.Primes)

def mint (p : Nat.Primes) (d : ℝ) : u.d.Bop := u.d.lift (u.d.pow p d)

theorem mint_rat (d : ℝ) : (u.mint p d).Rat := fun _ => Op.rat_qpow ..

def Flies (m n : Mode) (T : u.d.Bop) : Prop :=
  u.z.FliesB s (std p) m n (u.sendB T)

theorem flies_mint (m : Mode) {d : ℝ} (hd : 0 ≤ d) :
    u.Flies s p m m (u.mint p d) := by
  rw [Flies, mint, Setup.sendB_lift]
  exact (u.send_ok (Op.good_qpow _ _ hd).integral).flies ..

def Plain (m : Mode) : Prop := m = .canon ∨ m = .sep

theorem valid {m : Mode} (hm : Plain m) : u.z.Valid m := by
  rcases hm with rfl|rfl
  exact u.z.valid_canon
  exact u.z.valid_sep

theorem sub {m : Mode} (hm : Plain m) :
    u.z.Sub s (std p) m .sep := by
  rcases hm with rfl|rfl
  exact u.z.sub_shape (Mode.shape_min _) (by simp) _ _
  exact u.z.sub_refl ..

theorem flies_to {m : Mode} (hm : Plain m) {T}
    (h : u.Flies s p m m T) : u.Flies s p m .sep T :=
  u.z.flies_to_sub (u.sub s p hm) h

theorem flies_from {m : Mode} (hm : Plain m) {T}
    (h : u.Flies s p .sep .sep T) : u.Flies s p m .sep T :=
  u.z.flies_from_sub h (u.sub s p hm)

theorem flies_sep {T : u.d.Bop} (h : ∀ v : FinEmb u.d.K p, T.IntegralAt v) :
    u.Flies s p .sep .sep T :=
  u.z.flies_sep (u.atPrime_ok h) le_rfl le_rfl le_rfl s

theorem flies_clear {T : u.d.Bop} (h : T.Rat) :
    ∃ d, 0 ≤ d ∧ u.Flies s p .sep .sep (u.mint p d * T) := by
  obtain ⟨d,hd,g⟩ := u.clear p h
  exact ⟨d,hd,u.flies_sep s p g⟩

def Preserves (m : Mode) (T : u.d.Bop) (v : FinEmb u.d.K p) : Prop :=
  T.IntegralAt v ∧ (m = .canon → T.BlockConst v)

theorem flies_preserves {m : Mode} (hm : Plain m) {T v} (h : u.Preserves p m T v) :
    u.z.Flies s (std p) m m (u.part v T) := by
  rcases hm with rfl|rfl
  · refine u.z.flies_coherent (u.part_ok h.1) ?_ le_rfl le_rfl s
    have a := u.part_coherent (h.2 rfl)
    standardize with a; exact a
  exact u.z.flies_sep (u.part_ok h.1) le_rfl le_rfl le_rfl s

theorem flies_focus {m : Mode} (hm : Plain m) (v : FinEmb u.d.K p) :
    u.z.Flies s (std p) m m (u.focus v 1) := by
  rw [←u.sendB_one]
  exact u.flies_preserves _ _ hm
    ⟨fun _ => Op.integral_one.integralAt _, fun _ _ _ _ => rfl⟩

theorem flies_factor (hs : u.z.Live s) {m : Mode} (hm : Plain m)
    {T : u.d.Bop} (h : T.Rat) {d} (hd : 0 ≤ d)
    (hc : u.Flies s p m .sep (u.mint p d * T)) {v} (hp : u.Preserves p m T v) :
    (u.playY s p m .sep (u.mint p d * T)).comp ((u.venue.panels p).proj v _) =
    (u.playY s p m .sep (u.mint p d)).comp (u.z.fly _ _ m m (u.part v T)) := by
  have hp' : u.z.Has (std p) := u.has p
  rw [u.match_mask _ _ hs (u.valid hm),
    show u.z.mask (point (fin u.d p v)) = u.focus v 1 by standardize; rfl]
  rw [playY, playY, Plates.brY, Plates.brY]
  rw [←u.z.fly_mul hs hp' (u.valid hm) (u.valid hm) u.z.valid_sep hc (u.flies_focus s p hm v)]
  rw [←u.z.fly_mul hs hp' (u.valid hm) (u.valid hm) u.z.valid_sep
    (u.flies_to s p hm (u.flies_mint s p m hd)) (u.flies_preserves s p hm hp)]
  exact congrArg _ (u.factor v h d)

end OAI.NumberTheory.ShaFiniteness.Init.Play
