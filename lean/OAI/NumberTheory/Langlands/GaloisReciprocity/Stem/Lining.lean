module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Mirror.MirrorTensor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spools
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Amp

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Stem
open ArithmeticIntersections Arith Mixed OrderDual
open scoped Ac

variable {E : Base} {R : Arith} {r : Reversal E.R R}

abbrev Zonal := Profile (⊥ : GField).G
abbrev Rad (T : ℝ → R.Bundle) :=
  Nat.Primes → ∀ v w : ℝ, Mor (T v).obj (T w).obj
abbrev Kern (T : ℝ → R.Bundle) :=
  ∀ w, Zonal → (T w).Cut

/-- Match a primal tape (width family, radices, zonal kernels)
to an emitter spindle. -/
structure Lining (E : Base) (r : Reversal E.R R)
    (T : ℝ → R.Bundle) (d : Rad T) (k : Kern T) where
  spin : Spindle E.R
  valid : spin.Valid E.pal Set.univ 1
  m (w : ℝ) : Mirror r (spin.X w) (T w)
  agrees (p : Nat.Primes) {v w} (hv : 0 ≤ v) (h : v ≤ w) :
    (m w).Agrees (m v) (spin.rad w v (Finsupp.single p (w-v))) (d p v w)
  cut_slot {w} (hw : 0 ≤ w) (f : Zonal) :
    ((m w).cut (spin.slot w ⊥ f)).ofDual = k w f

namespace Lining

variable {T : ℝ → R.Bundle} {d : Rad T} {k : Kern T}
  (L : Lining E r T d k)

def congr {k' : Kern T} (e : ∀ w, 0 ≤ w → ∀ f, k w f = k' w f) :
    Lining E r T d k' :=
  { L with cut_slot := fun hw f => (L.cut_slot hw f).trans (e _ hw f) }

variable [Avg.HubAPI] [NeutralTensor E.R] (hE : Palettes.Ready E.pal Set.univ)
  {X : R.Bundle} (hX : X.Neutral) (hr : X.rank = 1)
include hE hX hr

theorem valid_amp :
    (L.spin.amp (r.symm.bundle X)).Valid E.pal Set.univ 1 := by
  have hn : (r.symm.bundle X).Neutral := by
    constructor
    · rw [r.symm.deg_bundle, hX.deg, neg_zero]
    · rintro a
      obtain ⟨x, rfl⟩ := r.symm.cut_surjective a
      rw [r.symm.d_cut X, hX.deg]
      simpa using hX.nonpos x
  have hr' : (r.symm.bundle X).rank = 1 := (r.symm.rank_bundle X).trans hr
  simpa only [hr', one_mul] using
    L.valid.amp hE hn (hr'.symm ▸ zero_lt_one)

/-- Amplify both sides (left). -/
def amp :
    Lining E r (fun w => X.tensor (T w))
      (fun p v w => X.obj ◁ₐ d p v w)
      (fun w f => (tLeft X.gen).sub (k w f)) where
  spin := L.spin.amp (r.symm.bundle X)
  valid := L.valid_amp hE hX hr
  m w := (Mirror.bounce r X).tensor (L.m w)
  agrees p {v w} hv h := (Mirror.bounce r X).agrees_id.tensor (L.agrees p hv h)
  cut_slot {w} hw f := by
    exact ((Mirror.bounce r X).tensor_left (L.m w) _).trans
      (congrArg _ (L.cut_slot hw f))

/-- Attach a passive coefficient on the right, as in the seat. -/
def pass :
    Lining E r (fun w => (T w).tensor X)
      (fun p v w => d p v w ▷ₐ X.obj)
      (fun w f => (tRight X.gen).sub (k w f)) where
  spin := L.spin.amp (r.symm.bundle X)
  valid := L.valid_amp hE hX hr
  m w := (Mirror.bounce r X).cross (L.m w)
  agrees p {v w} hv h := (Mirror.bounce r X).agrees_id.cross (L.agrees p hv h)
  cut_slot {w} hw f := by
    exact ((Mirror.bounce r X).cross_left (L.m w) _).trans
      (congrArg _ (L.cut_slot hw f))

end Lining

variable {K : Sky} {S : Static}

abbrev Seated (E : Base) (r : Reversal E.R R) (k : Seat R K) :=
  Lining E r k.t.T k.t.radT (fun w f => k.l.kernel w (f.pull 1))

abbrev Carried (E : Base) (r : Reversal E.R R) (k : Seat R K) (X : R.Bundle) :=
  Lining E r (k.ET X) (k.radix X) (fun w f => (k.slot X w (f.pull 1)).ofDual)

variable {k : Seat R K}

def Seated.carry [Avg.HubAPI] [NeutralTensor E.R]
    (L : Seated E r k) (hE : Palettes.Ready E.pal Set.univ)
    (b : MountOp S R) (A : Alphabet) : Carried E r k (b.r.tile A) :=
  L.pass hE (b.r.neutral A) (b.r.rank_tile A)

namespace Carried

variable {X : R.Bundle} (C : Carried E r k X)

abbrev dry (w : ℝ) : k.Ecut X w ≃o (C.spin.X w).Cut :=
  (C.m w).cut.symm

theorem dry_rk (w : ℝ) (x : k.Ecut X w) :
    rk (C.dry w x) = rk x := by
  rw [← (C.m w).rk_cut, dry, OrderIso.apply_symm_apply]

theorem dry_ht {w} (hw : 0 ≤ w) (x : k.Ecut X w) :
    -(C.spin.X w).d (C.dry w x) = k.ht X w x := by
  obtain ⟨a, rfl⟩ := (C.m w).cut.surjective x
  rw [dry, OrderIso.symm_apply_apply, Seat.ht, (C.m w).d_cut,
    (C.valid.shaft.node hw).neutral.deg]
  simp

theorem dry_slot {w} (hw : 0 ≤ w) (f : Zonal) :
    C.dry w (k.slot X w (f.pull 1)) = C.spin.slot w ⊥ f := by
  apply (C.m w).cut.injective
  rw [dry, OrderIso.apply_symm_apply]
  exact (congrArg toDual (C.cut_slot hw f)).symm

theorem dry_lift (v w : ℝ) (g : Mor (k.ET X w).obj (k.ET X v).obj) (x : k.Ecut X v) :
    C.dry w (toDual (((k.ET X w).map (k.ET X v) g).pull x.ofDual)) =
      ((C.spin.X v).map (C.spin.X w) ((C.m v).lift (C.m w) g)).push (C.dry v x) := by
  obtain ⟨a, rfl⟩ := (C.m v).cut.surjective x
  apply (C.m w).cut.injective
  rw [dry, dry, OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]
  exact (congrArg toDual (((C.m v).agrees_lift (C.m w) g).cut_push a)).symm

end Carried
end Stem
end OAI.NumberTheory.Langlands.GaloisReciprocity
